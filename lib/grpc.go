package vegeta

import (
	"context"
	"errors"
	"fmt"
	"math"
	"net/http"
	"net/url"
	"strconv"
	"strings"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/encoding"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
)

var errAttackerStopped = errors.New("vegeta: attacker stopped")

// decodeGRPCTimeout parses a grpc-timeout header value as defined by the gRPC
// protocol: a positive integer followed by a unit suffix (H, M, S, m, u or n).
// The "ms" suffix is also accepted as an alias for milliseconds.
func decodeGRPCTimeout(s string) (time.Duration, error) {
	if len(s) < 2 {
		return 0, fmt.Errorf("vegeta: invalid grpc-timeout %q", s)
	}
	unit := s[len(s)-1:]
	value := s[:len(s)-1]
	if strings.HasSuffix(s, "ms") {
		unit = "ms"
		value = s[:len(s)-2]
	}
	if value == "" {
		return 0, fmt.Errorf("vegeta: invalid grpc-timeout %q", s)
	}
	n, err := strconv.ParseUint(value, 10, 64)
	if err != nil {
		return 0, fmt.Errorf("vegeta: invalid grpc-timeout %q: %w", s, err)
	}
	var mult time.Duration
	switch unit {
	case "H":
		mult = time.Hour
	case "M":
		mult = time.Minute
	case "S":
		mult = time.Second
	case "m":
		mult = time.Millisecond
	case "ms":
		mult = time.Millisecond
	case "u":
		mult = time.Microsecond
	case "n":
		mult = time.Nanosecond
	default:
		return 0, fmt.Errorf("vegeta: invalid grpc-timeout unit %q in %q", unit, s)
	}
	if n > uint64(math.MaxInt64)/uint64(mult) {
		return 0, fmt.Errorf("vegeta: grpc-timeout %q overflows", s)
	}
	return time.Duration(n) * mult, nil
}

var _ encoding.Codec = rawCodec{}

// rawCodec passes pre-serialized bytes through without protobuf processing.
type rawCodec struct{}

func (rawCodec) Marshal(v interface{}) ([]byte, error) {
	switch m := v.(type) {
	case nil:
		return nil, nil
	case []byte:
		return m, nil
	case *[]byte:
		if m == nil {
			return nil, nil
		}
		return *m, nil
	case string:
		return []byte(m), nil
	default:
		return nil, fmt.Errorf("vegeta: rawCodec cannot marshal %T", v)
	}
}

func (rawCodec) Unmarshal(data []byte, v interface{}) error {
	switch m := v.(type) {
	case *[]byte:
		*m = append((*m)[:0], data...)
		return nil
	default:
		return fmt.Errorf("vegeta: rawCodec cannot unmarshal into %T", v)
	}
}

func (rawCodec) Name() string { return "proto" }

func grpcCodeToHTTP(code codes.Code) int {
	switch code {
	case codes.OK:
		return 200
	case codes.Canceled:
		return 499
	case codes.Unknown:
		return 500
	case codes.InvalidArgument:
		return 400
	case codes.DeadlineExceeded:
		return 504
	case codes.NotFound:
		return 404
	case codes.AlreadyExists:
		return 409
	case codes.PermissionDenied:
		return 403
	case codes.ResourceExhausted:
		return 429
	case codes.FailedPrecondition:
		return 412
	case codes.Aborted:
		return 409
	case codes.OutOfRange:
		return 400
	case codes.Unimplemented:
		return 501
	case codes.Internal:
		return 500
	case codes.Unavailable:
		return 503
	case codes.DataLoss:
		return 500
	case codes.Unauthenticated:
		return 401
	default:
		return 500
	}
}

func (a *Attacker) grpcClientConn(u *url.URL) (*grpc.ClientConn, error) {
	key := u.Scheme + "://" + u.Host

	a.grpcMu.Lock()
	defer a.grpcMu.Unlock()

	if a.stopped {
		return nil, errAttackerStopped
	}

	if conn, ok := a.grpcConns[key]; ok {
		return conn, nil
	}

	var opt grpc.DialOption
	switch u.Scheme {
	case "grpc":
		opt = grpc.WithTransportCredentials(insecure.NewCredentials())
	case "grpcs":
		opt = grpc.WithTransportCredentials(credentials.NewTLS(a.tlsCfg))
	default:
		return nil, fmt.Errorf("vegeta: unsupported gRPC scheme %q", u.Scheme)
	}

	conn, err := grpc.NewClient(u.Host, opt)
	if err != nil {
		return nil, err
	}

	if a.grpcConns == nil {
		a.grpcConns = make(map[string]*grpc.ClientConn)
	}
	a.grpcConns[key] = conn

	return conn, nil
}

func (a *Attacker) hitGRPC(res *Result, tgt *Target) error {
	u, err := url.Parse(tgt.URL)
	if err != nil {
		return err
	}

	if tgt.Method == "" {
		return fmt.Errorf("vegeta: empty gRPC method")
	}
	method := tgt.Method
	if !strings.HasPrefix(method, "/") {
		method = "/" + method
	}

	var (
		pairs       []string
		grpcTimeout string
	)
	for k, vs := range tgt.Header {
		if strings.EqualFold(k, "grpc-timeout") {
			if grpcTimeout == "" {
				for _, v := range vs {
					if v != "" {
						grpcTimeout = v
						break
					}
				}
			}
			continue
		}
		key := strings.ToLower(k)
		for _, v := range vs {
			pairs = append(pairs, key, v)
		}
	}
	if res.Attack != "" {
		pairs = append(pairs, "x-vegeta-attack", res.Attack)
	}
	pairs = append(pairs, "x-vegeta-seq", strconv.FormatUint(res.Seq, 10))

	timeout := a.client.Timeout
	if grpcTimeout != "" {
		d, err := decodeGRPCTimeout(grpcTimeout)
		if err != nil {
			return err
		}
		if timeout <= 0 || d < timeout {
			timeout = d
		}
	}

	ctx := metadata.AppendToOutgoingContext(context.Background(), pairs...)
	if timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, timeout)
		defer cancel()
	}

	conn, err := a.grpcClientConn(u)
	if err != nil {
		return err
	}

	var (
		resp []byte
		hdr  metadata.MD
		trl  metadata.MD
	)

	err = conn.Invoke(
		ctx,
		method,
		tgt.Body,
		&resp,
		grpc.ForceCodec(rawCodec{}),
		grpc.Header(&hdr),
		grpc.Trailer(&trl),
	)

	if a.maxBody >= 0 && int64(len(resp)) > a.maxBody {
		resp = resp[:a.maxBody]
	}

	res.Body = resp
	res.BytesIn = uint64(len(resp))
	res.BytesOut = uint64(len(tgt.Body))
	res.Headers = metadataToHeader(hdr, trl)

	st, _ := status.FromError(err)
	res.Code = uint16(grpcCodeToHTTP(st.Code()))

	return err
}

func metadataToHeader(mds ...metadata.MD) http.Header {
	h := http.Header{}
	for _, md := range mds {
		for k, vs := range md {
			for _, v := range vs {
				h.Add(k, v)
			}
		}
	}
	return h
}
