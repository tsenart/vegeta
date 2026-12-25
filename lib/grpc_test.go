package vegeta

import (
	"context"
	"net"
	"net/http"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
)

func startEchoGRPCServer(t *testing.T) string {
	t.Helper()

	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("failed to listen: %v", err)
	}

	echo := func(_ interface{}, _ context.Context, dec func(interface{}) error, _ grpc.UnaryServerInterceptor) (interface{}, error) {
		var in []byte
		if err := dec(&in); err != nil {
			return nil, err
		}
		return in, nil
	}

	notFound := func(_ interface{}, _ context.Context, dec func(interface{}) error, _ grpc.UnaryServerInterceptor) (interface{}, error) {
		var in []byte
		if err := dec(&in); err != nil {
			return nil, err
		}
		return nil, status.Error(codes.NotFound, "nope")
	}

	srv := grpc.NewServer(grpc.ForceServerCodec(rawCodec{}))
	srv.RegisterService(&grpc.ServiceDesc{
		ServiceName: "test.Echo",
		HandlerType: (*interface{})(nil),
		Methods: []grpc.MethodDesc{
			{MethodName: "Echo", Handler: echo},
			{MethodName: "NotFound", Handler: notFound},
		},
	}, struct{}{})
	srv.RegisterService(&grpc.ServiceDesc{
		ServiceName: "Greeter",
		HandlerType: (*interface{})(nil),
		Methods: []grpc.MethodDesc{
			{MethodName: "SayHello", Handler: echo},
		},
	}, struct{}{})

	go func() { _ = srv.Serve(lis) }()
	t.Cleanup(func() {
		srv.Stop()
		lis.Close()
	})

	return lis.Addr().String()
}

func newGRPCAttacker() *Attacker {
	return NewAttacker()
}

func TestGRPCAttack(t *testing.T) {
	addr := startEchoGRPCServer(t)

	atk := newGRPCAttacker()
	tr := NewStaticTargeter(Target{
		Method: "test.Echo/Echo",
		URL:    "grpc://" + addr,
		Body:   []byte("hello"),
	})

	res := atk.hit(tr, &attack{name: "grpc-test", began: time.Now()})

	if res.Error != "" {
		t.Fatalf("unexpected error: %s", res.Error)
	}
	if res.Code != 200 {
		t.Fatalf("unexpected code: got %d, want 200", res.Code)
	}
	if string(res.Body) != "hello" {
		t.Fatalf("unexpected body: got %q, want %q", res.Body, "hello")
	}
	if res.BytesOut != 5 {
		t.Fatalf("unexpected bytes out: got %d, want 5", res.BytesOut)
	}
	if res.BytesIn != 5 {
		t.Fatalf("unexpected bytes in: got %d, want 5", res.BytesIn)
	}
	if res.Method != "test.Echo/Echo" {
		t.Fatalf("unexpected method: got %q", res.Method)
	}
	if res.URL != "grpc://"+addr {
		t.Fatalf("unexpected url: got %q", res.URL)
	}
	atk.Stop()
}

func TestGRPCError(t *testing.T) {
	addr := startEchoGRPCServer(t)

	atk := newGRPCAttacker()
	tr := NewStaticTargeter(Target{
		Method: "/test.Echo/NotFound",
		URL:    "grpc://" + addr,
		Body:   []byte("hello"),
	})

	res := atk.hit(tr, &attack{name: "grpc-test", began: time.Now()})

	if res.Code != 404 {
		t.Fatalf("unexpected code: got %d, want 404", res.Code)
	}
	if res.Error == "" {
		t.Fatal("expected an error")
	}
	if !strings.Contains(res.Error, "NotFound") && !strings.Contains(res.Error, "nope") {
		t.Fatalf("unexpected error: %q", res.Error)
	}
	atk.Stop()
}

func TestGRPCMethodNormalization(t *testing.T) {
	addr := startEchoGRPCServer(t)

	atk := newGRPCAttacker()
	defer atk.Stop()

	for _, method := range []string{"test.Echo/Echo", "/test.Echo/Echo"} {
		t.Run(method, func(t *testing.T) {
			tr := NewStaticTargeter(Target{
				Method: method,
				URL:    "grpc://" + addr,
				Body:   []byte("ping"),
			})

			res := atk.hit(tr, &attack{name: "grpc-test", began: time.Now()})

			if res.Error != "" {
				t.Fatalf("unexpected error: %s", res.Error)
			}
			if res.Code != 200 {
				t.Fatalf("unexpected code: got %d, want 200", res.Code)
			}
			if string(res.Body) != "ping" {
				t.Fatalf("unexpected body: got %q, want %q", res.Body, "ping")
			}
		})
	}

	t.Run("empty", func(t *testing.T) {
		tr := NewStaticTargeter(Target{
			URL: "grpc://" + addr,
		})
		res := atk.hit(tr, &attack{name: "grpc-test", began: time.Now()})
		if res.Error == "" {
			t.Fatal("expected an error for empty method")
		}
	})
}

func TestGRPCCodeToHTTP(t *testing.T) {
	tests := []struct {
		code codes.Code
		want int
	}{
		{codes.OK, 200},
		{codes.Canceled, 499},
		{codes.Unknown, 500},
		{codes.InvalidArgument, 400},
		{codes.DeadlineExceeded, 504},
		{codes.NotFound, 404},
		{codes.AlreadyExists, 409},
		{codes.PermissionDenied, 403},
		{codes.ResourceExhausted, 429},
		{codes.FailedPrecondition, 412},
		{codes.Aborted, 409},
		{codes.OutOfRange, 400},
		{codes.Unimplemented, 501},
		{codes.Internal, 500},
		{codes.Unavailable, 503},
		{codes.DataLoss, 500},
		{codes.Unauthenticated, 401},
		{codes.Code(99), 500},
	}

	for _, tt := range tests {
		t.Run(tt.code.String(), func(t *testing.T) {
			if got := grpcCodeToHTTP(tt.code); got != tt.want {
				t.Fatalf("grpcCodeToHTTP(%v) = %d, want %d", tt.code, got, tt.want)
			}
		})
	}
}

func TestGRPCClientConnPooling(t *testing.T) {
	addr := startEchoGRPCServer(t)

	atk := newGRPCAttacker()
	defer atk.Stop()

	tr := NewStaticTargeter(Target{
		Method: "test.Echo/Echo",
		URL:    "grpc://" + addr,
		Body:   []byte("hello"),
	})

	for i := 0; i < 2; i++ {
		res := atk.hit(tr, &attack{name: "grpc-test", began: time.Now()})
		if res.Error != "" {
			t.Fatalf("unexpected error: %s", res.Error)
		}
	}

	atk.grpcMu.Lock()
	defer atk.grpcMu.Unlock()
	if len(atk.grpcConns) != 1 {
		t.Fatalf("expected 1 pooled connection, got %d", len(atk.grpcConns))
	}
}

func TestDecodeGRPCTimeout(t *testing.T) {
	valid := []struct {
		in   string
		want time.Duration
	}{
		{"1H", time.Hour},
		{"2M", 2 * time.Minute},
		{"3S", 3 * time.Second},
		{"500m", 500 * time.Millisecond},
		{"250u", 250 * time.Microsecond},
		{"100n", 100 * time.Nanosecond},
	}
	for _, tt := range valid {
		t.Run(tt.in, func(t *testing.T) {
			got, err := decodeGRPCTimeout(tt.in)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tt.want {
				t.Fatalf("decodeGRPCTimeout(%q) = %v, want %v", tt.in, got, tt.want)
			}
		})
	}

	for _, in := range []string{"", "5", "5x", "-5s", "5.5s"} {
		t.Run("invalid_"+in, func(t *testing.T) {
			if _, err := decodeGRPCTimeout(in); err == nil {
				t.Fatalf("expected error for %q", in)
			}
		})
	}
}

func TestGRPCTimeout(t *testing.T) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("failed to listen: %v", err)
	}

	slow := func(_ interface{}, _ context.Context, dec func(interface{}) error, _ grpc.UnaryServerInterceptor) (interface{}, error) {
		var in []byte
		if err := dec(&in); err != nil {
			return nil, err
		}
		time.Sleep(200 * time.Millisecond)
		return in, nil
	}
	srv := grpc.NewServer(grpc.ForceServerCodec(rawCodec{}))
	srv.RegisterService(&grpc.ServiceDesc{
		ServiceName: "test.Echo",
		HandlerType: (*interface{})(nil),
		Methods: []grpc.MethodDesc{
			{MethodName: "Echo", Handler: slow},
		},
	}, struct{}{})
	go func() { _ = srv.Serve(lis) }()
	t.Cleanup(func() {
		srv.Stop()
		lis.Close()
	})

	atk := NewAttacker()
	defer atk.Stop()

	tr := NewStaticTargeter(Target{
		Method: "test.Echo/Echo",
		URL:    "grpc://" + lis.Addr().String(),
		Header: http.Header{"grpc-timeout": []string{"50ms"}},
	})

	res := atk.hit(tr, &attack{name: "grpc-timeout", began: time.Now()})

	if res.Code != 504 {
		t.Fatalf("unexpected code: got %d, want 504", res.Code)
	}
	if !strings.Contains(res.Error, "DeadlineExceeded") {
		t.Fatalf("unexpected error: %q", res.Error)
	}
}

func TestGRPCConnectionError(t *testing.T) {
	atk := NewAttacker(Timeout(time.Second))
	defer atk.Stop()

	tr := NewStaticTargeter(Target{
		Method: "test.Echo/Echo",
		URL:    "grpc://127.0.0.1:1",
	})

	res := atk.hit(tr, &attack{name: "grpc-conn-error", began: time.Now()})

	if res.Error == "" {
		t.Fatal("expected an error")
	}
	if res.Code != 503 {
		t.Fatalf("unexpected code: got %d, want 503", res.Code)
	}
}

func TestGRPCMethodWithoutPackage(t *testing.T) {
	addr := startEchoGRPCServer(t)

	atk := NewAttacker()
	defer atk.Stop()

	tr := NewStaticTargeter(Target{
		Method: "Greeter/SayHello",
		URL:    "grpc://" + addr,
		Body:   []byte("hello"),
	})

	res := atk.hit(tr, &attack{name: "grpc-no-package", began: time.Now()})

	if res.Error != "" {
		t.Fatalf("unexpected error: %s", res.Error)
	}
	if res.Code != 200 {
		t.Fatalf("unexpected code: got %d, want 200", res.Code)
	}
	if string(res.Body) != "hello" {
		t.Fatalf("unexpected body: got %q, want %q", res.Body, "hello")
	}
}

func TestMetadataToHeader(t *testing.T) {
	hdr := metadata.MD{"x-hdr": []string{"a"}}
	trl := metadata.MD{"grpc-status": []string{"0"}, "x-trl": []string{"b", "c"}}

	h := metadataToHeader(hdr, trl)

	if got := h.Get("X-Hdr"); got != "a" {
		t.Fatalf("unexpected x-hdr: %q", got)
	}
	if got := h.Get("Grpc-Status"); got != "0" {
		t.Fatalf("unexpected grpc-status: %q", got)
	}
	if got := h.Values("X-Trl"); len(got) != 2 || got[0] != "b" || got[1] != "c" {
		t.Fatalf("unexpected x-trl: %v", got)
	}
}
