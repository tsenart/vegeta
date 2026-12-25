package vegeta

import (
	"bytes"
	"crypto/rand"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"reflect"
	"strings"
	"testing"
)

func TestTargetRequest(t *testing.T) {
	t.Parallel()

	body, err := io.ReadAll(io.LimitReader(rand.Reader, 1024*512))
	if err != nil {
		t.Fatal(err)
	}

	tgt := Target{
		Method: "GET",
		URL:    "http://:9999/",
		Body:   body,
		Header: http.Header{
			"X-Some-Header":       []string{"1"},
			"X-Some-Other-Header": []string{"2"},
			"X-Some-New-Header":   []string{"3"},
			"Host":                []string{"lolcathost"},
		},
	}
	req, _ := tgt.Request()

	reqBody, err := io.ReadAll(req.Body)
	if err != nil {
		t.Fatal(err)
	}

	if !bytes.Equal(tgt.Body, reqBody) {
		t.Fatalf("Target body wasn't copied correctly")
	}

	tgt.Header.Set("X-Stuff", "0")
	if req.Header.Get("X-Stuff") == "0" {
		t.Error("Each Target must have its own Header")
	}

	want, got := tgt.Header.Get("Host"), req.Header.Get("Host")
	if want != got {
		t.Fatalf("Target Header wasn't copied correctly. Want: %s, Got: %s", want, got)
	}
	if req.Host != want {
		t.Fatalf("Target Host wasn't copied correctly. Want: %s, Got: %s", want, req.Host)
	}
}

func TestTargetRequest_EmptyBody(t *testing.T) {
	t.Parallel()

	tgt := Target{
		Method: "GET",
		URL:    "http://:9999/",
		Body:   []byte{},
		Header: http.Header{
			"X-Some-Header":       []string{"1"},
			"X-Some-Other-Header": []string{"2"},
			"X-Some-New-Header":   []string{"3"},
			"Host":                []string{"lolcathost"},
		},
	}
	req, _ := tgt.Request()
	if req.Body != nil {
		t.Fatal("Body should be nil")
	}

	tgt.Header.Set("X-Stuff", "0")
	if req.Header.Get("X-Stuff") == "0" {
		t.Error("Each Target must have its own Header")
	}

	want, got := tgt.Header.Get("Host"), req.Header.Get("Host")
	if want != got {
		t.Fatalf("Target Header wasn't copied correctly. Want: %s, Got: %s", want, got)
	}
	if req.Host != want {
		t.Fatalf("Target Host wasn't copied correctly. Want: %s, Got: %s", want, req.Host)
	}
}

func TestJSONTargeter(t *testing.T) {
	target := func(s string) io.Reader {
		return strings.NewReader(s + "\n")
	}

	for _, tc := range []struct {
		name string
		src  io.Reader
		body []byte
		hdr  http.Header
		in   *Target
		out  *Target
		err  error
	}{
		{
			name: "nil target",
			src:  &bytes.Buffer{},
			in:   nil,
			out:  nil,
			err:  ErrNilTarget,
		},
		{
			name: "empty buffer",
			src:  &bytes.Buffer{},
			in:   &Target{},
			out:  &Target{},
			err:  ErrNoTargets,
		},
		{
			name: "no new line",
			src:  strings.NewReader(`{"method": "GET", "url": "https://goku"}`),
			in:   &Target{},
			out:  &Target{},
			err:  ErrNoTargets,
		},
		{
			name: "empty object",
			src:  target("{}"),
			in:   &Target{},
			out:  &Target{},
			err:  ErrNoMethod,
		},
		{
			name: "empty method",
			src:  target(`{"method": ""}`),
			in:   &Target{},
			out:  &Target{},
			err:  ErrNoMethod,
		},
		{
			name: "empty url",
			src:  target(`{"method": "GET"}`),
			in:   &Target{},
			out:  &Target{},
			err:  ErrNoURL,
		},
		{
			name: "bad body encoding",
			src:  target(`{"method": "GET", "url": "http://goku", "body": "NOT BASE64"}`),
			in:   &Target{},
			out:  &Target{},
			err:  errors.New("parse error: illegal base64 data at input byte 3 near offset 0 of ''"),
		},
		{
			name: "default body",
			src:  target(`{"method": "GET", "url": "http://goku"}`),
			body: []byte(`ATTACK!`),
			in:   &Target{},
			out:  &Target{Method: "GET", URL: "http://goku", Body: []byte("ATTACK!")},
		},
		{
			name: "headers merge",
			src:  target(`{"method": "GET", "url": "http://goku", "header":{"x": ["foo"]}}`),
			hdr:  http.Header{"x": []string{"bar"}},
			in:   &Target{Header: http.Header{"y": []string{"baz"}}},
			out:  &Target{Method: "GET", URL: "http://goku", Header: http.Header{"y": []string{"baz"}, "x": []string{"bar", "foo"}}},
		},
		{
			name: "no defaults",
			src:  target(`{"method": "GET", "url": "http://goku", "header":{"x": ["foo"]}, "body": "QVRUQUNLIQ=="}`),
			in:   &Target{},
			out:  &Target{Method: "GET", URL: "http://goku", Header: http.Header{"x": []string{"foo"}}, Body: []byte("ATTACK!")},
		},
		{
			name: "skips empty lines and surrounding whitespace",
			src: strings.NewReader(`

				  {"method": "GET", "url": "https://goku"}

			`),
			in:  &Target{},
			out: &Target{Method: "GET", URL: "https://goku"},
		},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			err := NewJSONTargeter(tc.src, tc.body, tc.hdr)(tc.in)
			if got, want := tc.in, tc.out; !got.Equal(want) {
				t.Errorf("got Target %#v, want %#v", got, want)
			}

			if got, want := fmt.Sprint(err), fmt.Sprint(tc.err); got != want {
				t.Errorf("got error: %+v, want: %+v", got, want)
			}
		})
	}

}

func TestReadAllTargets(t *testing.T) {
	equal := func(a, b []Target) bool {
		if len(a) != len(b) {
			return false
		}

		for i := range a {
			if !a[i].Equal(&b[i]) {
				return false
			}
		}

		return true
	}

	targets := []Target{
		{Method: "GET", URL: "http://:6060/"},
		{Method: "HEAD", URL: "http://:6606/"},
	}

	for _, tc := range []struct {
		name string
		in   Targeter
		out  []Target
		err  error
	}{
		{
			name: "HTTPTargeter/single",
			in:   NewHTTPTargeter(strings.NewReader(`GET http://:6060/`), nil, nil),
			out:  targets[:1],
		},
		{
			name: "HTTPTargeter/many",
			in: NewHTTPTargeter(strings.NewReader(`
				GET http://:6060/
				HEAD http://:6606/
			`), nil, nil),
			out: targets,
		},
		{
			name: "JSONTargeter/single",
			in:   NewJSONTargeter(strings.NewReader(`{"method": "GET", "url": "http://:6060/"}`+"\n"), nil, nil),
			out:  targets[:1],
		},
		{
			name: "JSONTargeter/many",
			in: NewJSONTargeter(strings.NewReader(`
				{"method": "GET", "url": "http://:6060/"}
				{"method": "HEAD", "url": "http://:6606/"}
			`), nil, nil),
			out: targets,
		},
		{
			name: "no targets",
			in:   NewHTTPTargeter(strings.NewReader(""), nil, nil),
			err:  ErrNoTargets,
		},
		{
			name: "unexpected error",
			in:   NewJSONTargeter(errReader{err: io.ErrUnexpectedEOF}, nil, nil),
			err:  io.ErrUnexpectedEOF,
		},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			out, err := ReadAllTargets(tc.in)
			if got, want := out, tc.out; !equal(got, want) {
				t.Errorf("got targets: %#v, want %#v", got, want)
			}

			if got, want := fmt.Sprint(err), fmt.Sprint(tc.err); got != want {
				t.Errorf("got err %v, want %v", got, want)
			}
		})
	}
}

type errReader struct{ err error }

func (e errReader) Read(p []byte) (n int, err error) {
	return 0, e.err
}

func TestNewHTTPTargeter(t *testing.T) {
	t.Parallel()

	for want, def := range map[error]string{
		errors.New("bad method"): "DO_WORK http://:6000",
		errors.New("bad method"): "DOwork http://:6000",
		errors.New("bad target"): "GET",
		errors.New("bad URL"):    "GET foobar",
		errors.New("bad body"): `
			GET http://:6060
			@238hhqwjhd8hhw3r.txt`,
		errors.New("bad header"): `
			GET http://:6060
			Authorization`,
		errors.New("bad header"): `
			GET http://:6060
			Authorization:`,
		errors.New("bad header"): `
			GET http://:6060
			: 1234`,
	} {
		src := bytes.NewBufferString(strings.TrimSpace(def))
		read := NewHTTPTargeter(src, []byte{}, http.Header{})
		if got := read(&Target{}); got == nil || !strings.HasPrefix(got.Error(), want.Error()) {
			t.Errorf("got: %s, want: %s\n%s", got, want, def)
		}
	}

	bodyf, err := os.CreateTemp("", "vegeta-")
	if err != nil {
		t.Fatal(err)
	}
	defer bodyf.Close()
	defer os.Remove(bodyf.Name())
	bodyf.WriteString("Hello world!")

	targets := fmt.Sprint(`
		GET http://:6060/
		X-Header: 1
		X-Header: 2

		PUT https://:6060/123

		DELETE http://moo:443/boo

		POST http://foobar.org/fnord
		Authorization: x12345
		@`, bodyf.Name(),
		`


		POST http://foobar.org/fnord/2
		Authorization: x67890
		@`, bodyf.Name(),
		`

		SUBSCRIBE http://foobar.org/sub

		# This is a comment. Lines starting with hash pound are ignored.
		GET http://:6060/
		X-Header: 1
		X-Header: 2`,
		`

		GET http://:8000/
		# This is a comment. Lines starting with hash pound are ignored even inside the target.
		X-Header: 1
		# Another comment.
		X-Header: 2`,
	)

	src := bytes.NewBufferString(strings.TrimSpace(targets))
	read := NewHTTPTargeter(src, []byte{}, http.Header{"Content-Type": []string{"text/plain"}})
	for _, want := range []Target{
		{
			Method: "GET",
			URL:    "http://:6060/",
			Body:   []byte{},
			Header: http.Header{
				"X-Header":     []string{"1", "2"},
				"Content-Type": []string{"text/plain"},
			},
		},
		{
			Method: "PUT",
			URL:    "https://:6060/123",
			Body:   []byte{},
			Header: http.Header{"Content-Type": []string{"text/plain"}},
		},
		{
			Method: "DELETE",
			URL:    "http://moo:443/boo",
			Body:   []byte{},
			Header: http.Header{"Content-Type": []string{"text/plain"}},
		},
		{
			Method: "POST",
			URL:    "http://foobar.org/fnord",
			Body:   []byte("Hello world!"),
			Header: http.Header{
				"Authorization": []string{"x12345"},
				"Content-Type":  []string{"text/plain"},
			},
		},
		{
			Method: "POST",
			URL:    "http://foobar.org/fnord/2",
			Body:   []byte("Hello world!"),
			Header: http.Header{
				"Authorization": []string{"x67890"},
				"Content-Type":  []string{"text/plain"},
			},
		},
		{
			Method: "SUBSCRIBE",
			URL:    "http://foobar.org/sub",
			Body:   []byte{},
			Header: http.Header{"Content-Type": []string{"text/plain"}},
		},
		{ // Preceding comment is ignored and target is parsed correctly.
			Method: "GET",
			URL:    "http://:6060/",
			Body:   []byte{},
			Header: http.Header{
				"X-Header":     []string{"1", "2"},
				"Content-Type": []string{"text/plain"},
			},
		},
		{
			Method: "GET",
			URL:    "http://:8000/",
			Body:   []byte{},
			Header: http.Header{
				"X-Header":     []string{"1", "2"},
				"Content-Type": []string{"text/plain"},
			},
		},
	} {
		var got Target
		if err := read(&got); err != nil {
			t.Fatal(err)
		} else if !reflect.DeepEqual(want, got) {
			t.Fatalf("want: %#v, got: %#v", want, got)
		}
	}
	var got Target
	if err := read(&got); err != ErrNoTargets {
		t.Fatalf("got: %v, want: %v", err, ErrNoTargets)
	} else if !reflect.DeepEqual(got, Target{}) {
		t.Fatalf("got: %v, want: %v", got, nil)
	}
}

func TestNewHTTPTargeter_GRPC(t *testing.T) {
	t.Parallel()

	bodyPath := t.TempDir() + "/request.bin"
	if err := os.WriteFile(bodyPath, []byte("protobytes"), 0600); err != nil {
		t.Fatal(err)
	}

	for _, tc := range []struct {
		name string
		src  string
		want []Target
	}{
		{
			name: "plaintext",
			src:  "test.Echo/Echo grpc://localhost:50051",
			want: []Target{{
				Method: "test.Echo/Echo",
				URL:    "grpc://localhost:50051",
				Header: http.Header{},
			}},
		},
		{
			name: "metadata",
			src: `
				test.Echo/Echo grpc://localhost:50051
				grpc-timeout: 5s`,
			want: []Target{{
				Method: "test.Echo/Echo",
				URL:    "grpc://localhost:50051",
				Header: http.Header{"grpc-timeout": []string{"5s"}},
			}},
		},
		{
			name: "tls",
			src:  "test.Echo/Echo grpcs://localhost:50051",
			want: []Target{{
				Method: "test.Echo/Echo",
				URL:    "grpcs://localhost:50051",
				Header: http.Header{},
			}},
		},
		{
			name: "method without package",
			src:  "Greeter/SayHello grpc://localhost:50051",
			want: []Target{{
				Method: "Greeter/SayHello",
				URL:    "grpc://localhost:50051",
				Header: http.Header{},
			}},
		},
		{
			name: "mixed targets",
			src: `
				GET http://:6060/
				X-Header: 1

				test.Echo/Echo grpc://localhost:50051
				grpc-timeout: 5s

				HEAD http://:6061/
				test.Echo/Echo grpcs://localhost:50052`,
			want: []Target{
				{
					Method: "GET",
					URL:    "http://:6060/",
					Header: http.Header{"X-Header": []string{"1"}},
				},
				{
					Method: "test.Echo/Echo",
					URL:    "grpc://localhost:50051",
					Header: http.Header{"grpc-timeout": []string{"5s"}},
				},
				{
					Method: "HEAD",
					URL:    "http://:6061/",
					Header: http.Header{},
				},
				{
					Method: "test.Echo/Echo",
					URL:    "grpcs://localhost:50052",
					Header: http.Header{},
				},
			},
		},
		{
			name: "body file",
			src: `test.Echo/Echo grpc://localhost:50051
@` + bodyPath,
			want: []Target{{
				Method: "test.Echo/Echo",
				URL:    "grpc://localhost:50051",
				Body:   []byte("protobytes"),
				Header: http.Header{},
			}},
		},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			got, err := ReadAllTargets(NewHTTPTargeter(strings.NewReader(strings.TrimSpace(tc.src)), nil, nil))
			if err != nil {
				t.Fatal(err)
			}
			if !reflect.DeepEqual(got, tc.want) {
				t.Fatalf("want: %#v, got: %#v", tc.want, got)
			}
		})
	}
}

func TestNewHTTPTargeter_GRPCErrors(t *testing.T) {
	t.Parallel()

	for _, tc := range []struct {
		name string
		src  string
		want string
	}{
		{"bad method", "badmethod grpc://localhost:50051", "bad method"},
		{"bad method without slash", "test.Echo grpc://localhost:50051", "bad method"},
		{"bad method with extra slash", "test.Echo/Echo/Extra grpc://localhost:50051", "bad method"},
		{"missing host", "test.Echo/Echo grpc://", "bad URL"},
		{"missing hostname", "test.Echo/Echo grpc://:50051", "bad URL"},
		{"http method with malformed URL", "GET grpc://[::1", "bad URL"},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			var tgt Target
			err := NewHTTPTargeter(strings.NewReader(tc.src), nil, nil)(&tgt)
			if err == nil || !strings.HasPrefix(err.Error(), tc.want) {
				t.Fatalf("got: %v, want prefix: %s", err, tc.want)
			}
		})
	}
}

func TestNewHTTPTargeter_BodyScannerError(t *testing.T) {
	path := t.TempDir() + "/body"
	if err := os.WriteFile(path, []byte("payload"), 0600); err != nil {
		t.Fatal(err)
	}
	for _, tt := range []struct {
		name string
		path string
		want error
	}{
		{"readable", path, ErrNoTargets},
		{"missing", path + ".missing", os.ErrNotExist},
	} {
		t.Run(tt.name, func(t *testing.T) {
			// The unterminated body line arrives with a non-EOF scanner error.
			src := io.MultiReader(strings.NewReader("POST http://example.com\n@"+tt.path), errReader{io.ErrUnexpectedEOF})
			tr := NewHTTPTargeter(src, nil, nil)
			var tgt Target
			if err := tr(&tgt); !errors.Is(err, tt.want) {
				t.Fatalf("got %v, want %v", err, tt.want)
			}
			if tt.want == ErrNoTargets && string(tgt.Body) != "payload" {
				t.Fatalf("got body %q, want payload", tgt.Body)
			}
		})
	}
}

func TestErrNilTarget(t *testing.T) {
	t.Parallel()

	for i, tr := range []Targeter{
		NewStaticTargeter(Target{Method: "GET", URL: "http://foo.bar"}),
		NewJSONTargeter(strings.NewReader(""), nil, nil),
		NewHTTPTargeter(strings.NewReader("GET http://foo.bar"), nil, nil),
	} {
		if got, want := tr(nil), ErrNilTarget; got != want {
			t.Errorf("test #%d: got: %v, want: %v", i, got, want)
		}
	}
}

func BenchmarkJSONTargetEncoding(b *testing.B) {
	b.StopTimer()
	b.ResetTimer()

	targets := make([]Target, 1e5)
	for i := 0; i < cap(targets); i++ {
		targets[i] = Target{
			Method: "POST",
			URL:    "https://goku/12345",
			Body:   []byte("BIG BANG!"),
			Header: http.Header{"Content-Type": []string{"high/energy"}},
		}
	}

	var buf bytes.Buffer
	enc := NewJSONTargetEncoder(&buf)

	b.Run("encode", func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			enc.Encode(&targets[i%len(targets)])
		}
	})

	dec := NewJSONTargeter(&buf, nil, nil)
	b.Run("decode", func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			dec.Decode(&targets[i%len(targets)])
		}
	})
}

func BenchmarkHTTPTargeter(b *testing.B) {
	path := b.TempDir() + "/body"
	if err := os.WriteFile(path, []byte("Hello world!"), 0600); err != nil {
		b.Fatal(err)
	}
	input := strings.Repeat("POST http://foobar.org/fnord\nAuthorization: x12345\n@"+path+"\n", b.N)
	tr := NewHTTPTargeter(strings.NewReader(input), nil, nil)
	b.ResetTimer()
	b.RunParallel(func(pb *testing.PB) {
		var tgt Target
		for pb.Next() {
			if err := tr(&tgt); err != nil {
				b.Fatal(err)
			}
		}
	})
}
