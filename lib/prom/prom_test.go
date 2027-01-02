package prom

import (
	"bufio"
	"bytes"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"

	"github.com/prometheus/client_golang/prometheus"
	vegeta "github.com/tsenart/vegeta/v12/lib"
)

func TestMetrics_Observe(t *testing.T) {
	reg := prometheus.NewRegistry()
	pm := NewMetrics()

	if err := pm.Register(reg); err != nil {
		t.Fatal("error registering metrics", err)
	}

	srv := httptest.NewServer(NewHandler(reg, time.Now().UTC()))
	defer srv.Close()

	// XXX: Result timestamps are ignored, since Prometheus aggregates metrics
	// and only assigns timestamps to series in the server once it scrapes.
	// To have accurate timestamps we'd have to implement a remote write integration.

	r := &vegeta.Result{
		URL:      "http://test.com/test1",
		Method:   "GET",
		Code:     500,
		Error:    "Internal Server Error",
		Latency:  100 * time.Millisecond,
		BytesIn:  1000,
		BytesOut: 50,
	}

	pm.Observe(r)

	resp, err := http.Get(srv.URL)
	if err != nil {
		t.Fatalf("failed to get prometheus metrics. err=%s", err)
	}

	if resp.StatusCode != 200 {
		t.Fatalf("status code should be 200. code=%d", resp.StatusCode)
	}

	data, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Errorf("error reading response body: err=%v", err)
	}

	want := map[string]struct{}{
		"request_seconds":    struct{}{},
		"request_bytes_in":   struct{}{},
		"request_bytes_out":  struct{}{},
		"request_fail_count": struct{}{},
	}

	t.Log(string(data))

	sc := bufio.NewScanner(bytes.NewReader(data))
	for len(want) > 0 && sc.Scan() {
		if f := strings.Fields(sc.Text()); len(f) >= 3 && f[0] == "#" && f[1] == "HELP" {
			delete(want, f[2])
		}
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("error parsing prometheus metrics. err=%v", err)
	}

	if len(want) > 0 {
		t.Errorf("missing metrics: %v", want)
	}
}
