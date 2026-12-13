package main

import (
	"testing"
	"time"

	vegeta "github.com/tsenart/vegeta/v12/lib"
)

// TestRateFlagSet checks -rate parsing, starting from the 50/1s default
// that attack sets before flags are parsed.
func TestRateFlagSet(t *testing.T) {
	for _, tc := range []struct {
		in      string
		want    vegeta.Rate
		wantErr bool
	}{
		{in: "infinity", want: vegeta.Rate{Freq: 0, Per: time.Second}},
		{in: "0", want: vegeta.Rate{Freq: 0, Per: time.Second}},
		{in: "10", want: vegeta.Rate{Freq: 10, Per: time.Second}},
		{in: "100/ms", want: vegeta.Rate{Freq: 100, Per: time.Millisecond}},
		{in: "5/2s", want: vegeta.Rate{Freq: 5, Per: 2 * time.Second}},
		{in: "abc", wantErr: true},
	} {
		t.Run(tc.in, func(t *testing.T) {
			r := vegeta.Rate{Freq: 50, Per: time.Second}
			f := rateFlag{&r}
			err := f.Set(tc.in)
			if tc.wantErr {
				if err == nil {
					t.Fatalf("Set(%q) = nil error, want error", tc.in)
				}
				return
			}
			if err != nil {
				t.Fatalf("Set(%q) unexpected error: %v", tc.in, err)
			}
			if r != tc.want {
				t.Errorf("Set(%q): got %+v, want %+v", tc.in, r, tc.want)
			}
		})
	}
}
