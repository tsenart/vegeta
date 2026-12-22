package vegeta

import (
	"bytes"
	"slices"
	"strings"
	"testing"
)

func TestNewTextReporterErrorSet(t *testing.T) {
	for _, tt := range []struct {
		name   string
		errors []string
		want   string
	}{
		{
			name:   "sorted",
			errors: []string{"500 Internal Server Error", "connection refused", "400 Bad Request", "404 Not Found"},
			want:   "Error Set:\n400 Bad Request\n404 Not Found\n500 Internal Server Error\nconnection refused\n",
		},
		{
			name: "empty",
			want: "Error Set:\n",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			m := &Metrics{Errors: slices.Clone(tt.errors)}
			var report bytes.Buffer
			if err := NewTextReporter(m).Report(&report); err != nil {
				t.Fatal(err)
			}
			if !strings.HasSuffix(report.String(), "\n"+tt.want) {
				t.Errorf("report = %q, want suffix %q", report.String(), "\n"+tt.want)
			}
			if !slices.Equal(m.Errors, tt.errors) {
				t.Errorf("metrics errors = %q, want %q", m.Errors, tt.errors)
			}
		})
	}
}
