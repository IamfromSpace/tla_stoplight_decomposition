use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::json;
use uuid::Uuid;

use super::interface::{HandlerLog, HandlerStep, Observation};
use super::tla::ToTla;

/// Writes a handler's steps and observations to stderr, one per line, as OTLP JSON log records
/// with the event name TLA_TRACE_STEP. Each carries the handler's random tla_trace.handler id and
/// a tla_trace.step sequence number, to put its trace back together, and the TLA+ as its body.
pub struct HandlerTraceLog {
    handler: Uuid,
    steps: AtomicU64,
}

impl Default for HandlerTraceLog {
    fn default() -> Self {
        HandlerTraceLog {
            handler: Uuid::new_v4(),
            steps: AtomicU64::new(0),
        }
    }
}

impl HandlerTraceLog {
    fn write(&self, tla: String) {
        let record = json!({
            "resourceLogs": [{ "scopeLogs": [{ "logRecords": [{
                "eventName": "TLA_TRACE_STEP",
                "attributes": [
                    {
                        "key": "tla_trace.handler",
                        "value": { "stringValue": self.handler.to_string() },
                    },
                    {
                        "key": "tla_trace.step",
                        "value": {
                            "intValue": self.steps.fetch_add(1, Ordering::Relaxed).to_string(),
                        },
                    },
                ],
                "body": { "stringValue": tla },
            }] }] }],
        });
        // TODO: This blocks the handler. Production wants a non-blocking writer that ships records
        // off for offline analysis, and samples them.
        eprintln!("{record}");
    }
}

impl HandlerLog for HandlerTraceLog {
    fn record(&self, step: HandlerStep) {
        self.write(step.to_tla());
    }

    fn observe(&self, observation: Observation) {
        self.write(observation.to_tla());
    }
}
