use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::json;
use uuid::Uuid;

use super::interface::{HandlerLog, HandlerStep, Observation};
use super::tla::ToTla;

/// Writes the steps and observations of a replica's handlers to stderr, one per line, as OTLP
/// JSON log records with the event name TLA_TRACE_STEP and the TLA+ as their body. To put the
/// replica's traces back together, each names the replica, by a random id, as its
/// service.instance.id, and carries its tla_trace.transaction, its handler's random
/// tla_trace.handler id, and a tla_trace.step number that orders it among all of the replica's
/// records.
pub struct ReplicaTraceLog {
    id: Uuid,
    steps: AtomicU64,
}

impl Default for ReplicaTraceLog {
    fn default() -> Self {
        ReplicaTraceLog {
            id: Uuid::new_v4(),
            steps: AtomicU64::new(0),
        }
    }
}

impl ReplicaTraceLog {
    pub fn handler_log(&self, transaction_id: &str) -> HandlerTraceLog<'_> {
        HandlerTraceLog {
            replica: self,
            transaction: transaction_id.to_owned(),
            handler: Uuid::new_v4(),
        }
    }

    fn write(&self, transaction: &str, handler: Uuid, tla: String) {
        let record = json!({
            "resourceLogs": [{
                "resource": { "attributes": [{
                    "key": "service.instance.id",
                    "value": { "stringValue": self.id.to_string() },
                }] },
                "scopeLogs": [{ "logRecords": [{
                    "eventName": "TLA_TRACE_STEP",
                    "attributes": [
                        {
                            "key": "tla_trace.transaction",
                            "value": { "stringValue": transaction },
                        },
                        {
                            "key": "tla_trace.handler",
                            "value": { "stringValue": handler.to_string() },
                        },
                        {
                            "key": "tla_trace.step",
                            "value": {
                                "intValue": self.steps.fetch_add(1, Ordering::Relaxed).to_string(),
                            },
                        },
                    ],
                    "body": { "stringValue": tla },
                }] }],
            }],
        });
        // TODO: This blocks the handler. Production wants a non-blocking writer that ships records
        // off for offline analysis, and samples them.
        eprintln!("{record}");
    }
}

/// A handler's part of its replica's trace log.
pub struct HandlerTraceLog<'a> {
    replica: &'a ReplicaTraceLog,
    transaction: String,
    handler: Uuid,
}

impl HandlerLog for HandlerTraceLog<'_> {
    fn record(&self, step: HandlerStep) {
        self.replica
            .write(&self.transaction, self.handler, step.to_tla());
    }

    fn observe(&self, observation: Observation) {
        self.replica
            .write(&self.transaction, self.handler, observation.to_tla());
    }
}
