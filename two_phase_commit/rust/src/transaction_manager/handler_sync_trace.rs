//! Writes the fuzzer's traces for two_phase_commit_transaction_manager_handler_sync_trace.tla to
//! check.

use std::fs;
use std::path::Path;
use std::process::Command;

use super::handler::handle;
use super::handler_sync_environment::{FuzzedEnvironment, Step, TraceEntry};
use super::interface::HandlerStep;
use super::tla::{Request, Response, ToTla};

fn step_fields(step: &Step) -> String {
    let Step::Respond(request, response) = step;
    format!(
        r#"environment |-> "Respond", request |-> {}, response |-> {}"#,
        request.to_tla(),
        response.to_tla()
    )
}

impl ToTla for Step {
    fn to_tla(&self) -> String {
        format!("[ {} ]", step_fields(self))
    }
}

impl ToTla for TraceEntry {
    fn to_tla(&self) -> String {
        match self {
            TraceEntry::Handler(step) => step.to_tla(),
            TraceEntry::Environment { taken, considered } => {
                let considered: Vec<String> = considered.iter().map(Step::to_tla).collect();
                format!(
                    "[ {}, considered |-> << {} >> ]",
                    step_fields(taken),
                    considered.join(", ")
                )
            }
            TraceEntry::Observed(observation) => observation.to_tla(),
        }
    }
}

impl ToTla for [TraceEntry] {
    fn to_tla(&self) -> String {
        let entries: Vec<String> = self.iter().map(TraceEntry::to_tla).collect();
        format!("<< {} >>", entries.join(", "))
    }
}

#[test]
fn writes_an_environment_step_as_the_trace_spec_parses_it() {
    assert_eq!(
        Step::Respond(Request::ReadDecision, Response::Unavailable).to_tla(),
        r#"[ environment |-> "Respond", request |-> [ kind |-> "ReadDecision" ], response |-> [ kind |-> "Unavailable" ] ]"#
    );
}

#[test]
fn writes_an_environment_entry_as_the_step_taken_with_those_considered() {
    let unavailable = Step::Respond(Request::Abort(0), Response::Unavailable);
    let acknowledged = Step::Respond(Request::Abort(0), Response::Acknowledged);
    let entry = TraceEntry::Environment {
        taken: acknowledged,
        considered: vec![unavailable, acknowledged],
    };
    assert_eq!(
        entry.to_tla(),
        r#"[ environment |-> "Respond", request |-> [ kind |-> "Abort", rm |-> 0 ], response |-> [ kind |-> "Acknowledged" ], considered |-> << [ environment |-> "Respond", request |-> [ kind |-> "Abort", rm |-> 0 ], response |-> [ kind |-> "Unavailable" ] ], [ environment |-> "Respond", request |-> [ kind |-> "Abort", rm |-> 0 ], response |-> [ kind |-> "Acknowledged" ] ] >> ]"#
    );
}

#[test]
fn writes_a_trace_as_a_sequence_of_its_entries() {
    let trace = [
        TraceEntry::Handler(HandlerStep::Start),
        TraceEntry::Handler(HandlerStep::Collect),
    ];
    assert_eq!(
        trace.to_tla(),
        r#"<< [ handler |-> "Start" ], [ handler |-> "Collect" ] >>"#
    );
}

const FUZZED_MODULE: &str = "two_phase_commit_transaction_manager_handler_sync_trace_fuzzed";

const FUZZED_CONFIG: &str = r#"
SPECIFICATION TraceSpec

CONSTANT
    Traces <- Fuzzed
    Handler = h
    ResourceManagers = { r1, r2 }
    Txn = "t"
    Idle = Idle
    Reading = Reading
    Collecting = Collecting
    Committed = Committed
    Aborted = Aborted
    Database = Database
    Insert = Insert
    Select = Select
    DoNothing = DoNothing
    PrepareMsg = PrepareMsg
    PreparedMsg = PreparedMsg
    RefusedMsg = RefusedMsg
    CommitMsg = CommitMsg
    AbortMsg = AbortMsg
    Unavailable = Unavailable
    Acknowledged = Acknowledged

INVARIANT
    TypeOK
    ConsideredEveryStep
    ConsideredOnlyPossibleSteps

PROPERTY
    ImplementsHandlerInSyncEnvironment
"#;

#[tokio::test]
async fn every_fuzzed_trace_is_a_behavior_that_considers_exactly_the_possible_steps() {
    let mut traces = Vec::new();
    for seed in 1..=1_000 {
        let environment = FuzzedEnvironment::new(seed, 2);
        let _ = handle(&environment, "t").await;
        traces.push(environment.trace().to_tla());
    }

    let scratch = tempfile::tempdir().unwrap();
    let directory = scratch.path();
    let specifications = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    for entry in fs::read_dir(specifications).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "tla") {
            fs::copy(&path, directory.join(path.file_name().unwrap())).unwrap();
        }
    }
    let module = format!(
        "---- MODULE {FUZZED_MODULE} ----\n\
         EXTENDS two_phase_commit_transaction_manager_handler_sync_trace\n\
         Fuzzed ==\n    << {} >>\n\
         ====\n",
        traces.join(",\n       ")
    );
    let module_file = format!("{FUZZED_MODULE}.tla");
    let config_file = format!("{FUZZED_MODULE}.cfg");
    fs::write(directory.join(&module_file), module).unwrap();
    fs::write(directory.join(&config_file), FUZZED_CONFIG).unwrap();

    let tlc = Command::new("tlc")
        .current_dir(directory)
        .arg(&module_file)
        .arg("-config")
        .arg(&config_file)
        .output()
        .expect("tlc should be on the PATH");
    assert!(
        tlc.status.success(),
        "TLC rejected the fuzzed traces, where trace n is seed n:\n{}{}",
        String::from_utf8_lossy(&tlc.stdout),
        String::from_utf8_lossy(&tlc.stderr)
    );
}
