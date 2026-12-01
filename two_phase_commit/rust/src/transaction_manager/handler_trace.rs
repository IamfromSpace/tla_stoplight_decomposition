//! Writes the fuzzer's traces for two_phase_commit_transaction_manager_handler_trace.tla to replay.

use std::fs;
use std::path::Path;
use std::process::Command;

use super::handler::handle;
use super::handler_environment::{FuzzedEnvironment, Step, TraceEntry};
use super::interface::{Decision, HandlerStep, Vote};
use super::tla::{Outcome, Request, ToTla};

fn step_fields(step: &Step) -> String {
    match step {
        Step::Vote(rm, vote) => format!(
            r#"environment |-> "Vote", rm |-> {rm}, vote |-> {}"#,
            vote.to_tla()
        ),
        Step::Reply(decision) => format!(
            r#"environment |-> "Reply", decision |-> {}"#,
            decision.to_tla()
        ),
        Step::Pair(request, outcome) => format!(
            r#"environment |-> "Pair", request |-> {}, outcome |-> {}"#,
            request.to_tla(),
            outcome.to_tla()
        ),
    }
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
fn writes_environment_steps_as_the_trace_spec_parses_them() {
    for (step, tla) in [
        (
            Step::Vote(1, Vote::Prepared),
            r#"[ environment |-> "Vote", rm |-> 1, vote |-> "Prepared" ]"#,
        ),
        (
            Step::Reply(Some(Decision::Aborted)),
            r#"[ environment |-> "Reply", decision |-> "Aborted" ]"#,
        ),
        (
            Step::Pair(Request::ReadDecision, Outcome::Unavailable),
            r#"[ environment |-> "Pair", request |-> [ kind |-> "ReadDecision" ], outcome |-> [ kind |-> "Unavailable" ] ]"#,
        ),
    ] {
        assert_eq!(step.to_tla(), tla);
    }
}

#[test]
fn writes_an_environment_entry_as_the_step_taken_with_those_considered() {
    let entry = TraceEntry::Environment {
        taken: Step::Reply(None),
        considered: vec![Step::Reply(None), Step::Reply(Some(Decision::Aborted))],
    };
    assert_eq!(
        entry.to_tla(),
        r#"[ environment |-> "Reply", decision |-> "None", considered |-> << [ environment |-> "Reply", decision |-> "None" ], [ environment |-> "Reply", decision |-> "Aborted" ] >> ]"#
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

const FUZZED_MODULE: &str = "two_phase_commit_transaction_manager_handler_trace_fuzzed";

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
    Undecided = Undecided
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
         EXTENDS two_phase_commit_transaction_manager_handler_trace\n\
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
