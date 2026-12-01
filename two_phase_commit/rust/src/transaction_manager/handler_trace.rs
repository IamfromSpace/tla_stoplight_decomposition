//! Writes the fuzzer's traces for two_phase_commit_transaction_manager_handler_trace.tla to replay.

use std::fs;
use std::path::Path;
use std::process::Command;

use super::handler::handle;
use super::handler_environment::{FuzzedEnvironment, Message, Outcome, Request, Step, TraceEntry};
use super::interface::{Decision, HandlerStep, Observation, Unavailable, Vote};

trait ToTla {
    fn to_tla(&self) -> String;
}

impl ToTla for Decision {
    fn to_tla(&self) -> String {
        match self {
            Decision::Committed => r#""Committed""#,
            Decision::Aborted => r#""Aborted""#,
        }
        .to_string()
    }
}

impl ToTla for Option<Decision> {
    fn to_tla(&self) -> String {
        match self {
            Some(decision) => decision.to_tla(),
            None => r#""None""#.to_string(),
        }
    }
}

impl ToTla for Vote {
    fn to_tla(&self) -> String {
        match self {
            Vote::Prepared => r#""Prepared""#,
            Vote::Refused => r#""Refused""#,
        }
        .to_string()
    }
}

impl ToTla for Request {
    fn to_tla(&self) -> String {
        match self {
            Request::ReadDecision => r#"[ kind |-> "ReadDecision" ]"#.to_string(),
            Request::WriteDecision(decision) => format!(
                r#"[ kind |-> "WriteDecision", decision |-> {} ]"#,
                decision.to_tla()
            ),
            Request::Prepare(rm) => format!(r#"[ kind |-> "Prepare", rm |-> {rm} ]"#),
            Request::Commit(rm) => format!(r#"[ kind |-> "Commit", rm |-> {rm} ]"#),
            Request::Abort(rm) => format!(r#"[ kind |-> "Abort", rm |-> {rm} ]"#),
        }
    }
}

impl ToTla for Message {
    fn to_tla(&self) -> String {
        match self {
            Message::Vote(rm, vote) => format!(
                r#"[ kind |-> "Vote", rm |-> {rm}, vote |-> {} ]"#,
                vote.to_tla()
            ),
            Message::Reply(decision) => format!(
                r#"[ kind |-> "Reply", decision |-> {} ]"#,
                decision.to_tla()
            ),
        }
    }
}

impl ToTla for Outcome {
    fn to_tla(&self) -> String {
        match self {
            Outcome::Received(message) => format!(
                r#"[ kind |-> "Received", message |-> {} ]"#,
                message.to_tla()
            ),
            Outcome::Unavailable => r#"[ kind |-> "Unavailable" ]"#.to_string(),
            Outcome::Acknowledged => r#"[ kind |-> "Acknowledged" ]"#.to_string(),
        }
    }
}

impl ToTla for HandlerStep {
    fn to_tla(&self) -> String {
        match self {
            HandlerStep::Start => r#"[ handler |-> "Start" ]"#.to_string(),
            HandlerStep::Collect => r#"[ handler |-> "Collect" ]"#.to_string(),
            HandlerStep::Learn(decision) => format!(
                r#"[ handler |-> "Learn", decision |-> {} ]"#,
                decision.to_tla()
            ),
            HandlerStep::RequestPrepare(rm) => {
                format!(r#"[ handler |-> "RequestPrepare", rm |-> {rm} ]"#)
            }
            HandlerStep::ReceivePrepared(rm) => {
                format!(r#"[ handler |-> "ReceivePrepared", rm |-> {rm} ]"#)
            }
            HandlerStep::Commit => r#"[ handler |-> "Commit" ]"#.to_string(),
            HandlerStep::Abort => r#"[ handler |-> "Abort" ]"#.to_string(),
            HandlerStep::Timeout => r#"[ handler |-> "Timeout" ]"#.to_string(),
            HandlerStep::Broadcast(rm) => format!(r#"[ handler |-> "Broadcast", rm |-> {rm} ]"#),
        }
    }
}

impl ToTla for Observation {
    fn to_tla(&self) -> String {
        let (request, outcome) = match *self {
            Observation::ReadDecision(read) => (
                Request::ReadDecision,
                read.map_or(Outcome::Unavailable, |decision| {
                    Outcome::Received(Message::Reply(decision))
                }),
            ),
            Observation::WriteDecision(proposal, written) => (
                Request::WriteDecision(proposal),
                written.map_or(Outcome::Unavailable, |decision| {
                    Outcome::Received(Message::Reply(Some(decision)))
                }),
            ),
            Observation::Prepare(rm, vote) => (
                Request::Prepare(rm),
                vote.map_or(Outcome::Unavailable, |vote| {
                    Outcome::Received(Message::Vote(rm, vote))
                }),
            ),
            Observation::Inform(rm, decision, informed) => (
                match decision {
                    Decision::Committed => Request::Commit(rm),
                    Decision::Aborted => Request::Abort(rm),
                },
                informed.map_or(Outcome::Unavailable, |()| Outcome::Acknowledged),
            ),
        };
        format!(
            r#"[ observed |-> "Pair", request |-> {}, outcome |-> {} ]"#,
            request.to_tla(),
            outcome.to_tla()
        )
    }
}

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
fn writes_requests_and_outcomes_as_the_trace_spec_parses_them() {
    for (request, tla) in [
        (Request::ReadDecision, r#"[ kind |-> "ReadDecision" ]"#),
        (
            Request::WriteDecision(Decision::Committed),
            r#"[ kind |-> "WriteDecision", decision |-> "Committed" ]"#,
        ),
        (Request::Prepare(0), r#"[ kind |-> "Prepare", rm |-> 0 ]"#),
        (Request::Commit(1), r#"[ kind |-> "Commit", rm |-> 1 ]"#),
        (Request::Abort(0), r#"[ kind |-> "Abort", rm |-> 0 ]"#),
    ] {
        assert_eq!(request.to_tla(), tla);
    }

    for (outcome, tla) in [
        (
            Outcome::Received(Message::Vote(1, Vote::Refused)),
            r#"[ kind |-> "Received", message |-> [ kind |-> "Vote", rm |-> 1, vote |-> "Refused" ] ]"#,
        ),
        (
            Outcome::Received(Message::Reply(None)),
            r#"[ kind |-> "Received", message |-> [ kind |-> "Reply", decision |-> "None" ] ]"#,
        ),
        (Outcome::Unavailable, r#"[ kind |-> "Unavailable" ]"#),
        (Outcome::Acknowledged, r#"[ kind |-> "Acknowledged" ]"#),
    ] {
        assert_eq!(outcome.to_tla(), tla);
    }
}

#[test]
fn writes_steps_as_the_trace_spec_parses_them() {
    use HandlerStep::*;

    for (step, tla) in [
        (Start, r#"[ handler |-> "Start" ]"#),
        (Collect, r#"[ handler |-> "Collect" ]"#),
        (
            Learn(Decision::Aborted),
            r#"[ handler |-> "Learn", decision |-> "Aborted" ]"#,
        ),
        (
            RequestPrepare(0),
            r#"[ handler |-> "RequestPrepare", rm |-> 0 ]"#,
        ),
        (
            ReceivePrepared(1),
            r#"[ handler |-> "ReceivePrepared", rm |-> 1 ]"#,
        ),
        (Commit, r#"[ handler |-> "Commit" ]"#),
        (Abort, r#"[ handler |-> "Abort" ]"#),
        (Timeout, r#"[ handler |-> "Timeout" ]"#),
        (Broadcast(1), r#"[ handler |-> "Broadcast", rm |-> 1 ]"#),
    ] {
        assert_eq!(step.to_tla(), tla);
    }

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
fn writes_an_observation_as_the_pair_the_handler_saw() {
    for (observation, tla) in [
        (
            Observation::ReadDecision(Ok(None)),
            r#"[ observed |-> "Pair", request |-> [ kind |-> "ReadDecision" ], outcome |-> [ kind |-> "Received", message |-> [ kind |-> "Reply", decision |-> "None" ] ] ]"#,
        ),
        (
            Observation::WriteDecision(Decision::Committed, Ok(Decision::Aborted)),
            r#"[ observed |-> "Pair", request |-> [ kind |-> "WriteDecision", decision |-> "Committed" ], outcome |-> [ kind |-> "Received", message |-> [ kind |-> "Reply", decision |-> "Aborted" ] ] ]"#,
        ),
        (
            Observation::Prepare(1, Ok(Vote::Refused)),
            r#"[ observed |-> "Pair", request |-> [ kind |-> "Prepare", rm |-> 1 ], outcome |-> [ kind |-> "Received", message |-> [ kind |-> "Vote", rm |-> 1, vote |-> "Refused" ] ] ]"#,
        ),
        (
            Observation::Inform(0, Decision::Aborted, Err(Unavailable)),
            r#"[ observed |-> "Pair", request |-> [ kind |-> "Abort", rm |-> 0 ], outcome |-> [ kind |-> "Unavailable" ] ]"#,
        ),
        (
            Observation::Inform(1, Decision::Committed, Ok(())),
            r#"[ observed |-> "Pair", request |-> [ kind |-> "Commit", rm |-> 1 ], outcome |-> [ kind |-> "Acknowledged" ] ]"#,
        ),
    ] {
        assert_eq!(observation.to_tla(), tla);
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
