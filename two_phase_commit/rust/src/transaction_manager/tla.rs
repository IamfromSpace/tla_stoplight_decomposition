//! What a handler logs, as two_phase_commit_transaction_manager_handler_trace_steps.tla parses
//! it.

use super::interface::{Decision, HandlerStep, Observation, Vote};

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Message {
    Vote(usize, Vote),
    Reply(Option<Decision>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Request {
    ReadDecision,
    WriteDecision(Decision),
    Prepare(usize),
    Commit(usize),
    Abort(usize),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Outcome {
    Received(Message),
    Unavailable,
    Acknowledged,
}

pub(super) trait ToTla {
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

#[cfg(test)]
mod tests {
    use super::{Message, Outcome, Request, ToTla};
    use crate::transaction_manager::interface::{
        Decision, HandlerStep, Observation, Unavailable, Vote,
    };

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
}
