//! Mirrors two_phase_commit_transaction_manager_handlers_sync_environment.tla for a single handler,
//! and fuzzes it.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use rand::SeedableRng;
use rand::rngs::StdRng;
use rand::seq::IndexedRandom;
use tokio::task::yield_now;

use super::handler::handle;
use super::interface::{
    Database, Decision, Environment, HandlerLog, HandlerStep, Observation, ResourceManager,
    Unavailable, Vote,
};
use super::tla::{Message, Request, Response};

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Step {
    Respond(Request, Response),
}

struct SyncEnvironment {
    outbox: Vec<Request>,
    responses: BTreeMap<Request, Response>,
    reads_waiting_since_decision_heard: Vec<Request>,
}

impl SyncEnvironment {
    fn new() -> Self {
        SyncEnvironment {
            outbox: Vec::new(),
            responses: BTreeMap::new(),
            reads_waiting_since_decision_heard: Vec::new(),
        }
    }

    fn received(&self) -> impl Iterator<Item = Message> + '_ {
        self.responses
            .values()
            .filter_map(|response| match *response {
                Response::Received(message) => Some(message),
                Response::Unavailable | Response::Acknowledged => None,
            })
    }

    fn heard_decision(&self) -> Option<Decision> {
        self.received().find_map(|message| match message {
            Message::Reply(decision) => decision,
            Message::Vote(..) => None,
        })
    }

    fn possible_decisions(&self) -> Vec<Decision> {
        let heard_refusal = self
            .received()
            .any(|message| matches!(message, Message::Vote(_, Vote::Refused)));
        match self.heard_decision() {
            Some(decision) => vec![decision],
            None if heard_refusal => vec![Decision::Aborted],
            None => vec![Decision::Aborted, Decision::Committed],
        }
    }

    // A read can miss the decision until it's heard, and after, only if it was already waiting.
    fn can_miss_decision(&self, request: Request) -> bool {
        request == Request::ReadDecision
            && (self.heard_decision().is_none()
                || self.reads_waiting_since_decision_heard.contains(&request))
    }

    fn possible_responses(&self, request: Request) -> Vec<Response> {
        let mut responses = vec![Response::Unavailable];
        match request {
            Request::ReadDecision | Request::WriteDecision(_) => {
                for decision in self.possible_decisions() {
                    responses.push(Response::Received(Message::Reply(Some(decision))));
                }
                if self.can_miss_decision(request) {
                    responses.push(Response::Received(Message::Reply(None)));
                }
            }
            Request::Prepare(rm) => {
                responses.push(Response::Received(Message::Vote(rm, Vote::Prepared)));
                if self.heard_decision() != Some(Decision::Committed) {
                    responses.push(Response::Received(Message::Vote(rm, Vote::Refused)));
                }
            }
            Request::Commit(_) | Request::Abort(_) => responses.push(Response::Acknowledged),
        }
        responses
    }

    fn next(&self) -> Vec<Step> {
        let mut steps = Vec::new();
        for &request in &self.outbox {
            if !self.responses.contains_key(&request) {
                for response in self.possible_responses(request) {
                    steps.push(Step::Respond(request, response));
                }
            }
        }
        steps
    }

    fn take(&mut self, step: Step) {
        let Step::Respond(request, response) = step;
        let heard_decision_before = self.heard_decision().is_some();
        self.responses.insert(request, response);
        // The reads still waiting when the first decision is heard have been waiting since it,
        // until each is answered.
        if !heard_decision_before && self.heard_decision().is_some() {
            self.reads_waiting_since_decision_heard = self.outbox.clone();
        }
        let responses = &self.responses;
        self.reads_waiting_since_decision_heard.retain(|waiting| {
            *waiting == Request::ReadDecision && !responses.contains_key(waiting)
        });
    }

    fn send(&mut self, request: Request) {
        if !self.outbox.contains(&request) {
            self.outbox.push(request);
        }
    }
}

const YES_VOTE_WEIGHT: f64 = 8.0;
const FAILURE_WEIGHT: f64 = 0.125;

#[derive(Clone, Debug, PartialEq)]
pub(super) enum TraceEntry {
    Handler(HandlerStep),
    Environment { taken: Step, considered: Vec<Step> },
    Observed(Observation),
}

struct Fuzzer {
    random: StdRng,
    environment: SyncEnvironment,
    trace: Vec<TraceEntry>,
}

impl Fuzzer {
    fn step(&mut self) {
        let considered = self.environment.next();
        let taken = *considered
            .choose_weighted(&mut self.random, |step| match step {
                Step::Respond(_, Response::Received(Message::Vote(_, Vote::Prepared))) => {
                    YES_VOTE_WEIGHT
                }
                Step::Respond(_, Response::Unavailable) => FAILURE_WEIGHT,
                Step::Respond(..) => 1.0,
            })
            .expect("a pending request can always fail");
        self.environment.take(taken);
        self.trace
            .push(TraceEntry::Environment { taken, considered });
    }
}

async fn call(fuzzer: &Mutex<Fuzzer>, request: Request) -> Response {
    fuzzer.lock().unwrap().environment.send(request);
    loop {
        yield_now().await;
        let mut fuzzer = fuzzer.lock().unwrap();
        if let Some(&response) = fuzzer.environment.responses.get(&request) {
            return response;
        }
        fuzzer.step();
    }
}

pub(super) struct FuzzedEnvironment {
    fuzzer: Arc<Mutex<Fuzzer>>,
    resource_managers: Vec<FuzzedResourceManager>,
}

pub(super) struct FuzzedResourceManager {
    rm: usize,
    fuzzer: Arc<Mutex<Fuzzer>>,
}

impl FuzzedEnvironment {
    pub(super) fn new(seed: u64, resource_managers: usize) -> Self {
        let fuzzer = Arc::new(Mutex::new(Fuzzer {
            random: StdRng::seed_from_u64(seed),
            environment: SyncEnvironment::new(),
            trace: Vec::new(),
        }));
        FuzzedEnvironment {
            resource_managers: (0..resource_managers)
                .map(|rm| FuzzedResourceManager {
                    rm,
                    fuzzer: fuzzer.clone(),
                })
                .collect(),
            fuzzer,
        }
    }

    fn decision(&self) -> Option<Decision> {
        self.fuzzer.lock().unwrap().environment.heard_decision()
    }

    pub(super) fn trace(&self) -> Vec<TraceEntry> {
        self.fuzzer.lock().unwrap().trace.clone()
    }
}

impl Database for FuzzedEnvironment {
    async fn read_decision(&self, _: &str) -> Result<Option<Decision>, Unavailable> {
        match call(&self.fuzzer, Request::ReadDecision).await {
            Response::Received(Message::Reply(decision)) => Ok(decision),
            Response::Unavailable => Err(Unavailable),
            response => unreachable!("{response:?}"),
        }
    }

    async fn write_decision(&self, _: &str, decision: Decision) -> Result<Decision, Unavailable> {
        let write = Request::WriteDecision(decision);
        match call(&self.fuzzer, write).await {
            Response::Received(Message::Reply(Some(stands))) => Ok(stands),
            Response::Unavailable => Err(Unavailable),
            response => unreachable!("{response:?}"),
        }
    }
}

impl HandlerLog for FuzzedEnvironment {
    fn record(&self, step: HandlerStep) {
        let mut fuzzer = self.fuzzer.lock().unwrap();
        fuzzer.trace.push(TraceEntry::Handler(step));
    }

    fn observe(&self, observation: Observation) {
        let mut fuzzer = self.fuzzer.lock().unwrap();
        fuzzer.trace.push(TraceEntry::Observed(observation));
    }
}

impl Environment for FuzzedEnvironment {
    type ResourceManager = FuzzedResourceManager;

    fn resource_managers(&self) -> &[FuzzedResourceManager] {
        &self.resource_managers
    }
}

impl ResourceManager for FuzzedResourceManager {
    async fn prepare(&self, _: &str, _: Duration) -> Result<Vote, Unavailable> {
        match call(&self.fuzzer, Request::Prepare(self.rm)).await {
            Response::Received(Message::Vote(_, vote)) => Ok(vote),
            Response::Unavailable => Err(Unavailable),
            response => unreachable!("{response:?}"),
        }
    }

    async fn commit(&self, _: &str) -> Result<(), Unavailable> {
        match call(&self.fuzzer, Request::Commit(self.rm)).await {
            Response::Acknowledged => Ok(()),
            Response::Unavailable => Err(Unavailable),
            response => unreachable!("{response:?}"),
        }
    }

    async fn abort(&self, _: &str) -> Result<(), Unavailable> {
        match call(&self.fuzzer, Request::Abort(self.rm)).await {
            Response::Acknowledged => Ok(()),
            Response::Unavailable => Err(Unavailable),
            response => unreachable!("{response:?}"),
        }
    }
}

#[test]
fn next_follows_the_specification() {
    let mut environment = SyncEnvironment::new();
    assert_eq!(environment.next(), []);

    let read = Request::ReadDecision;
    let undecided = Response::Received(Message::Reply(None));
    let aborted = Response::Received(Message::Reply(Some(Decision::Aborted)));
    let committed = Response::Received(Message::Reply(Some(Decision::Committed)));
    environment.send(read);
    assert_eq!(
        environment.next(),
        [
            Step::Respond(read, Response::Unavailable),
            Step::Respond(read, aborted),
            Step::Respond(read, committed),
            Step::Respond(read, undecided),
        ]
    );

    let write = Request::WriteDecision(Decision::Aborted);
    let prepare = Request::Prepare(1);
    environment.take(Step::Respond(read, committed));
    environment.send(write);
    environment.send(prepare);
    assert_eq!(
        environment.next(),
        [
            Step::Respond(write, Response::Unavailable),
            Step::Respond(write, committed),
            Step::Respond(prepare, Response::Unavailable),
            Step::Respond(
                prepare,
                Response::Received(Message::Vote(1, Vote::Prepared))
            ),
        ]
    );
}

#[test]
fn a_refusal_rules_out_a_commit() {
    let mut environment = SyncEnvironment::new();
    let prepare = Request::Prepare(0);
    let write = Request::WriteDecision(Decision::Aborted);
    environment.send(prepare);
    environment.take(Step::Respond(
        prepare,
        Response::Received(Message::Vote(0, Vote::Refused)),
    ));
    environment.send(write);
    assert_eq!(
        environment.next(),
        [
            Step::Respond(write, Response::Unavailable),
            Step::Respond(
                write,
                Response::Received(Message::Reply(Some(Decision::Aborted)))
            ),
        ]
    );
}

// The handler always reads first, but the rule doesn't rely on it.
#[test]
fn only_a_read_waiting_when_the_decision_is_heard_can_miss_it() {
    let read = Request::ReadDecision;
    let write = Request::WriteDecision(Decision::Committed);
    let committed = Response::Received(Message::Reply(Some(Decision::Committed)));

    let mut environment = SyncEnvironment::new();
    environment.send(write);
    environment.send(read);
    environment.take(Step::Respond(write, committed));
    assert_eq!(
        environment.next(),
        [
            Step::Respond(read, Response::Unavailable),
            Step::Respond(read, committed),
            Step::Respond(read, Response::Received(Message::Reply(None))),
        ]
    );

    let mut environment = SyncEnvironment::new();
    environment.send(write);
    environment.take(Step::Respond(write, committed));
    environment.send(read);
    assert_eq!(
        environment.next(),
        [
            Step::Respond(read, Response::Unavailable),
            Step::Respond(read, committed),
        ]
    );
}

#[test]
fn responds_to_each_request_once() {
    let mut environment = SyncEnvironment::new();
    let prepare = Request::Prepare(0);
    let abort = Request::Abort(1);
    let refused = Response::Received(Message::Vote(0, Vote::Refused));
    environment.send(prepare);
    environment.send(abort);
    environment.take(Step::Respond(prepare, refused));
    assert_eq!(environment.responses.get(&prepare), Some(&refused));
    assert_eq!(
        environment.next(),
        [
            Step::Respond(abort, Response::Unavailable),
            Step::Respond(abort, Response::Acknowledged),
        ]
    );
}

#[tokio::test]
async fn traces_both_sides_in_order() {
    use HandlerStep::*;
    use Taken::{Environment, Handler, Observed};

    #[derive(Debug, PartialEq)]
    enum Taken {
        Handler(HandlerStep),
        Environment(Step),
        Observed(Observation),
    }

    let undecided = Response::Received(Message::Reply(None));
    let committed = Response::Received(Message::Reply(Some(Decision::Committed)));
    let prepared = |rm| Response::Received(Message::Vote(rm, Vote::Prepared));
    let write = Request::WriteDecision(Decision::Committed);

    // A seed whose run commits through its own write.
    let environment = FuzzedEnvironment::new(0, 2);
    assert_eq!(handle(&environment, "t").await, Ok(Decision::Committed));
    let taken: Vec<Taken> = environment
        .trace()
        .into_iter()
        .map(|entry| match entry {
            TraceEntry::Handler(step) => Handler(step),
            TraceEntry::Environment { taken, .. } => Environment(taken),
            TraceEntry::Observed(observation) => Observed(observation),
        })
        .collect();
    assert_eq!(
        taken,
        [
            Handler(Start),
            Environment(Step::Respond(Request::ReadDecision, undecided)),
            Observed(Observation::ReadDecision(Ok(None))),
            Handler(Collect),
            Handler(RequestPrepare(0)),
            Handler(RequestPrepare(1)),
            Environment(Step::Respond(Request::Prepare(1), prepared(1))),
            Environment(Step::Respond(Request::Prepare(0), prepared(0))),
            Observed(Observation::Prepare(0, Ok(Vote::Prepared))),
            Handler(ReceivePrepared(0)),
            Observed(Observation::Prepare(1, Ok(Vote::Prepared))),
            Handler(ReceivePrepared(1)),
            Handler(Commit),
            Environment(Step::Respond(write, committed)),
            Observed(Observation::WriteDecision(
                Decision::Committed,
                Ok(Decision::Committed)
            )),
            Handler(Learn(Decision::Committed)),
            Handler(Broadcast(0)),
            Handler(Broadcast(1)),
            Environment(Step::Respond(Request::Commit(0), Response::Acknowledged)),
            Observed(Observation::Inform(0, Decision::Committed, Ok(()))),
            Environment(Step::Respond(Request::Commit(1), Response::Acknowledged)),
            Observed(Observation::Inform(1, Decision::Committed, Ok(()))),
        ]
    );
}

#[tokio::test]
async fn traces_the_steps_considered_with_the_one_taken() {
    let environment = FuzzedEnvironment::new(0, 2);
    let _ = handle(&environment, "t").await;
    let trace = environment.trace();
    let TraceEntry::Environment { taken, considered } = &trace[1] else {
        panic!("the fuzzer steps as soon as the handler reads");
    };
    assert!(considered.contains(taken));
    let read = Request::ReadDecision;
    assert_eq!(
        *considered,
        [
            Step::Respond(read, Response::Unavailable),
            Step::Respond(
                read,
                Response::Received(Message::Reply(Some(Decision::Aborted)))
            ),
            Step::Respond(
                read,
                Response::Received(Message::Reply(Some(Decision::Committed)))
            ),
            Step::Respond(read, Response::Received(Message::Reply(None))),
        ]
    );
}

#[tokio::test]
async fn reports_the_decision_that_stands() {
    for seed in 0..1000 {
        let environment = FuzzedEnvironment::new(seed, 2);
        if let Ok(decision) = handle(&environment, "t").await {
            assert_eq!(environment.decision(), Some(decision), "seed {seed}");
        }
    }
}

const SEARCHED_SEEDS: u64 = 10_000;

#[tokio::test]
async fn reaches_every_result() {
    let mut unseen = vec![
        Ok(Decision::Committed),
        Ok(Decision::Aborted),
        Err(Unavailable),
    ];
    for seed in 0..SEARCHED_SEEDS {
        let result = handle(&FuzzedEnvironment::new(seed, 2), "t").await;
        unseen.retain(|&expected| expected != result);
        if unseen.is_empty() {
            return;
        }
    }
    panic!("{unseen:?} never happened in {SEARCHED_SEEDS} seeds, far too many to be bad luck");
}

#[tokio::test]
async fn completes_concurrent_calls_in_any_order() {
    let mut unseen = vec![0, 1];
    for seed in 0..SEARCHED_SEEDS {
        let environment = FuzzedEnvironment::new(seed, 2);
        let resource_managers = environment.resource_managers();
        let finished_first = tokio::select! {
            biased;
            _ = resource_managers[0].prepare("t", Duration::ZERO) => 0,
            _ = resource_managers[1].prepare("t", Duration::ZERO) => 1,
        };
        unseen.retain(|&rm| rm != finished_first);
        if unseen.is_empty() {
            return;
        }
    }
    panic!(
        "{unseen:?} never finished first in {SEARCHED_SEEDS} seeds, far too many to be bad luck"
    );
}
