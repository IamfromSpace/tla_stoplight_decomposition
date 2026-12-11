use std::time::Duration;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unavailable;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vote {
    Prepared,
    Refused,
}

pub trait ResourceManager: Sync {
    /// Never returns two different votes for the same transaction.
    fn prepare(
        &self,
        transaction_id: &str,
        timeout: Duration,
    ) -> impl Future<Output = Result<Vote, Unavailable>> + Send;
    fn commit(&self, transaction_id: &str) -> impl Future<Output = Result<(), Unavailable>> + Send;
    fn abort(&self, transaction_id: &str) -> impl Future<Output = Result<(), Unavailable>> + Send;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Decision {
    Committed,
    Aborted,
}

pub trait Database: Sync {
    fn read_decision(
        &self,
        transaction_id: &str,
    ) -> impl Future<Output = Result<Option<Decision>, Unavailable>> + Send;
    /// Only the first decision written for a transaction stands, and it's what this returns.
    fn write_decision(
        &self,
        transaction_id: &str,
        decision: Decision,
    ) -> impl Future<Output = Result<Decision, Unavailable>> + Send;
}

/// A step of two_phase_commit_transaction_manager_handlers.tla, by one handler, with resource
/// managers numbered as in [`Environment::resource_managers`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandlerStep {
    Start,
    Collect,
    Learn(Decision),
    RequestPrepare(usize),
    ReceivePrepared(usize),
    Commit,
    Abort,
    Timeout,
    Broadcast(usize),
}

/// What one of a handler's requests came back with, with resource managers numbered as in
/// [`Environment::resource_managers`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Observation {
    ReadDecision(Result<Option<Decision>, Unavailable>),
    WriteDecision(Decision, Result<Decision, Unavailable>),
    Prepare(usize, Result<Vote, Unavailable>),
    Inform(usize, Decision, Result<(), Unavailable>),
}

pub trait HandlerLog: Sync {
    /// Hears of each step as the handler takes it, so a step that sends a request comes just
    /// before the request does.
    fn record(&self, step: HandlerStep);
    /// Hears what each request came back with as the handler gets it, before any step it takes
    /// on it.
    fn observe(&self, observation: Observation);
}

pub trait Environment: Database + HandlerLog {
    type ResourceManager: ResourceManager;
    fn resource_managers(&self) -> &[Self::ResourceManager];
}

/// Shared by every handler, giving each an environment of its own, for the transaction it handles.
pub trait ApplicationEnvironment: Sync {
    type HandlerEnvironment<'a>: Environment + Send
    where
        Self: 'a;
    fn handler_environment(&self, transaction_id: &str) -> Self::HandlerEnvironment<'_>;
}
