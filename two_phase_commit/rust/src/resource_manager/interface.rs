#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unavailable;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransactionState {
    InProgress,
    Success,
    Fail,
    Refused,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceState {
    Compatible,
    Conflicting,
    Locked,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReadBack {
    pub transaction: Option<TransactionState>,
    pub resource: ResourceState,
}

/// The database of two_phase_commit_resource_manager_db.tla, as each transaction sees it: any
/// request can be repeated, and each reads back the states it leaves.
pub trait Database: Sync {
    fn prepare(
        &self,
        transaction_id: &str,
    ) -> impl Future<Output = Result<ReadBack, Unavailable>> + Send;
    fn refuse(
        &self,
        transaction_id: &str,
    ) -> impl Future<Output = Result<ReadBack, Unavailable>> + Send;
    fn commit(
        &self,
        transaction_id: &str,
    ) -> impl Future<Output = Result<ReadBack, Unavailable>> + Send;
    fn abort(
        &self,
        transaction_id: &str,
    ) -> impl Future<Output = Result<ReadBack, Unavailable>> + Send;
}
