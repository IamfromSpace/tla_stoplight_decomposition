use super::interface::{
    Environment, HandlerStep, NoVote, ReadBack, ResourceState, TransactionState, Unavailable, Vote,
};

pub async fn handle_prepare(
    environment: &impl Environment,
    transaction_id: &str,
) -> Result<Vote, NoVote> {
    environment.record(HandlerStep::Prepare);
    match environment.prepare(transaction_id).await {
        Ok(ReadBack {
            transaction: Some(TransactionState::InProgress | TransactionState::Success),
            ..
        }) => {
            environment.record(HandlerStep::Vote);
            Ok(Vote::Prepared)
        }
        Ok(ReadBack {
            transaction: None,
            resource: ResourceState::Conflicting,
        }) => {
            environment.record(HandlerStep::Refuse);
            let _ = environment.refuse(transaction_id).await;
            Err(NoVote::Unavailable)
        }
        Ok(ReadBack {
            transaction: Some(TransactionState::Refused),
            ..
        }) => {
            environment.record(HandlerStep::ReportRefusal);
            Ok(Vote::Refused)
        }
        Ok(ReadBack {
            transaction: Some(TransactionState::Fail),
            ..
        }) => {
            environment.record(HandlerStep::Crash);
            Err(NoVote::Aborted)
        }
        _ => {
            environment.record(HandlerStep::Crash);
            Err(NoVote::Unavailable)
        }
    }
}

pub async fn handle_commit(
    environment: &impl Environment,
    transaction_id: &str,
) -> Result<(), Unavailable> {
    environment.record(HandlerStep::Commit);
    environment.commit(transaction_id).await?;
    Ok(())
}

pub async fn handle_abort(
    environment: &impl Environment,
    transaction_id: &str,
) -> Result<(), Unavailable> {
    environment.record(HandlerStep::Abort);
    environment.abort(transaction_id).await?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;

    use super::{handle_abort, handle_commit, handle_prepare};
    use crate::resource_manager::interface::{
        Database, Environment, HandlerLog, HandlerStep as Step, NoVote, ReadBack, ResourceState,
        TransactionState, Unavailable, Vote,
    };

    struct TestEnvironment {
        read_back: Result<ReadBack, Unavailable>,
        requests: Mutex<Vec<&'static str>>,
        steps: Mutex<Vec<Step>>,
    }

    impl TestEnvironment {
        fn new(read_back: Result<ReadBack, Unavailable>) -> Self {
            TestEnvironment {
                read_back,
                requests: Mutex::default(),
                steps: Mutex::default(),
            }
        }
    }

    impl Database for TestEnvironment {
        async fn prepare(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("prepare");
            self.read_back
        }

        async fn refuse(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("refuse");
            self.read_back
        }

        async fn commit(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("commit");
            self.read_back
        }

        async fn abort(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("abort");
            self.read_back
        }
    }

    impl HandlerLog for TestEnvironment {
        fn record(&self, step: Step) {
            self.steps.lock().unwrap().push(step);
        }
    }

    impl Environment for TestEnvironment {}

    #[tokio::test]
    async fn votes_prepared_once_the_transaction_is_in_progress() {
        let environment = TestEnvironment::new(Ok(ReadBack {
            transaction: Some(TransactionState::InProgress),
            resource: ResourceState::Locked,
        }));
        assert_eq!(handle_prepare(&environment, "t").await, Ok(Vote::Prepared));
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Vote]
        );
    }

    #[tokio::test]
    async fn records_a_refusal_without_voting_when_the_resource_conflicts() {
        let environment = TestEnvironment::new(Ok(ReadBack {
            transaction: None,
            resource: ResourceState::Conflicting,
        }));
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Err(NoVote::Unavailable)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare", "refuse"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Refuse]
        );
    }

    #[tokio::test]
    async fn votes_refused_once_the_refusal_is_recorded() {
        let environment = TestEnvironment::new(Ok(ReadBack {
            transaction: Some(TransactionState::Refused),
            resource: ResourceState::Compatible,
        }));
        assert_eq!(handle_prepare(&environment, "t").await, Ok(Vote::Refused));
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::ReportRefusal]
        );
    }

    #[tokio::test]
    async fn votes_prepared_again_once_the_transaction_is_committed() {
        let environment = TestEnvironment::new(Ok(ReadBack {
            transaction: Some(TransactionState::Success),
            resource: ResourceState::Compatible,
        }));
        assert_eq!(handle_prepare(&environment, "t").await, Ok(Vote::Prepared));
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Vote]
        );
    }

    #[tokio::test]
    async fn stops_once_the_transaction_is_aborted() {
        let environment = TestEnvironment::new(Ok(ReadBack {
            transaction: Some(TransactionState::Fail),
            resource: ResourceState::Compatible,
        }));
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Err(NoVote::Aborted)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Crash]
        );
    }

    #[tokio::test]
    async fn stops_preparing_without_the_database() {
        let environment = TestEnvironment::new(Err(Unavailable));
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Err(NoVote::Unavailable)
        );
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Crash]
        );
    }

    #[tokio::test]
    async fn commits_through_the_database() {
        let environment = TestEnvironment::new(Ok(ReadBack {
            transaction: Some(TransactionState::Success),
            resource: ResourceState::Compatible,
        }));
        assert_eq!(handle_commit(&environment, "t").await, Ok(()));
        assert_eq!(*environment.requests.lock().unwrap(), ["commit"]);
        assert_eq!(*environment.steps.lock().unwrap(), [Step::Commit]);
    }

    #[tokio::test]
    async fn aborts_through_the_database() {
        let environment = TestEnvironment::new(Ok(ReadBack {
            transaction: Some(TransactionState::Fail),
            resource: ResourceState::Compatible,
        }));
        assert_eq!(handle_abort(&environment, "t").await, Ok(()));
        assert_eq!(*environment.requests.lock().unwrap(), ["abort"]);
        assert_eq!(*environment.steps.lock().unwrap(), [Step::Abort]);
    }

    #[tokio::test]
    async fn is_unavailable_to_commit_or_abort_without_the_database() {
        let environment = TestEnvironment::new(Err(Unavailable));
        assert_eq!(handle_commit(&environment, "t").await, Err(Unavailable));
        assert_eq!(handle_abort(&environment, "t").await, Err(Unavailable));
    }

    #[test]
    fn handlers_are_send() {
        fn is_send(_: impl Send) {}
        let environment = TestEnvironment::new(Err(Unavailable));
        is_send(handle_prepare(&environment, "t"));
        is_send(handle_commit(&environment, "t"));
        is_send(handle_abort(&environment, "t"));
    }
}
