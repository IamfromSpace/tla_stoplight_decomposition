use super::interface::{
    Environment, HandlerStep, PrepareOutcome, ReadBack, ResourceState, TransactionState,
    Unavailable,
};

pub async fn handle_prepare(
    environment: &impl Environment,
    transaction_id: &str,
) -> Result<PrepareOutcome, Unavailable> {
    environment.record(HandlerStep::Prepare);
    let read_back = match environment.prepare(transaction_id).await {
        Ok(ReadBack {
            transaction: None,
            resource: ResourceState::Conflicting,
        }) => {
            environment.record(HandlerStep::Refuse);
            environment.refuse(transaction_id).await
        }
        read_back => read_back,
    };
    match read_back {
        Ok(ReadBack {
            transaction: Some(TransactionState::InProgress | TransactionState::Success),
            ..
        }) => {
            environment.record(HandlerStep::Vote);
            Ok(PrepareOutcome::Prepared)
        }
        Ok(ReadBack {
            transaction: Some(TransactionState::Refused),
            ..
        }) => {
            environment.record(HandlerStep::ReportRefusal);
            Ok(PrepareOutcome::Refused)
        }
        Ok(ReadBack {
            transaction: Some(TransactionState::Fail),
            ..
        }) => {
            environment.record(HandlerStep::Crash);
            Ok(PrepareOutcome::AlreadyAborted)
        }
        _ => {
            environment.record(HandlerStep::Crash);
            Err(Unavailable)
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
        Database, Environment, HandlerLog, HandlerStep as Step, PrepareOutcome, ReadBack,
        ResourceState, TransactionState, Unavailable,
    };

    struct TestEnvironment {
        read_backs: Mutex<Vec<Result<ReadBack, Unavailable>>>,
        requests: Mutex<Vec<&'static str>>,
        steps: Mutex<Vec<Step>>,
    }

    impl TestEnvironment {
        fn new(read_backs: Vec<Result<ReadBack, Unavailable>>) -> Self {
            TestEnvironment {
                read_backs: Mutex::new(read_backs),
                requests: Mutex::default(),
                steps: Mutex::default(),
            }
        }
    }

    impl Database for TestEnvironment {
        async fn prepare(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("prepare");
            self.read_backs.lock().unwrap().remove(0)
        }

        async fn refuse(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("refuse");
            self.read_backs.lock().unwrap().remove(0)
        }

        async fn commit(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("commit");
            self.read_backs.lock().unwrap().remove(0)
        }

        async fn abort(&self, _: &str) -> Result<ReadBack, Unavailable> {
            self.requests.lock().unwrap().push("abort");
            self.read_backs.lock().unwrap().remove(0)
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
        let environment = TestEnvironment::new(vec![Ok(ReadBack {
            transaction: Some(TransactionState::InProgress),
            resource: ResourceState::Locked,
        })]);
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Ok(PrepareOutcome::Prepared)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Vote]
        );
    }

    #[tokio::test]
    async fn refuses_and_reports_it_when_the_resource_conflicts() {
        let environment = TestEnvironment::new(vec![
            Ok(ReadBack {
                transaction: None,
                resource: ResourceState::Conflicting,
            }),
            Ok(ReadBack {
                transaction: Some(TransactionState::Refused),
                resource: ResourceState::Conflicting,
            }),
        ]);
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Ok(PrepareOutcome::Refused)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare", "refuse"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Refuse, Step::ReportRefusal]
        );
    }

    #[tokio::test]
    async fn votes_prepared_if_another_prepare_beat_the_refusal() {
        let environment = TestEnvironment::new(vec![
            Ok(ReadBack {
                transaction: None,
                resource: ResourceState::Conflicting,
            }),
            Ok(ReadBack {
                transaction: Some(TransactionState::InProgress),
                resource: ResourceState::Locked,
            }),
        ]);
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Ok(PrepareOutcome::Prepared)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare", "refuse"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Refuse, Step::Vote]
        );
    }

    #[tokio::test]
    async fn refuses_only_once() {
        let environment = TestEnvironment::new(vec![
            Ok(ReadBack {
                transaction: None,
                resource: ResourceState::Conflicting,
            }),
            Ok(ReadBack {
                transaction: None,
                resource: ResourceState::Conflicting,
            }),
        ]);
        assert_eq!(handle_prepare(&environment, "t").await, Err(Unavailable));
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare", "refuse"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Refuse, Step::Crash]
        );
    }

    #[tokio::test]
    async fn crashes_without_a_reply_to_the_refusal() {
        let environment = TestEnvironment::new(vec![
            Ok(ReadBack {
                transaction: None,
                resource: ResourceState::Conflicting,
            }),
            Err(Unavailable),
        ]);
        assert_eq!(handle_prepare(&environment, "t").await, Err(Unavailable));
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare", "refuse"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Refuse, Step::Crash]
        );
    }

    #[tokio::test]
    async fn votes_refused_once_the_refusal_is_recorded() {
        let environment = TestEnvironment::new(vec![Ok(ReadBack {
            transaction: Some(TransactionState::Refused),
            resource: ResourceState::Compatible,
        })]);
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Ok(PrepareOutcome::Refused)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::ReportRefusal]
        );
    }

    #[tokio::test]
    async fn votes_prepared_again_once_the_transaction_is_committed() {
        let environment = TestEnvironment::new(vec![Ok(ReadBack {
            transaction: Some(TransactionState::Success),
            resource: ResourceState::Compatible,
        })]);
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Ok(PrepareOutcome::Prepared)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Vote]
        );
    }

    #[tokio::test]
    async fn answers_already_aborted_without_voting() {
        let environment = TestEnvironment::new(vec![Ok(ReadBack {
            transaction: Some(TransactionState::Fail),
            resource: ResourceState::Compatible,
        })]);
        assert_eq!(
            handle_prepare(&environment, "t").await,
            Ok(PrepareOutcome::AlreadyAborted)
        );
        assert_eq!(*environment.requests.lock().unwrap(), ["prepare"]);
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Crash]
        );
    }

    #[tokio::test]
    async fn stops_preparing_without_the_database() {
        let environment = TestEnvironment::new(vec![Err(Unavailable)]);
        assert_eq!(handle_prepare(&environment, "t").await, Err(Unavailable));
        assert_eq!(
            *environment.steps.lock().unwrap(),
            [Step::Prepare, Step::Crash]
        );
    }

    #[tokio::test]
    async fn commits_through_the_database() {
        let environment = TestEnvironment::new(vec![Ok(ReadBack {
            transaction: Some(TransactionState::Success),
            resource: ResourceState::Compatible,
        })]);
        assert_eq!(handle_commit(&environment, "t").await, Ok(()));
        assert_eq!(*environment.requests.lock().unwrap(), ["commit"]);
        assert_eq!(*environment.steps.lock().unwrap(), [Step::Commit]);
    }

    #[tokio::test]
    async fn aborts_through_the_database() {
        let environment = TestEnvironment::new(vec![Ok(ReadBack {
            transaction: Some(TransactionState::Fail),
            resource: ResourceState::Compatible,
        })]);
        assert_eq!(handle_abort(&environment, "t").await, Ok(()));
        assert_eq!(*environment.requests.lock().unwrap(), ["abort"]);
        assert_eq!(*environment.steps.lock().unwrap(), [Step::Abort]);
    }

    #[tokio::test]
    async fn is_unavailable_to_commit_or_abort_without_the_database() {
        let environment = TestEnvironment::new(vec![Err(Unavailable), Err(Unavailable)]);
        assert_eq!(handle_commit(&environment, "t").await, Err(Unavailable));
        assert_eq!(handle_abort(&environment, "t").await, Err(Unavailable));
    }

    #[test]
    fn handlers_are_send() {
        fn is_send(_: impl Send) {}
        let environment = TestEnvironment::new(vec![]);
        is_send(handle_prepare(&environment, "t"));
        is_send(handle_commit(&environment, "t"));
        is_send(handle_abort(&environment, "t"));
    }
}
