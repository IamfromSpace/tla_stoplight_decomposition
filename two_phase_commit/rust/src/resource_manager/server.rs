use std::sync::Arc;

use axum::Router;
use axum::extract::{Path, State};
use axum::http::StatusCode;
use axum::routing::put;

use super::handler::{handle_abort, handle_commit, handle_prepare};
use super::interface::{Environment, PrepareOutcome, Unavailable};

/// Serves the handlers at /prepared_transactions/{id}. A PUT prepares, answering 200 for a vote to
/// prepare, 409 for a refusal, 410 if aborted, or 503 to ask again. A DELETE aborts and a PUT to
/// its /commit commits, each answering 200 once done or 503 to ask again.
pub fn router<E: Environment + Send + 'static>(environment: Arc<E>) -> Router {
    Router::new()
        .route(
            "/prepared_transactions/{transaction_id}",
            put(prepare::<E>).delete(abort::<E>),
        )
        .route(
            "/prepared_transactions/{transaction_id}/commit",
            put(commit::<E>),
        )
        .with_state(environment)
}

async fn prepare<E: Environment + Send + 'static>(
    State(environment): State<Arc<E>>,
    Path(transaction_id): Path<String>,
) -> StatusCode {
    match handle_prepare(&*environment, &transaction_id).await {
        Ok(PrepareOutcome::Prepared) => StatusCode::OK,
        Ok(PrepareOutcome::Refused) => StatusCode::CONFLICT,
        Ok(PrepareOutcome::AlreadyAborted) => StatusCode::GONE,
        Err(Unavailable) => StatusCode::SERVICE_UNAVAILABLE,
    }
}

async fn commit<E: Environment + Send + 'static>(
    State(environment): State<Arc<E>>,
    Path(transaction_id): Path<String>,
) -> StatusCode {
    match handle_commit(&*environment, &transaction_id).await {
        Ok(()) => StatusCode::OK,
        Err(Unavailable) => StatusCode::SERVICE_UNAVAILABLE,
    }
}

async fn abort<E: Environment + Send + 'static>(
    State(environment): State<Arc<E>>,
    Path(transaction_id): Path<String>,
) -> StatusCode {
    match handle_abort(&*environment, &transaction_id).await {
        Ok(()) => StatusCode::OK,
        Err(Unavailable) => StatusCode::SERVICE_UNAVAILABLE,
    }
}
