use std::sync::Arc;

use axum::Router;
use axum::extract::{Path, State};
use axum::http::StatusCode;
use axum::routing::put;

use super::handler::handle;
use super::interface::{Decision, Environment, Unavailable};

/// Serves the handler at /committed_transactions/{id}. A PUT commits if every resource manager
/// prepares, answering once every resource manager has heard the decision: 200 if committed or 409
/// if aborted. Until then, it answers 503 to ask again.
pub fn router<E: Environment + Send + 'static>(environment: Arc<E>) -> Router {
    Router::new()
        .route("/committed_transactions/{transaction_id}", put(commit::<E>))
        .with_state(environment)
}

async fn commit<E: Environment + Send + 'static>(
    State(environment): State<Arc<E>>,
    Path(transaction_id): Path<String>,
) -> StatusCode {
    match handle(&*environment, &transaction_id).await {
        Ok(Decision::Committed) => StatusCode::OK,
        Ok(Decision::Aborted) => StatusCode::CONFLICT,
        Err(Unavailable) => StatusCode::SERVICE_UNAVAILABLE,
    }
}
