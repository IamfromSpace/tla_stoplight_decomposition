use std::sync::Arc;

use axum::Router;
use axum::extract::{Path, State};
use axum::http::StatusCode;
use axum::routing::put;

use super::handler::handle;
use super::interface::{ApplicationEnvironment, Decision, Unavailable};

/// Serves the handler at /committed_transactions/{id}, with an environment of its own for each
/// request. A PUT commits if every resource manager prepares, answering once every resource manager
/// has heard the decision: 200 if committed or 409 if aborted. Until then, it answers 503 to ask
/// again.
pub fn router<A: ApplicationEnvironment + Send + 'static>(application: Arc<A>) -> Router {
    Router::new()
        .route("/committed_transactions/{transaction_id}", put(commit::<A>))
        .with_state(application)
}

async fn commit<A: ApplicationEnvironment + Send + 'static>(
    State(application): State<Arc<A>>,
    Path(transaction_id): Path<String>,
) -> StatusCode {
    let environment = application.handler_environment(&transaction_id);
    match handle(&environment, &transaction_id).await {
        Ok(Decision::Committed) => StatusCode::OK,
        Ok(Decision::Aborted) => StatusCode::CONFLICT,
        Err(Unavailable) => StatusCode::SERVICE_UNAVAILABLE,
    }
}
