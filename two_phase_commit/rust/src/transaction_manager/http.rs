use std::net::SocketAddr;
use std::time::Duration;

use hyper::{Method, Request, StatusCode};
use hyper_util::client::legacy::Client;
use hyper_util::client::legacy::connect::HttpConnector;
use hyper_util::rt::TokioExecutor;
use percent_encoding::{NON_ALPHANUMERIC, utf8_percent_encode};

use super::interface::{ResourceManager, Unavailable, Vote};

/// A resource manager served by [`crate::resource_manager::server::router`].
pub struct HttpResourceManager {
    client: Client<HttpConnector, String>,
    address: SocketAddr,
}

impl HttpResourceManager {
    pub fn new(address: SocketAddr) -> Self {
        HttpResourceManager {
            client: Client::builder(TokioExecutor::new()).build_http(),
            address,
        }
    }

    fn prepared_transaction_uri(&self, transaction_id: &str) -> String {
        format!(
            "http://{}/prepared_transactions/{}",
            self.address,
            utf8_percent_encode(transaction_id, NON_ALPHANUMERIC)
        )
    }

    async fn send(&self, method: Method, uri: String) -> Result<StatusCode, Unavailable> {
        let request = Request::builder()
            .method(method)
            .uri(uri)
            .body(String::new())
            .map_err(|_: hyper::http::Error| Unavailable)?;
        let response = self
            .client
            .request(request)
            .await
            .map_err(|_: hyper_util::client::legacy::Error| Unavailable)?;
        Ok(response.status())
    }
}

impl ResourceManager for HttpResourceManager {
    async fn prepare(&self, transaction_id: &str, timeout: Duration) -> Result<Vote, Unavailable> {
        let put = self.send(Method::PUT, self.prepared_transaction_uri(transaction_id));
        match tokio::time::timeout(timeout, put).await {
            Ok(Ok(StatusCode::OK)) => Ok(Vote::Prepared),
            Ok(Ok(StatusCode::CONFLICT)) => Ok(Vote::Refused),
            // Including 410: aborted, so it may or may not have voted to prepare
            _ => Err(Unavailable),
        }
    }

    async fn commit(&self, transaction_id: &str) -> Result<(), Unavailable> {
        let uri = self.prepared_transaction_uri(transaction_id) + "/commit";
        match self.send(Method::PUT, uri).await? {
            StatusCode::OK => Ok(()),
            _ => Err(Unavailable),
        }
    }

    async fn abort(&self, transaction_id: &str) -> Result<(), Unavailable> {
        let uri = self.prepared_transaction_uri(transaction_id);
        match self.send(Method::DELETE, uri).await? {
            StatusCode::OK => Ok(()),
            _ => Err(Unavailable),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use tokio::net::TcpListener;
    use tokio::time::timeout;

    use super::HttpResourceManager;
    use crate::transaction_manager::interface::{ResourceManager, Unavailable};

    #[tokio::test]
    async fn gives_up_on_a_vote_at_the_timeout() {
        let unresponsive = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let client = HttpResourceManager::new(unresponsive.local_addr().unwrap());
        let prepare = client.prepare("t", Duration::from_millis(10));
        assert_eq!(
            timeout(Duration::from_secs(1), prepare).await,
            Ok(Err(Unavailable))
        );
    }
}
