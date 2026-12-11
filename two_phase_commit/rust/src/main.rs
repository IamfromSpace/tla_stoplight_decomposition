use std::error::Error;
use std::net::SocketAddr;
use std::sync::Arc;

use clap::{Parser, ValueEnum};
use tokio::net::TcpListener;
use two_phase_commit::resource_manager::interface::{
    Database, Environment, HandlerLog, HandlerStep, ReadBack, Unavailable,
};
use two_phase_commit::resource_manager::server::router;
use two_phase_commit::resource_manager::sqlite::SqliteDatabase;
use two_phase_commit::transaction_manager;
use two_phase_commit::transaction_manager::http::HttpResourceManager;
use two_phase_commit::transaction_manager::interface::Decision;
use two_phase_commit::transaction_manager::trace_log::{HandlerTraceLog, ReplicaTraceLog};

/// The one resource every resource manager changes, as the transaction manager doesn't say which.
const RESOURCE_ID: &str = "4282a3df-a593-4ec8-80af-edb829659526";

#[derive(Parser)]
enum Command {
    /// Creates a database with a component's tables, for any number of its replicas to share.
    Bootstrap {
        component: Component,
        /// The database file to create.
        #[arg(long)]
        database: String,
    },
    /// Serves a resource manager, as one of any number of replicas sharing its database.
    ResourceManager {
        /// A database file made by bootstrap resource-manager.
        #[arg(long)]
        database: String,
        /// Where to listen, such as 127.0.0.1:0 for any free port. The address taken is printed
        /// once listening.
        #[arg(long)]
        listen: SocketAddr,
    },
    /// Serves a transaction manager, as one of any number of replicas sharing its database.
    TransactionManager {
        /// A database file made by bootstrap transaction-manager.
        #[arg(long)]
        database: String,
        /// Where to listen, such as 127.0.0.1:0 for any free port. The address taken is printed
        /// once listening.
        #[arg(long)]
        listen: SocketAddr,
        /// A resource manager every transaction includes, by the address it listens on. Repeat
        /// for each.
        #[arg(long = "resource-manager", value_name = "ADDRESS", required = true)]
        resource_managers: Vec<SocketAddr>,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum Component {
    ResourceManager,
    TransactionManager,
}

struct ResourceManagerEnvironment {
    database: SqliteDatabase,
}

impl Database for ResourceManagerEnvironment {
    async fn prepare(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.database.prepare(transaction_id).await
    }

    async fn refuse(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.database.refuse(transaction_id).await
    }

    async fn commit(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.database.commit(transaction_id).await
    }

    async fn abort(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.database.abort(transaction_id).await
    }
}

impl HandlerLog for ResourceManagerEnvironment {
    fn record(&self, _: HandlerStep) {}
}

impl Environment for ResourceManagerEnvironment {}

struct TransactionManagerApplication {
    database: transaction_manager::sqlite::SqliteDatabase,
    resource_managers: Vec<HttpResourceManager>,
    trace_log: ReplicaTraceLog,
}

struct TransactionManagerEnvironment<'a> {
    application: &'a TransactionManagerApplication,
    log: HandlerTraceLog<'a>,
}

impl transaction_manager::interface::ApplicationEnvironment for TransactionManagerApplication {
    type HandlerEnvironment<'a> = TransactionManagerEnvironment<'a>;

    fn handler_environment(&self, transaction_id: &str) -> TransactionManagerEnvironment<'_> {
        TransactionManagerEnvironment {
            application: self,
            log: self.trace_log.handler_log(transaction_id),
        }
    }
}

impl transaction_manager::interface::Database for TransactionManagerEnvironment<'_> {
    async fn read_decision(
        &self,
        transaction_id: &str,
    ) -> Result<Option<Decision>, transaction_manager::interface::Unavailable> {
        self.application
            .database
            .read_decision(transaction_id)
            .await
    }

    async fn write_decision(
        &self,
        transaction_id: &str,
        decision: Decision,
    ) -> Result<Decision, transaction_manager::interface::Unavailable> {
        self.application
            .database
            .write_decision(transaction_id, decision)
            .await
    }
}

impl transaction_manager::interface::HandlerLog for TransactionManagerEnvironment<'_> {
    fn record(&self, step: transaction_manager::interface::HandlerStep) {
        self.log.record(step);
    }

    fn observe(&self, observation: transaction_manager::interface::Observation) {
        self.log.observe(observation);
    }
}

impl transaction_manager::interface::Environment for TransactionManagerEnvironment<'_> {
    type ResourceManager = HttpResourceManager;

    fn resource_managers(&self) -> &[HttpResourceManager] {
        &self.application.resource_managers
    }
}

#[tokio::main]
async fn main() -> Result<(), Box<dyn Error>> {
    match Command::parse() {
        Command::Bootstrap {
            component,
            database,
        } => {
            let schema = match component {
                Component::ResourceManager => include_str!("resource_manager/schema.sql"),
                Component::TransactionManager => include_str!("transaction_manager/schema.sql"),
            };
            rusqlite::Connection::open(&database)?.execute_batch(schema)?;
        }
        Command::ResourceManager { database, listen } => {
            let database = SqliteDatabase::open(&database, RESOURCE_ID).await?;
            let listener = TcpListener::bind(listen).await?;
            println!("{}", listener.local_addr()?);
            let environment = Arc::new(ResourceManagerEnvironment { database });
            axum::serve(listener, router(environment)).await?;
        }
        Command::TransactionManager {
            database,
            listen,
            resource_managers,
        } => {
            let database = transaction_manager::sqlite::SqliteDatabase::open(&database).await?;
            let listener = TcpListener::bind(listen).await?;
            println!("{}", listener.local_addr()?);
            let application = Arc::new(TransactionManagerApplication {
                database,
                resource_managers: resource_managers
                    .into_iter()
                    .map(HttpResourceManager::new)
                    .collect(),
                trace_log: ReplicaTraceLog::default(),
            });
            axum::serve(listener, transaction_manager::server::router(application)).await?;
        }
    }
    Ok(())
}
