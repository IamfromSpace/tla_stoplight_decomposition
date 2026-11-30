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
    }
    Ok(())
}
