use rusqlite::types::{FromSql, FromSqlError, FromSqlResult, ToSql, ToSqlOutput, ValueRef};
use rusqlite::{OpenFlags, OptionalExtension, TransactionBehavior};
use tokio_rusqlite::Connection;

use super::interface::{Database, Decision, Unavailable};

const SELECT_DECISION: &str = "SELECT decision FROM decisions WHERE txn_id = ?1";

/// A database already set up by schema.sql.
pub struct SqliteDatabase {
    connection: Connection,
}

impl SqliteDatabase {
    pub async fn open(path: &str) -> rusqlite::Result<Self> {
        let flags = OpenFlags::default().difference(OpenFlags::SQLITE_OPEN_CREATE);
        Ok(SqliteDatabase {
            connection: Connection::open_with_flags(path, flags).await?,
        })
    }
}

impl ToSql for Decision {
    fn to_sql(&self) -> rusqlite::Result<ToSqlOutput<'_>> {
        Ok(ToSqlOutput::from(match self {
            Decision::Committed => "committed",
            Decision::Aborted => "aborted",
        }))
    }
}

impl FromSql for Decision {
    fn column_result(value: ValueRef) -> FromSqlResult<Self> {
        match value.as_str()? {
            "committed" => Ok(Decision::Committed),
            "aborted" => Ok(Decision::Aborted),
            _ => Err(FromSqlError::InvalidType),
        }
    }
}

impl Database for SqliteDatabase {
    async fn read_decision(&self, transaction_id: &str) -> Result<Option<Decision>, Unavailable> {
        let transaction_id = transaction_id.to_owned();
        self.connection
            .call(move |connection| {
                connection
                    .query_row(SELECT_DECISION, [transaction_id], |row| row.get(0))
                    .optional()
            })
            .await
            .map_err(|_: tokio_rusqlite::Error| Unavailable)
    }

    async fn write_decision(
        &self,
        transaction_id: &str,
        decision: Decision,
    ) -> Result<Decision, Unavailable> {
        let transaction_id = transaction_id.to_owned();
        self.connection
            .call(move |connection| {
                let sqlite =
                    connection.transaction_with_behavior(TransactionBehavior::Immediate)?;
                sqlite.execute(
                    "INSERT INTO decisions (txn_id, decision) VALUES (?1, ?2) \
                     ON CONFLICT DO NOTHING",
                    (&transaction_id, decision),
                )?;
                let stored =
                    sqlite.query_row(SELECT_DECISION, [transaction_id], |row| row.get(0))?;
                sqlite.commit()?;
                Ok(stored)
            })
            .await
            .map_err(|_: tokio_rusqlite::Error| Unavailable)
    }
}
