use rusqlite::types::{FromSql, FromSqlError, FromSqlResult, ValueRef};
use rusqlite::{OpenFlags, OptionalExtension, TransactionBehavior};
use tokio_rusqlite::Connection;

use super::interface::{Database, ReadBack, ResourceState, TransactionState, Unavailable};

/// A database already set up by schema.sql, where every transaction changes the one resource it's
/// opened with.
pub struct SqliteDatabase {
    connection: Connection,
    resource_id: String,
}

impl SqliteDatabase {
    pub async fn open(path: &str, resource_id: &str) -> rusqlite::Result<Self> {
        let flags = OpenFlags::default().difference(OpenFlags::SQLITE_OPEN_CREATE);
        Ok(SqliteDatabase {
            connection: Connection::open_with_flags(path, flags).await?,
            resource_id: resource_id.to_owned(),
        })
    }

    async fn transactionally_write_then_read_back(
        &self,
        transaction_id: &str,
        write: fn(&mut rusqlite::Transaction, &str, &str) -> rusqlite::Result<()>,
    ) -> Result<ReadBack, Unavailable> {
        let transaction_id = transaction_id.to_owned();
        let resource_id = self.resource_id.clone();
        self.connection
            .call(move |connection| {
                let mut sqlite =
                    connection.transaction_with_behavior(TransactionBehavior::Immediate)?;
                write(&mut sqlite, &transaction_id, &resource_id)?;
                let read_back = read_back(&sqlite, &transaction_id, &resource_id)?;
                sqlite.commit()?;
                Ok(read_back)
            })
            .await
            .map_err(|_: tokio_rusqlite::Error| Unavailable)
    }
}

fn read_back(
    sqlite: &rusqlite::Connection,
    transaction_id: &str,
    resource_id: &str,
) -> rusqlite::Result<ReadBack> {
    let transaction = sqlite
        .query_row(
            "SELECT status FROM transactions WHERE id = ?1",
            [transaction_id],
            |row| row.get(0),
        )
        .optional()?;
    let lock_holder: Option<String> = sqlite
        .query_row(
            "SELECT transaction_id FROM locks WHERE resource_id = ?1",
            [resource_id],
            |row| row.get(0),
        )
        .optional()?;
    let resource = match lock_holder {
        None => ResourceState::Compatible,
        Some(holder) if holder == transaction_id => ResourceState::Locked,
        Some(_) => ResourceState::Conflicting,
    };
    Ok(ReadBack {
        transaction,
        resource,
    })
}

impl FromSql for TransactionState {
    fn column_result(value: ValueRef) -> FromSqlResult<Self> {
        match value.as_str()? {
            "in_progress" => Ok(TransactionState::InProgress),
            "success" => Ok(TransactionState::Success),
            "fail" => Ok(TransactionState::Fail),
            "refused" => Ok(TransactionState::Refused),
            _ => Err(FromSqlError::InvalidType),
        }
    }
}

impl Database for SqliteDatabase {
    async fn prepare(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.transactionally_write_then_read_back(
            transaction_id,
            |sqlite, transaction_id, resource_id| {
                let writes = sqlite.savepoint()?;
                let began = writes.execute(
                    "INSERT INTO transactions (id, status) VALUES (?1, 'in_progress') \
                     ON CONFLICT (id) DO NOTHING",
                    [transaction_id],
                )? == 1;
                let locked = writes.execute(
                    "INSERT INTO locks (resource_id, transaction_id) VALUES (?1, ?2) \
                     ON CONFLICT (resource_id) DO NOTHING",
                    [resource_id, transaction_id],
                )? == 1;
                // Dropping the savepoint instead rolls both back
                if began && locked {
                    writes.commit()?;
                }
                Ok(())
            },
        )
        .await
    }

    async fn refuse(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.transactionally_write_then_read_back(transaction_id, |sqlite, transaction_id, _| {
            sqlite.execute(
                "INSERT INTO transactions (id, status) VALUES (?1, 'refused') \
                 ON CONFLICT (id) DO NOTHING",
                [transaction_id],
            )?;
            Ok(())
        })
        .await
    }

    async fn commit(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.transactionally_write_then_read_back(
            transaction_id,
            |sqlite, transaction_id, resource_id| {
                sqlite.execute(
                    "UPDATE transactions SET status = 'success' \
                     WHERE id = ?1 AND status = 'in_progress'",
                    [transaction_id],
                )?;
                let unlocked = sqlite.execute(
                    "DELETE FROM locks WHERE resource_id = ?1 AND transaction_id = ?2",
                    [resource_id, transaction_id],
                )? == 1;
                if unlocked {
                    sqlite.execute(
                        "INSERT INTO resources (id, count) VALUES (?1, 1) \
                         ON CONFLICT (id) DO UPDATE SET count = count + 1",
                        [resource_id],
                    )?;
                }
                Ok(())
            },
        )
        .await
    }

    async fn abort(&self, transaction_id: &str) -> Result<ReadBack, Unavailable> {
        self.transactionally_write_then_read_back(
            transaction_id,
            |sqlite, transaction_id, resource_id| {
                sqlite.execute(
                    "INSERT INTO transactions (id, status) VALUES (?1, 'fail') \
                     ON CONFLICT (id) DO UPDATE SET status = 'fail' WHERE status = 'in_progress'",
                    [transaction_id],
                )?;
                sqlite.execute(
                    "DELETE FROM locks WHERE resource_id = ?1 AND transaction_id = ?2",
                    [resource_id, transaction_id],
                )?;
                Ok(())
            },
        )
        .await
    }
}
