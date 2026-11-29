-- The transaction manager's table, as in two_phase_commit_transaction_manager_handlers.tla
CREATE TABLE decisions (txn_id TEXT PRIMARY KEY, decision TEXT NOT NULL) STRICT;
