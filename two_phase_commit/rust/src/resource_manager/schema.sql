-- A resource manager's tables, which start empty: a resource without a row has a count of zero
CREATE TABLE transactions (
    id TEXT PRIMARY KEY,
    status TEXT NOT NULL CHECK (status IN ('in_progress', 'success', 'fail', 'refused'))
);
CREATE TABLE resources (id TEXT PRIMARY KEY, count INTEGER NOT NULL);
CREATE TABLE locks (resource_id TEXT PRIMARY KEY, transaction_id TEXT NOT NULL);
