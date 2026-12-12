---- MODULE two_phase_commit_transaction_manager_replica_sync_trace_rejected ----

(* A trace no replica can log, which TLC must reject.  The second handler starts
   only after the first has heard the commit it wrote, yet its read misses the
   commit.  The commit was recorded before the first handler heard it, and the
   second logs its start before sending its read, so its read ran after the
   commit.  It's the last of the examples, with the second handler's read sent
   later, and only one trace, since TLC stops at the first it rejects. *)

EXTENDS two_phase_commit_transaction_manager_replica_sync_trace_examples

\* A handler's steps, each paired with the handler's number
LOCAL LoggedBy(handler, steps) == [ i \in DOMAIN steps |-> << handler, steps[i] >> ]

Rejected == << LoggedBy(0, CommitThroughItsOwnWrite) \o LoggedBy(1, MissedCommit) >>

====
