---- MODULE two_phase_commit_transaction_manager_replica_sync_trace_examples ----

(* Traces from a replica of a transaction manager serving two resource managers,
   one for each transaction. *)

EXTENDS two_phase_commit_transaction_manager_handlers_sync_trace

\* A handler's steps, each paired with the handler's number
LOCAL LoggedBy(handler, steps) == [ i \in DOMAIN steps |-> << handler, steps[i] >> ]

CommitThroughItsOwnWrite ==
    << [ handler |-> "Start" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "ReadDecision" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "None" ] ] ],
       [ handler |-> "Collect" ],
       [ handler |-> "RequestPrepare", rm |-> 0 ],
       [ handler |-> "RequestPrepare", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Prepare", rm |-> 1 ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Vote", rm |-> 1, vote |-> "Prepared" ] ] ],
       [ handler |-> "ReceivePrepared", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Prepare", rm |-> 0 ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Vote", rm |-> 0, vote |-> "Prepared" ] ] ],
       [ handler |-> "ReceivePrepared", rm |-> 0 ],
       [ handler |-> "Commit" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "WriteDecision", decision |-> "Committed" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "Committed" ] ] ],
       [ handler |-> "Learn", decision |-> "Committed" ],
       [ handler |-> "Broadcast", rm |-> 0 ],
       [ handler |-> "Broadcast", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Commit", rm |-> 1 ],
         response |-> [ kind |-> "Acknowledged" ] ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Commit", rm |-> 0 ],
         response |-> [ kind |-> "Acknowledged" ] ] >>

\* A commit another handler wrote, which this one reads back
CommitReadBack ==
    << [ handler |-> "Start" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "ReadDecision" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "Committed" ] ] ],
       [ handler |-> "Learn", decision |-> "Committed" ],
       [ handler |-> "Broadcast", rm |-> 0 ],
       [ handler |-> "Broadcast", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Commit", rm |-> 1 ],
         response |-> [ kind |-> "Acknowledged" ] ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Commit", rm |-> 0 ],
         response |-> [ kind |-> "Acknowledged" ] ] >>

AbortOnARefusal ==
    << [ handler |-> "Start" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "ReadDecision" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "None" ] ] ],
       [ handler |-> "Collect" ],
       [ handler |-> "RequestPrepare", rm |-> 0 ],
       [ handler |-> "RequestPrepare", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Prepare", rm |-> 1 ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Vote", rm |-> 1, vote |-> "Prepared" ] ] ],
       [ handler |-> "ReceivePrepared", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Prepare", rm |-> 0 ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Vote", rm |-> 0, vote |-> "Refused" ] ] ],
       [ handler |-> "Abort" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "WriteDecision", decision |-> "Aborted" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "Aborted" ] ] ],
       [ handler |-> "Learn", decision |-> "Aborted" ],
       [ handler |-> "Broadcast", rm |-> 0 ],
       [ handler |-> "Broadcast", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Abort", rm |-> 0 ],
         response |-> [ kind |-> "Acknowledged" ] ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Abort", rm |-> 1 ],
         response |-> [ kind |-> "Acknowledged" ] ] >>

AbortWhenUnavailable ==
    << [ handler |-> "Start" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "ReadDecision" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "None" ] ] ],
       [ handler |-> "Collect" ],
       [ handler |-> "RequestPrepare", rm |-> 0 ],
       [ handler |-> "RequestPrepare", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Prepare", rm |-> 1 ],
         response |-> [ kind |-> "Unavailable" ] ],
       [ handler |-> "Timeout" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "WriteDecision", decision |-> "Aborted" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "Aborted" ] ] ],
       [ handler |-> "Learn", decision |-> "Aborted" ],
       [ handler |-> "Broadcast", rm |-> 0 ],
       [ handler |-> "Broadcast", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Abort", rm |-> 1 ],
         response |-> [ kind |-> "Unavailable" ] ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Abort", rm |-> 0 ],
         response |-> [ kind |-> "Acknowledged" ] ] >>

\* A read that runs before a commit lands misses it, so its handler finds the
\* commit through its own write
MissedCommit ==
    << [ handler |-> "Start" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "ReadDecision" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "None" ] ] ],
       [ handler |-> "Collect" ],
       [ handler |-> "RequestPrepare", rm |-> 0 ],
       [ handler |-> "RequestPrepare", rm |-> 1 ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "Prepare", rm |-> 0 ],
         response |-> [ kind |-> "Unavailable" ] ],
       [ handler |-> "Timeout" ],
       [ observed |-> "Respond",
         request |-> [ kind |-> "WriteDecision", decision |-> "Aborted" ],
         response |-> [ kind |-> "Received",
                        message |-> [ kind |-> "Reply", decision |-> "Committed" ] ] ],
       [ handler |-> "Learn", decision |-> "Committed" ] >>

Examples ==
    << LoggedBy(0, CommitThroughItsOwnWrite) \o LoggedBy(1, CommitReadBack),
       LoggedBy(0, AbortOnARefusal),
       LoggedBy(0, AbortWhenUnavailable),
       \* The second handler sends its read before the first hears its commit,
       \* so the read can have run before the commit, though it's answered after
       LoggedBy(0, SubSeq(CommitThroughItsOwnWrite, 1, 10))
           \o LoggedBy(1, SubSeq(MissedCommit, 1, 1))
           \o LoggedBy(0, SubSeq(CommitThroughItsOwnWrite, 11, Len(CommitThroughItsOwnWrite)))
           \o LoggedBy(1, SubSeq(MissedCommit, 2, Len(MissedCommit))) >>

====
