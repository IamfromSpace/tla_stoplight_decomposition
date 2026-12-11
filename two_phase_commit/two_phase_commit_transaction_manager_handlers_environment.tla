---- MODULE two_phase_commit_transaction_manager_handlers_environment ----

(* The environment of a group of handlers, one or many, all of the transaction
   manager's or only some, such as a replica's: the database, any other
   handlers, and the transaction manager's environment.  inbox[handler] and
   outbox[handler] are each handler's, whether it reads inbox directly or
   through an adapter, and all this depends on: the database's decision only
   shows in its replies, since every request reads it back, and the other
   handlers only show through it. *)

CONSTANTS
    Handlers,
    ResourceManagers,

    \* Decisions
    Undecided,
    Committed,
    Aborted,

    \* Parties
    Database,

    \* The transaction's id
    Txn,

    \* Resource manager messages
    PreparedMsg,
    RefusedMsg

VARIABLES
    inbox,
    outbox

LOCAL vars == <<inbox>>

Init ==
    inbox = [ handler \in Handlers |-> {} ]

LOCAL Shown == UNION { inbox[handler] : handler \in Handlers }

LOCAL ShownDecisions ==
    UNION { { row.decision : row \in reply.rows } : reply \in { m \in Shown : m.sender = Database } }

\* Each resource manager votes at most once, yes or no, at any time, since
\* another handler can always have asked it to prepare, and every handler sees
\* it.  But a commit means every vote was yes.
Vote(rm) ==
    /\ \A vote \in { PreparedMsg, RefusedMsg } : [ sender |-> rm, message |-> vote ] \notin Shown
    /\ \E vote \in IF Committed \in ShownDecisions
                   THEN { PreparedMsg }
                   ELSE { PreparedMsg, RefusedMsg } :
        inbox' = [ handler \in Handlers |->
                    inbox[handler] \cup { [ sender |-> rm, message |-> vote ] } ]

\* Once a reply shows a decision, every reply does.  Until then, some handler's
\* write can land at any time: an abort, or a commit unless a resource manager
\* refused, since another handler can have heard every vote yes.
LOCAL PossibleDecisions ==
    IF ShownDecisions # {}
    THEN ShownDecisions
    ELSE { Undecided, Aborted } \cup
        IF \E rm \in ResourceManagers : [ sender |-> rm, message |-> RefusedMsg ] \in Shown
        THEN {}
        ELSE { Committed }

\* The database answers one of a handler's requests with the decision's row, if
\* there is one.
Reply(handler, decision) ==
    /\ \E m \in outbox[handler] : m.recipient = Database
    /\ decision \in PossibleDecisions
    /\ inbox' = [ inbox EXCEPT ![handler] =
            @ \cup { [ sender |-> Database,
                       rows |-> IF decision = Undecided
                                THEN {}
                                ELSE { [ txn_id |-> Txn, decision |-> decision ] } ] } ]

Next ==
    \/ \E rm \in ResourceManagers : Vote(rm)
    \/ \E handler \in Handlers :
        \E decision \in { Undecided, Committed, Aborted } : Reply(handler, decision)

Spec == Init /\ [][Next]_vars

====
