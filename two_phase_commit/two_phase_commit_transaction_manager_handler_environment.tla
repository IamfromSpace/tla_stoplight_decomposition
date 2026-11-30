---- MODULE two_phase_commit_transaction_manager_handler_environment ----

(* The environment of a single handler: the database, the other handlers, and
   the transaction manager's environment.  inbox and outbox are the handler's,
   and all this depends on: the database's decision only shows in its replies,
   since every request reads it back, and the other handlers only show through
   it. *)

CONSTANTS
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
    inbox = {}

\* Each resource manager votes at most once, yes or no, at any time, since
\* another handler can always have asked it to prepare.
Vote(rm) ==
    /\ \A vote \in { PreparedMsg, RefusedMsg } : [ sender |-> rm, message |-> vote ] \notin inbox
    /\ \E vote \in { PreparedMsg, RefusedMsg } :
        inbox' = inbox \cup { [ sender |-> rm, message |-> vote ] }

LOCAL ShownDecisions ==
    UNION { { row.decision : row \in reply.rows } : reply \in { m \in inbox : m.sender = Database } }

\* Once a reply shows a decision, every reply does.  Until then, some handler's
\* write can land at any time: an abort, or a commit once every resource manager
\* has voted yes, since another handler can always hear them all.
LOCAL PossibleDecisions ==
    IF ShownDecisions # {}
    THEN ShownDecisions
    ELSE { Undecided, Aborted } \cup
        IF \A rm \in ResourceManagers : [ sender |-> rm, message |-> PreparedMsg ] \in inbox
        THEN { Committed }
        ELSE {}

\* The database answers one of this handler's requests with the decision's row,
\* if there is one.
Reply(decision) ==
    /\ \E m \in outbox : m.recipient = Database
    /\ decision \in PossibleDecisions
    /\ inbox' = inbox \cup
        { [ sender |-> Database,
            rows |-> IF decision = Undecided
                     THEN {}
                     ELSE { [ txn_id |-> Txn, decision |-> decision ] } ] }

Next ==
    \/ \E rm \in ResourceManagers : Vote(rm)
    \/ \E decision \in { Undecided, Committed, Aborted } : Reply(decision)

Spec == Init /\ [][Next]_vars

====
