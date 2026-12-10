---- MODULE two_phase_commit_transaction_manager_handlers ----

(* The handlers behind the transaction manager, as a group of one or many, all
   of them or only some.  Each has one inbox and one outbox, and every message
   names the Database or resource manager it comes from or goes to; the
   composite routes them, and can make a handler synchronous by only giving it
   the responses to its own requests.  A reminder wakes an idle handler, which
   reads the decision.  If there is one, the handler broadcasts it forever,
   since nothing acknowledges it.  If not, it asks each resource manager to
   prepare, in any order, and collects their votes in memory.  It writes a
   commit once it has every vote, or an abort on a refusal or a timeout, and
   reads the decision back.  A handler can crash at any time, forgetting its
   votes.

   Requests to the Database are SQL, against:
     CREATE TABLE decisions (txn_id TEXT PRIMARY KEY, decision TEXT NOT NULL) STRICT;
   Each is one transaction (BEGIN IMMEDIATE ... COMMIT), and its reply holds the
   rows of its final SELECT. *)

CONSTANTS
    Handlers,
    ResourceManagers,

    \* Handler states
    Idle,
    Reading,
    Collecting,
    Committed,
    Aborted,

    \* Parties
    Database,

    \* SQL keywords
    Insert,
    Select,
    DoNothing,

    \* The transaction's id
    Txn,

    \* Resource manager messages
    PrepareMsg,
    PreparedMsg,
    RefusedMsg,
    CommitMsg,
    AbortMsg

\* Keywords are model values, but names and ids are strings, as in SQL.
ASSUME Txn \in STRING

VARIABLES
    state,
    prepared,
    inbox,
    outbox

LOCAL vars == <<state, prepared, outbox>>

\* SELECT * FROM decisions WHERE txn_id = :txn;
SelectDecision ==
    [ statement |-> Select, from |-> "decisions", where |-> [ txn_id |-> Txn ] ]

\* INSERT INTO decisions (txn_id, decision) VALUES (:txn, :decision)
\*   ON CONFLICT DO NOTHING;
InsertDecision(decision) ==
    [ statement |-> Insert,
      into |-> "decisions",
      values |-> [ txn_id |-> Txn, decision |-> decision ],
      on_conflict |-> DoNothing ]

\* Every request reads the decision back, so every reply means the same thing.
ReadDecision == << SelectDecision >>
WriteDecision(decision) == << InsertDecision(decision), SelectDecision >>

TypeOK ==
    /\ state \in [ Handlers -> { Idle, Reading, Collecting, Committed, Aborted } ]
    /\ prepared \in [ Handlers -> SUBSET ResourceManagers ]
    /\ outbox \in [ Handlers -> SUBSET (
            [ recipient : { Database },
              sql : { ReadDecision, WriteDecision(Committed), WriteDecision(Aborted) } ]
                \cup [ recipient : ResourceManagers, message : { PrepareMsg, CommitMsg, AbortMsg } ]) ]

Init ==
    /\ state = [ handler \in Handlers |-> Idle ]
    /\ prepared = [ handler \in Handlers |-> {} ]
    /\ outbox = [ handler \in Handlers |-> {} ]

Start(handler) ==
    /\ state[handler] = Idle
    /\ state' = [ state EXCEPT ![handler] = Reading ]
    /\ outbox' = [ outbox EXCEPT ![handler] =
            @ \cup { [ recipient |-> Database, sql |-> ReadDecision ] } ]
    /\ UNCHANGED prepared

Collect(handler) ==
    /\ state[handler] = Reading
    /\ [ sender |-> Database, rows |-> {} ] \in inbox[handler]
    /\ state' = [ state EXCEPT ![handler] = Collecting ]
    /\ UNCHANGED <<prepared, outbox>>

Learn(handler) ==
    /\ state[handler] = Reading
    /\ \E reply \in inbox[handler] :
        /\ reply.sender = Database
        /\ \E row \in reply.rows : state' = [ state EXCEPT ![handler] = row.decision ]
    /\ UNCHANGED <<prepared, outbox>>

RequestPrepare(handler, rm) ==
    /\ state[handler] = Collecting
    /\ outbox' = [ outbox EXCEPT ![handler] =
            @ \cup { [ recipient |-> rm, message |-> PrepareMsg ] } ]
    /\ UNCHANGED <<state, prepared>>

ReceivePrepared(handler, rm) ==
    /\ state[handler] = Collecting
    /\ [ sender |-> rm, message |-> PreparedMsg ] \in inbox[handler]
    /\ prepared' = [ prepared EXCEPT ![handler] = @ \cup { rm } ]
    /\ UNCHANGED <<state, outbox>>

Commit(handler) ==
    /\ state[handler] = Collecting
    /\ prepared[handler] = ResourceManagers
    /\ state' = [ state EXCEPT ![handler] = Reading ]
    /\ outbox' = [ outbox EXCEPT ![handler] =
            @ \cup { [ recipient |-> Database, sql |-> WriteDecision(Committed) ] } ]
    /\ UNCHANGED prepared

Abort(handler) ==
    /\ state[handler] = Collecting
    /\ \E rm \in ResourceManagers : [ sender |-> rm, message |-> RefusedMsg ] \in inbox[handler]
    /\ state' = [ state EXCEPT ![handler] = Reading ]
    /\ outbox' = [ outbox EXCEPT ![handler] =
            @ \cup { [ recipient |-> Database, sql |-> WriteDecision(Aborted) ] } ]
    /\ UNCHANGED prepared

Timeout(handler) ==
    /\ state[handler] = Collecting
    /\ state' = [ state EXCEPT ![handler] = Reading ]
    /\ outbox' = [ outbox EXCEPT ![handler] =
            @ \cup { [ recipient |-> Database, sql |-> WriteDecision(Aborted) ] } ]
    /\ UNCHANGED prepared

Broadcast(handler, rm) ==
    /\ state[handler] \in { Committed, Aborted }
    /\ outbox' = [ outbox EXCEPT ![handler] =
            @ \cup { [ recipient |-> rm,
                       message |-> IF state[handler] = Committed THEN CommitMsg ELSE AbortMsg ] } ]
    /\ UNCHANGED <<state, prepared>>

Crash(handler) ==
    /\ state[handler] # Idle
    /\ state' = [ state EXCEPT ![handler] = Idle ]
    /\ prepared' = [ prepared EXCEPT ![handler] = {} ]
    /\ UNCHANGED outbox

Next ==
    \E handler \in Handlers :
        \/ Start(handler)
        \/ Collect(handler)
        \/ Learn(handler)
        \/ \E rm \in ResourceManagers :
            \/ RequestPrepare(handler, rm)
            \/ ReceivePrepared(handler, rm)
        \/ Commit(handler)
        \/ Abort(handler)
        \/ Timeout(handler)
        \/ \E rm \in ResourceManagers : Broadcast(handler, rm)
        \/ Crash(handler)

Spec == Init /\ [][Next]_vars

====
