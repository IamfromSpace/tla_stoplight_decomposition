---- MODULE two_phase_commit_resource_manager_handler_environment ----

(* The environment of a single handler: the database, the other handlers, and
   the resource manager's environment.  inbox and outbox are the handler's, and
   all this depends on: the database's state only shows in its replies, since
   every request reads it back, and the other handlers only show through it. *)

CONSTANTS
    \* Parties
    Database,
    TransactionManager,

    \* Database requests
    PrepareReq,
    RefuseReq,
    CommitReq,
    AbortReq,

    \* Transaction states
    None,
    InProgress,
    Success,
    Fail,
    Refused,

    \* Resource states
    Compatible,
    Conflicting,
    Locked,

    \* Transaction manager messages
    PrepareMsg,
    CommitMsg,
    AbortMsg

VARIABLES
    inbox,
    outbox

LOCAL vars == <<inbox>>

Init ==
    inbox = {}

Received(message) == [ sender |-> TransactionManager, message |-> message ] \in inbox

LOCAL PossibleStates ==
    { state \in [ transaction : { None, InProgress, Success, Fail, Refused },
                  resource : { Compatible, Conflicting, Locked } ] :
        /\ (state.transaction = InProgress) = (state.resource = Locked)
        /\ state.transaction \in { InProgress, Refused } => Received(PrepareMsg)
        /\ state.transaction = Success => Received(CommitMsg)
        /\ state.transaction = Fail => Received(AbortMsg)
        /\ Received(CommitMsg) => state.transaction \in { InProgress, Success }
        /\ \A reply \in { m \in inbox : m.sender = Database } :
            \/ reply.transaction = state.transaction
            \/ reply.transaction = None
            \/ reply.transaction = InProgress /\ state.transaction \in { Success, Fail } }

LOCAL WouldUpdateState(request, state) ==
    CASE request = PrepareReq -> state.transaction = None /\ state.resource = Compatible
      [] request = RefuseReq -> state.transaction = None
      [] request = CommitReq -> state.transaction = InProgress
      [] request = AbortReq -> state.transaction \in { None, InProgress }

\* The database processes one of this handler's requests, and replies with its
\* state, where the request has nothing left to write.
Reply ==
    \E m \in outbox, state \in PossibleStates :
        /\ m.recipient = Database
        /\ ~WouldUpdateState(m.request, state)
        /\ inbox' = inbox \cup
            { [ sender |-> Database,
                transaction |-> state.transaction,
                resource |-> state.resource ] }

\* The transaction manager may ask to prepare at any time.
RequestPrepare ==
    inbox' = inbox \cup { [ sender |-> TransactionManager, message |-> PrepareMsg ] }

\* The decision is one message.  A commit needs a vote, and another handler can
\* always vote once the prepare is recorded, but none can before.
Commit ==
    /\ ~Received(CommitMsg)
    /\ ~Received(AbortMsg)
    /\ \E state \in PossibleStates : state.transaction = InProgress
    /\ inbox' = inbox \cup { [ sender |-> TransactionManager, message |-> CommitMsg ] }

Abort ==
    /\ ~Received(CommitMsg)
    /\ ~Received(AbortMsg)
    /\ inbox' = inbox \cup { [ sender |-> TransactionManager, message |-> AbortMsg ] }

Next ==
    \/ RequestPrepare
    \/ Commit
    \/ Abort
    \/ Reply

Spec == Init /\ [][Next]_vars

====
