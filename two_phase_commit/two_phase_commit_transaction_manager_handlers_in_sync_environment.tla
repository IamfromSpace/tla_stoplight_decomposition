---- MODULE two_phase_commit_transaction_manager_handlers_in_sync_environment ----

(* A group of synchronous handlers, one or many, such as a replica's, in their
   sync environment, so every step either is one of the handlers' or responds to
   one of their requests. *)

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
    AbortMsg,

    \* Responses that aren't messages
    Unavailable,
    Acknowledged

\* TLC only checks assumptions in the module it runs, so this repeats the
\* handlers'.
ASSUME Txn \in STRING

VARIABLES
    \* Handler vars
    handler_state,
    handler_prepared,
    handler_outbox,

    \* Environment vars
    responses,
    reads_waiting_since_decision_heard

Environment == INSTANCE two_phase_commit_transaction_manager_handlers_sync_environment WITH
    outbox <- handler_outbox

HandlerGroup == INSTANCE two_phase_commit_transaction_manager_handlers WITH
    state <- handler_state,
    prepared <- handler_prepared,
    inbox <- [ handler \in Handlers |-> Environment!Received(handler) ],
    outbox <- handler_outbox

HandlerVars == <<handler_state, handler_prepared, handler_outbox>>
EnvironmentVars == <<responses, reads_waiting_since_decision_heard>>

LOCAL vars == <<HandlerVars, EnvironmentVars>>

TypeOK ==
    /\ HandlerGroup!TypeOK
    /\ Environment!TypeOK

Init ==
    /\ HandlerGroup!Init
    /\ Environment!Init

Next ==
    \/ HandlerGroup!Next /\ UNCHANGED EnvironmentVars
    \/ Environment!Next /\ UNCHANGED HandlerVars

Spec == Init /\ [][Next]_vars

====
