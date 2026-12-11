---- MODULE two_phase_commit_transaction_manager_handler_in_sync_environment ----

(* One handler in its sync environment, so every step either is the handler's
   or responds to one of its requests.  This is what a handler under test and
   its fuzzer make up together. *)

CONSTANTS
    Handler,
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
    responses

Environment == INSTANCE two_phase_commit_transaction_manager_handlers_sync_environment WITH
    Handlers <- { Handler },
    outbox <- handler_outbox

HandlerGroup == INSTANCE two_phase_commit_transaction_manager_handlers WITH
    Handlers <- { Handler },
    state <- handler_state,
    prepared <- handler_prepared,
    inbox <- [ handler \in { Handler } |-> Environment!Received(handler) ],
    outbox <- handler_outbox

HandlerVars == <<handler_state, handler_prepared, handler_outbox>>
EnvironmentVars == <<responses>>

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
