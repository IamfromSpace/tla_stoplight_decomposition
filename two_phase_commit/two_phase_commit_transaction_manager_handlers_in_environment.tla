---- MODULE two_phase_commit_transaction_manager_handlers_in_environment ----

(* A group of handlers, one or many, in their environment, each seeing messages
   only as the responses to its own requests, through its adapter. *)

CONSTANTS
    Handlers,
    ResourceManagers,

    \* Handler states
    Idle,
    Reading,
    Collecting,
    Committed,
    Aborted,

    \* Decisions
    Undecided,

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

    \* Adapter vars
    adapter_responses,

    \* Environment vars
    inbox

Adapter == INSTANCE two_phase_commit_transaction_manager_handlers_environment_sync_adapter WITH
    outbox <- handler_outbox,
    responses <- adapter_responses

HandlerGroup == INSTANCE two_phase_commit_transaction_manager_handlers WITH
    state <- handler_state,
    prepared <- handler_prepared,
    inbox <- [ handler \in Handlers |-> Adapter!Received(handler) ],
    outbox <- handler_outbox

Environment == INSTANCE two_phase_commit_transaction_manager_handlers_environment WITH
    outbox <- handler_outbox

HandlerVars == <<handler_state, handler_prepared, handler_outbox>>
AdapterVars == <<adapter_responses>>
EnvironmentVars == <<inbox>>

LOCAL vars == <<HandlerVars, AdapterVars, EnvironmentVars>>

TypeOK ==
    /\ HandlerGroup!TypeOK
    /\ Adapter!TypeOK

Init ==
    /\ HandlerGroup!Init
    /\ Adapter!Init
    /\ Environment!Init

Next ==
    \/ HandlerGroup!Next /\ UNCHANGED <<AdapterVars, EnvironmentVars>>
    \/ Adapter!Next /\ UNCHANGED <<HandlerVars, EnvironmentVars>>
    \/ Environment!Next /\ UNCHANGED <<HandlerVars, AdapterVars>>

Spec == Init /\ [][Next]_vars

AsynchronousHandlerGroup == INSTANCE two_phase_commit_transaction_manager_handlers WITH
    state <- handler_state,
    prepared <- handler_prepared,
    outbox <- handler_outbox

ImplementsAsynchronousHandlers == AsynchronousHandlerGroup!Spec

\* To the handlers alone, their adapters and environment are their sync
\* environment.
SyncEnvironment == INSTANCE two_phase_commit_transaction_manager_handlers_sync_environment WITH
    outbox <- handler_outbox,
    responses <- adapter_responses

ImplementsSyncEnvironment == SyncEnvironment!Spec

====
