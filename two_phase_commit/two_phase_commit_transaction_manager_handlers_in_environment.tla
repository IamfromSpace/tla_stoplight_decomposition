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
    inbox,

    \* History: the reads each handler has been waiting on since any of them
    \* first heard a decision, which their sync environment keeps
    reads_waiting_since_decision_heard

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
HistoryVars == <<reads_waiting_since_decision_heard>>

LOCAL vars == <<HandlerVars, AdapterVars, EnvironmentVars, HistoryVars>>

TypeOK ==
    /\ HandlerGroup!TypeOK
    /\ Adapter!TypeOK

Init ==
    /\ HandlerGroup!Init
    /\ Adapter!Init
    /\ Environment!Init
    /\ reads_waiting_since_decision_heard = [ handler \in Handlers |-> {} ]

LOCAL DecisionHeard(paired) ==
    \E handler \in Handlers :
        \E request \in DOMAIN paired[handler] :
            /\ paired[handler][request] \notin { Unavailable, Acknowledged }
            /\ paired[handler][request].sender = Database
            /\ paired[handler][request].rows # {}

\* The handlers hear only what their adapters pair with their requests, so only
\* an adapter's step updates the history: the reads still waiting when the first
\* decision is heard have been waiting since it, until each is answered.
LOCAL RecordReadsWaiting ==
    reads_waiting_since_decision_heard' =
        [ handler \in Handlers |->
            IF ~DecisionHeard(adapter_responses) /\ DecisionHeard(adapter_responses')
            THEN { request \in handler_outbox[handler] \ DOMAIN adapter_responses'[handler] :
                        request = [ recipient |-> Database, sql |-> HandlerGroup!ReadDecision ] }
            ELSE reads_waiting_since_decision_heard[handler] \ DOMAIN adapter_responses'[handler] ]

Next ==
    \/ HandlerGroup!Next /\ UNCHANGED <<AdapterVars, EnvironmentVars, HistoryVars>>
    \/ Adapter!Next /\ RecordReadsWaiting /\ UNCHANGED <<HandlerVars, EnvironmentVars>>
    \/ Environment!Next /\ UNCHANGED <<HandlerVars, AdapterVars, HistoryVars>>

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
