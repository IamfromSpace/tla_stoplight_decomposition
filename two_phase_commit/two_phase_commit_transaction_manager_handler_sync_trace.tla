---- MODULE two_phase_commit_transaction_manager_handler_sync_trace ----

(* Checks traces of a handler under test, whether with its fuzzer's steps or
   from a real run, as those of a group of one, so their steps needn't name the
   handler. *)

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
    Acknowledged,

    \* A sequence of traces, each a sequence of the handler's steps
    Traces

\* TLC only checks assumptions in the module it runs, so this repeats the
\* handlers'.
ASSUME Txn \in STRING

VARIABLES
    \* Trace vars
    trace,
    index,

    \* Handler vars
    handler_state,
    handler_prepared,
    handler_outbox,

    \* Environment vars
    responses,
    reads_waiting_since_decision_heard

\* TLC rebuilds a substituted constant each time it's used, but evaluates this once
LOCAL CachedTraces == Traces

INSTANCE two_phase_commit_transaction_manager_handlers_sync_trace WITH
    Handlers <- { Handler },
    Traces <- [ t \in DOMAIN CachedTraces |->
                    [ i \in DOMAIN CachedTraces[t] |-> << Handler, CachedTraces[t][i] >> ] ]

ImplementsHandlerInSyncEnvironment == ImplementsHandlersInSyncEnvironment

====
