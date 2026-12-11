---- MODULE two_phase_commit_transaction_manager_handlers_sync_trace ----

(* Checks that traces of a group of handlers, such as a replica's, one
   transaction each, are behaviors of the handlers in their sync environment.
   Each trace starts with every handler idle, having sent and heard nothing,
   takes its logged steps one at a time, in the order the group logged them, and
   stutters once it's done. *)

EXTENDS Naturals, Sequences, two_phase_commit_transaction_manager_handlers_sync_trace_steps

CONSTANTS
    \* A sequence of traces, each a sequence of handlers' steps
    Traces

VARIABLES
    trace,
    index

\* TLC rebuilds a substituted constant each time it's used, but evaluates this once
LOCAL CachedTraces == Traces

LOCAL traceVars == <<trace, index, HandlerVars, EnvironmentVars>>

TraceInit ==
    /\ trace \in DOMAIN CachedTraces
    /\ index = 1
    /\ handler_state = [ handler \in Handlers |-> Idle ]
    /\ handler_prepared = [ handler \in Handlers |-> {} ]
    /\ handler_outbox = [ handler \in Handlers |-> {} ]
    /\ responses = [ handler \in Handlers |-> << >> ]

TraceNext ==
    LET currentTrace == CachedTraces[trace]
    IN  \/ /\ index \in DOMAIN currentTrace
           /\ EvalStep(currentTrace[index])
           /\ index' = index + 1
           /\ UNCHANGED trace
        \/ /\ index = Len(currentTrace) + 1
           /\ UNCHANGED traceVars

TraceSpec == TraceInit /\ [][TraceNext]_traceVars

ImplementsHandlersInSyncEnvironment == Spec

====
