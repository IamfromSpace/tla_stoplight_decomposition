---- MODULE two_phase_commit_transaction_manager_handlers_sync_trace ----

(* Checks that traces of a group of handlers, such as a replica's, one
   transaction each, are behaviors of the handlers in their sync environment.
   Each trace starts with every handler idle, having sent and heard nothing,
   takes its logged steps one at a time, in the order the group logged them, and
   stutters once it's done.  Where a fuzzer's step lists the steps it
   considered, ConsideredEveryStep and ConsideredOnlyPossibleSteps check they're
   exactly the ones the environment could take for its handler. *)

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
    /\ reads_waiting_since_decision_heard = [ handler \in Handlers |-> {} ]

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

ConsideredEveryStep ==
    LET currentTrace == CachedTraces[trace]
        handler == currentTrace[index][1]
        step == currentTrace[index][2]
        \* Steps the environment could take for the handler that the fuzzer didn't consider
        StepsNotConsidered ==
            /\ Environment!Next
            /\ UNCHANGED HandlerVars
            /\ \A other \in Handlers \ { handler } : responses'[other] = responses[other]
            /\ \A i \in DOMAIN step.considered : ~EvalStep(<< handler, step.considered[i] >>)
    IN  index \in DOMAIN currentTrace /\ "considered" \in DOMAIN step =>
            ~ENABLED StepsNotConsidered

\* Not strictly needed, as enough traces would take and so check each step considered, but this
\* gets more out of each trace
ConsideredOnlyPossibleSteps ==
    LET currentTrace == CachedTraces[trace]
        handler == currentTrace[index][1]
        step == currentTrace[index][2]
    IN  index \in DOMAIN currentTrace /\ "considered" \in DOMAIN step =>
            \A i \in DOMAIN step.considered :
                ENABLED (EvalStep(<< handler, step.considered[i] >>) /\ Environment!Next)

====
