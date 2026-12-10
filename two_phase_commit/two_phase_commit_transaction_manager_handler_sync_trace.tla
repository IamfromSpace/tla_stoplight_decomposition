---- MODULE two_phase_commit_transaction_manager_handler_sync_trace ----

(* Checks that traces of a handler under test, whether with its fuzzer's steps
   or from a real run, are behaviors of the handler in its sync environment.
   Each trace starts with the handler idle, having sent and heard nothing, takes
   its logged steps one at a time, and stutters once it's done.  Where a
   fuzzer's step lists the steps it considered, ConsideredEveryStep and
   ConsideredOnlyPossibleSteps check they're exactly the ones its environment
   could take. *)

EXTENDS Naturals, Sequences, two_phase_commit_transaction_manager_handler_sync_trace_steps

CONSTANTS
    \* A sequence of traces, each a sequence of steps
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
    /\ handler_state = [ handler \in { Handler } |-> Idle ]
    /\ handler_prepared = [ handler \in { Handler } |-> {} ]
    /\ handler_outbox = [ handler \in { Handler } |-> {} ]
    /\ responses = [ handler \in { Handler } |-> << >> ]

TraceNext ==
    LET currentTrace == CachedTraces[trace]
    IN  \/ /\ index \in DOMAIN currentTrace
           /\ EvalStep(currentTrace[index])
           /\ index' = index + 1
           /\ UNCHANGED trace
        \/ /\ index = Len(currentTrace) + 1
           /\ UNCHANGED traceVars

TraceSpec == TraceInit /\ [][TraceNext]_traceVars

ImplementsHandlerInSyncEnvironment == Spec

ConsideredEveryStep ==
    LET currentTrace == CachedTraces[trace]
        currentEntry == currentTrace[index]
        \* Steps the environment could take that the fuzzer didn't consider
        StepsNotConsidered ==
            /\ Environment!Next
            /\ UNCHANGED HandlerVars
            /\ \A i \in DOMAIN currentEntry.considered : ~EvalStep(currentEntry.considered[i])
    IN  index \in DOMAIN currentTrace /\ "considered" \in DOMAIN currentEntry =>
            ~ENABLED StepsNotConsidered

\* Not strictly needed, as enough traces would take and so check each step considered, but this
\* gets more out of each trace
ConsideredOnlyPossibleSteps ==
    LET currentTrace == CachedTraces[trace]
        currentEntry == currentTrace[index]
    IN  index \in DOMAIN currentTrace /\ "considered" \in DOMAIN currentEntry =>
            \A i \in DOMAIN currentEntry.considered :
                ENABLED (EvalStep(currentEntry.considered[i]) /\ Environment!Next)

====
