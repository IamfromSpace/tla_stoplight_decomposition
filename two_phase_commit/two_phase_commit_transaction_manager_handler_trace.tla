---- MODULE two_phase_commit_transaction_manager_handler_trace ----

(* Replays traces of a handler under test and its fuzzer through the handler in
   its environment, one logged step at a time.  Each trace starts from Init, and
   stutters once it's done.  A step the composite doesn't allow leaves its replay
   stuck, which TLC reports as a deadlock, so if there's none, every trace is a
   behavior of the composite.  An environment step can also list the steps its
   fuzzer considered, which ConsideredEveryStep and ConsideredOnlyPossibleSteps
   check are exactly the steps it could take.  What the handler observes only
   repeats pairs the fuzzer took, so it replays as a stutter that must agree. *)

EXTENDS Naturals, Sequences, two_phase_commit_transaction_manager_handler_trace_steps

CONSTANTS
    \* A sequence of traces, each a sequence of steps
    Traces

VARIABLES
    trace,
    index

\* TLC rebuilds a substituted constant each time it's used, but evaluates this once
LOCAL CachedTraces == Traces

LOCAL traceVars == <<trace, index, HandlerVars, AdapterVars, EnvironmentVars>>

TraceInit ==
    /\ trace \in DOMAIN CachedTraces
    /\ index = 1
    /\ Init

TraceNext ==
    LET currentTrace == CachedTraces[trace]
    IN  \/ /\ index \in DOMAIN currentTrace
           /\ EvalStep(currentTrace[index])
           /\ index' = index + 1
           /\ UNCHANGED trace
        \/ /\ index = Len(currentTrace) + 1
           /\ UNCHANGED traceVars

TraceSpec == TraceInit /\ [][TraceNext]_traceVars

ConsideredEveryStep ==
    LET currentTrace == CachedTraces[trace]
        currentEntry == currentTrace[index]
        \* Steps the composite could take without the handler that the fuzzer didn't consider
        StepsNotConsidered ==
            /\ Next
            /\ UNCHANGED HandlerVars
            /\ \A i \in DOMAIN currentEntry.considered : ~EvalStep(currentEntry.considered[i])
    IN  index \in DOMAIN currentTrace /\ "considered" \in DOMAIN currentEntry =>
            ~ENABLED <<StepsNotConsidered>>_<<HandlerVars, AdapterVars, EnvironmentVars>>

\* Not strictly needed, as enough traces would take and so replay each step considered, but this
\* gets more out of each trace
ConsideredOnlyPossibleSteps ==
    LET currentTrace == CachedTraces[trace]
        currentEntry == currentTrace[index]
    IN  index \in DOMAIN currentTrace /\ "considered" \in DOMAIN currentEntry =>
            \A i \in DOMAIN currentEntry.considered : ENABLED EvalStep(currentEntry.considered[i])

====
