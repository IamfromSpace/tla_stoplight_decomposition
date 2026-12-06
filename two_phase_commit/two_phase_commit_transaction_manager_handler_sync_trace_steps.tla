---- MODULE two_phase_commit_transaction_manager_handler_sync_trace_steps ----

(* The steps a handler under test logs, along with its fuzzer if it has one, as
   records named as in the Rust trace, which numbers resource managers from
   zero.  EvalStep is the composite's step for one, with the other component
   unchanged, so it can rule a step out as well as replay one.  What the handler
   observes is the response to one of its requests: one the fuzzer already took,
   which it must agree with, or, without a fuzzer, the response itself. *)

EXTENDS FiniteSets, Naturals, two_phase_commit_transaction_manager_handler_in_sync_environment

\* The resource managers in some order, so the traces' numbers can name them
LOCAL Numbered ==
    CHOOSE numbered \in [ 0..(Cardinality(ResourceManagers) - 1) -> ResourceManagers ] :
        \A rm \in ResourceManagers : \E number \in DOMAIN numbered : numbered[number] = rm

LOCAL ParseResourceManager(number) == Numbered[number]

LOCAL ParseDecision(name) ==
    CASE name = "Committed" -> Committed
      [] name = "Aborted" -> Aborted

LOCAL ParseVote(name) ==
    CASE name = "Prepared" -> PreparedMsg
      [] name = "Refused" -> RefusedMsg

LOCAL ParseRequest(request) ==
    CASE request.kind = "ReadDecision" ->
            [ recipient |-> Database, sql |-> HandlerGroup!ReadDecision ]
      [] request.kind = "WriteDecision" ->
            [ recipient |-> Database,
              sql |-> HandlerGroup!WriteDecision(ParseDecision(request.decision)) ]
      [] request.kind = "Prepare" ->
            [ recipient |-> ParseResourceManager(request.rm), message |-> PrepareMsg ]
      [] request.kind = "Commit" ->
            [ recipient |-> ParseResourceManager(request.rm), message |-> CommitMsg ]
      [] request.kind = "Abort" ->
            [ recipient |-> ParseResourceManager(request.rm), message |-> AbortMsg ]

LOCAL ParseMessage(message) ==
    CASE message.kind = "Vote" ->
            [ sender |-> ParseResourceManager(message.rm), message |-> ParseVote(message.vote) ]
      [] message.kind = "Reply" ->
            [ sender |-> Database,
              rows |-> IF message.decision = "None"
                       THEN {}
                       ELSE { [ txn_id |-> Txn, decision |-> ParseDecision(message.decision) ] } ]

LOCAL ParseResponse(response) ==
    CASE response.kind = "Received" -> ParseMessage(response.message)
      [] response.kind = "Unavailable" -> Unavailable
      [] response.kind = "Acknowledged" -> Acknowledged

LOCAL EvalHandlerStep(step) ==
    /\ "handler" \in DOMAIN step
    /\ CASE step.handler = "Start" -> HandlerGroup!Start(Handler)
         [] step.handler = "Collect" -> HandlerGroup!Collect(Handler)
         [] step.handler = "Learn" ->
                /\ HandlerGroup!Learn(Handler)
                /\ handler_state'[Handler] = ParseDecision(step.decision)
         [] step.handler = "RequestPrepare" ->
                HandlerGroup!RequestPrepare(Handler, ParseResourceManager(step.rm))
         [] step.handler = "ReceivePrepared" ->
                HandlerGroup!ReceivePrepared(Handler, ParseResourceManager(step.rm))
         [] step.handler = "Commit" -> HandlerGroup!Commit(Handler)
         [] step.handler = "Abort" -> HandlerGroup!Abort(Handler)
         [] step.handler = "Timeout" -> HandlerGroup!Timeout(Handler)
         [] step.handler = "Broadcast" ->
                HandlerGroup!Broadcast(Handler, ParseResourceManager(step.rm))

LOCAL EvalEnvironmentStep(step) ==
    /\ "environment" \in DOMAIN step
    /\ step.environment = "Respond"
    /\ Environment!Respond(ParseRequest(step.request), ParseResponse(step.response))

LOCAL EvalObservation(step) ==
    /\ "observed" \in DOMAIN step
    /\ step.observed = "Respond"
    /\ LET request == ParseRequest(step.request)
           response == ParseResponse(step.response)
       IN  IF request \in DOMAIN responses
           THEN responses[request] = response /\ UNCHANGED EnvironmentVars
           ELSE Environment!Respond(request, response)

EvalStep(step) ==
    \/ EvalHandlerStep(step) /\ UNCHANGED EnvironmentVars
    \/ EvalEnvironmentStep(step) /\ UNCHANGED HandlerVars
    \/ EvalObservation(step) /\ UNCHANGED HandlerVars

====
