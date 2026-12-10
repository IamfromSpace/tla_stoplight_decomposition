---- MODULE two_phase_commit_transaction_manager_handler_sync_trace_steps ----

(* The steps a handler under test logs, along with its fuzzer if it has one, as
   records named as in the Rust trace, which numbers resource managers from
   zero.  EvalStep is what a step does to the composite's variables, without
   asking whether the composite could take it, which is for its Spec to judge.
   An observation says what the response to one of the handler's requests is,
   just as the fuzzer's response does, so one that agrees with the fuzzer changes
   nothing, and one that disagrees changes a response, which the composite never
   does.  Without a fuzzer, the observation is the response itself. *)

EXTENDS FiniteSets, Naturals, TLC, two_phase_commit_transaction_manager_handler_in_sync_environment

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
    LET Become(state) == handler_state' = [ handler_state EXCEPT ![Handler] = state ]
        Send(request) == handler_outbox' = [ handler_outbox EXCEPT ![Handler] = @ \cup { request } ]
    IN  CASE step.handler = "Start" ->
                /\ Become(Reading)
                /\ Send([ recipient |-> Database, sql |-> HandlerGroup!ReadDecision ])
                /\ UNCHANGED handler_prepared
          [] step.handler = "Collect" ->
                /\ Become(Collecting)
                /\ UNCHANGED <<handler_prepared, handler_outbox>>
          [] step.handler = "Learn" ->
                /\ Become(ParseDecision(step.decision))
                /\ UNCHANGED <<handler_prepared, handler_outbox>>
          [] step.handler = "RequestPrepare" ->
                /\ Send([ recipient |-> ParseResourceManager(step.rm), message |-> PrepareMsg ])
                /\ UNCHANGED <<handler_state, handler_prepared>>
          [] step.handler = "ReceivePrepared" ->
                /\ handler_prepared' = [ handler_prepared EXCEPT ![Handler] =
                        @ \cup { ParseResourceManager(step.rm) } ]
                /\ UNCHANGED <<handler_state, handler_outbox>>
          [] step.handler = "Commit" ->
                /\ Become(Reading)
                /\ Send([ recipient |-> Database, sql |-> HandlerGroup!WriteDecision(Committed) ])
                /\ UNCHANGED handler_prepared
          [] step.handler \in { "Abort", "Timeout" } ->
                /\ Become(Reading)
                /\ Send([ recipient |-> Database, sql |-> HandlerGroup!WriteDecision(Aborted) ])
                /\ UNCHANGED handler_prepared
          [] step.handler = "Broadcast" ->
                /\ Send([ recipient |-> ParseResourceManager(step.rm),
                          message |-> IF handler_state[Handler] = Committed
                                      THEN CommitMsg
                                      ELSE AbortMsg ])
                /\ UNCHANGED <<handler_state, handler_prepared>>

LOCAL EvalResponse(step) ==
    responses' = [ responses EXCEPT ![Handler] =
                        (ParseRequest(step.request) :> ParseResponse(step.response)) @@ @ ]

EvalStep(step) ==
    CASE "handler" \in DOMAIN step ->
            EvalHandlerStep(step) /\ UNCHANGED EnvironmentVars
      [] "environment" \in DOMAIN step /\ step.environment = "Respond" ->
            EvalResponse(step) /\ UNCHANGED HandlerVars
      [] "observed" \in DOMAIN step /\ step.observed = "Respond" ->
            EvalResponse(step) /\ UNCHANGED HandlerVars

====
