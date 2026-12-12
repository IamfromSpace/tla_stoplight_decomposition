---- MODULE two_phase_commit_transaction_manager_handlers_sync_trace_steps ----

(* The steps a group of handlers log for a transaction, as records named as in
   the Rust trace, each paired with its handler.  The Rust trace numbers
   resource managers from zero, and so must the ResourceManagers it's checked
   with.  EvalStep is what a step does to the composite's variables, without
   asking whether the composite could take it, which is for its Spec to judge.
   An observation says what the response to one of a handler's requests is, just
   as a fuzzer's response does, so one that agrees with the fuzzer changes
   nothing, and one that disagrees changes a response, which the composite never
   does.  Without a fuzzer, the observation is the response itself. *)

EXTENDS TLC, two_phase_commit_transaction_manager_handlers_in_sync_environment

LOCAL ParseHandler(handler) == CASE handler \in Handlers -> handler

LOCAL ParseResourceManager(number) == CASE number \in ResourceManagers -> number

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

LOCAL EvalHandlerStep(handler, step) ==
    LET Become(state) == handler_state' = [ handler_state EXCEPT ![handler] = state ]
        Send(request) == handler_outbox' = [ handler_outbox EXCEPT ![handler] = @ \cup { request } ]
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
                /\ handler_prepared' = [ handler_prepared EXCEPT ![handler] =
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
                          message |-> IF handler_state[handler] = Committed
                                      THEN CommitMsg
                                      ELSE AbortMsg ])
                /\ UNCHANGED <<handler_state, handler_prepared>>

LOCAL IsRead(request) == request = [ recipient |-> Database, sql |-> HandlerGroup!ReadDecision ]

LOCAL IsDecision(response) ==
    /\ response \notin { Unavailable, Acknowledged }
    /\ response.sender = Database
    /\ response.rows # {}

\* The reads waiting since a decision was heard are what a replica-wide mutex
\* would track, inferred from the trace instead: the handler that hears the
\* first decision any of them hears notes the reads they're all still waiting
\* on, and a read stops waiting once it's answered.
LOCAL EvalResponse(handler, step) ==
    LET request == ParseRequest(step.request)
        response == ParseResponse(step.response)
        decisionHeard ==
            \E each \in Handlers :
                \E sent \in DOMAIN responses[each] : IsDecision(responses[each][sent])
    IN  /\ responses' = [ responses EXCEPT ![handler] = (request :> response) @@ @ ]
        /\ reads_waiting_since_decision_heard' =
            IF IsDecision(response) /\ ~decisionHeard
            THEN [ each \in Handlers |->
                    { sent \in handler_outbox[each] \ DOMAIN responses[each] : IsRead(sent) }
                        \ (IF each = handler THEN { request } ELSE {}) ]
            ELSE [ reads_waiting_since_decision_heard EXCEPT ![handler] = @ \ { request } ]

EvalStep(entry) ==
    LET handler == ParseHandler(entry[1])
        step == entry[2]
    IN  CASE "handler" \in DOMAIN step ->
                EvalHandlerStep(handler, step) /\ UNCHANGED EnvironmentVars
          [] "environment" \in DOMAIN step /\ step.environment = "Respond" ->
                EvalResponse(handler, step) /\ UNCHANGED HandlerVars
          [] "observed" \in DOMAIN step /\ step.observed = "Respond" ->
                EvalResponse(handler, step) /\ UNCHANGED HandlerVars

====
