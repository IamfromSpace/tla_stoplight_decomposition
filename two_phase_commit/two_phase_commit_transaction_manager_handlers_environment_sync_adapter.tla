---- MODULE two_phase_commit_transaction_manager_handlers_environment_sync_adapter ----

(* Makes a group of handlers, one or many, synchronous: each takes what its
   environment sends only as the responses to its own requests, at most one
   each.  Any request can fail instead.  A request to the database ends with
   one of its replies, and a write only with one showing a decision, since it
   reads back after inserting.  A request to prepare ends with the resource
   manager's vote, and a commit or an abort with an acknowledgment.  Failures
   and acknowledgments aren't messages, so a handler never receives them.  The
   environment is unaware of the pairing: inbox[handler] is everything it has
   sent the handler, and outbox[handler] everything the handler has sent. *)

EXTENDS TLC

CONSTANTS
    Handlers,

    \* Parties
    Database,

    \* SQL keywords
    Insert,

    \* Resource manager messages
    PrepareMsg,

    \* Responses that aren't messages
    Unavailable,
    Acknowledged

VARIABLES inbox, outbox, responses

LOCAL Range(map) == { map[key] : key \in DOMAIN map }

LOCAL Writes(request) == \E statement \in Range(request.sql) : statement.statement = Insert

PossibleResponses(handler, request) ==
    { Unavailable } \cup
        IF request.recipient = Database
        THEN { reply \in inbox[handler] :
                    reply.sender = Database /\ (Writes(request) => reply.rows # {}) }
        ELSE IF request.message = PrepareMsg
        THEN { vote \in inbox[handler] : vote.sender = request.recipient }
        ELSE { Acknowledged }

TypeOK ==
    \A handler \in Handlers :
        \A request \in DOMAIN responses[handler] :
            /\ request \in outbox[handler]
            /\ responses[handler][request] \in PossibleResponses(handler, request)

Received(handler) == Range(responses[handler]) \ { Unavailable, Acknowledged }

Init == responses = [ handler \in Handlers |-> << >> ]

Pair(handler, request, response) ==
    /\ request \in outbox[handler]
    /\ request \notin DOMAIN responses[handler]
    /\ response \in PossibleResponses(handler, request)
    /\ responses' = [ responses EXCEPT ![handler] = (request :> response) @@ @ ]

Next ==
    \E handler \in Handlers :
        \E request \in outbox[handler] :
            \E response \in PossibleResponses(handler, request) : Pair(handler, request, response)

Spec == Init /\ [][Next]_responses

====
