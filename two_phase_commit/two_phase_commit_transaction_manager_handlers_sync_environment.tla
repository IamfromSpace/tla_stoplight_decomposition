---- MODULE two_phase_commit_transaction_manager_handlers_sync_environment ----

(* The environment of a group of synchronous handlers, one or many, all of the
   transaction manager's or only some, such as a replica's: their adapters and
   their handler environment, which each only hears through the responses to
   its own requests.  Each request gets at most one, and any can fail instead.
   The database responds with the decision's row, if there is one, which a
   read can miss by running before it, but a write always finds, since it reads
   back after inserting.  Once any of the handlers hears a decision, every
   decision any of them hears is the same.  A resource manager responds to a
   request to prepare with its vote, the same for every handler, and to a
   commit or an abort with an acknowledgment. *)

EXTENDS TLC

CONSTANTS
    Handlers,
    ResourceManagers,

    \* Decisions
    Committed,
    Aborted,

    \* Parties
    Database,

    \* SQL keywords
    Insert,

    \* The transaction's id
    Txn,

    \* Resource manager messages
    PrepareMsg,
    PreparedMsg,
    RefusedMsg,

    \* Responses that aren't messages
    Unavailable,
    Acknowledged

VARIABLES outbox, responses

LOCAL Range(map) == { map[key] : key \in DOMAIN map }

LOCAL Writes(request) == \E statement \in Range(request.sql) : statement.statement = Insert

Received(handler) == Range(responses[handler]) \ { Unavailable, Acknowledged }

LOCAL Heard == UNION { Received(handler) : handler \in Handlers }

LOCAL HeardDecisions ==
    UNION { { row.decision : row \in reply.rows } : reply \in { m \in Heard : m.sender = Database } }

LOCAL HeardVotes(rm) == { vote.message : vote \in { m \in Heard : m.sender = rm } }

\* Until the handlers hear a decision, some handler's write can land at any time:
\* an abort, or a commit unless one of them heard a refusal, since another can
\* have heard every vote.
LOCAL PossibleDecisions ==
    IF HeardDecisions # {}
    THEN HeardDecisions
    ELSE { Aborted } \cup
        IF \E rm \in ResourceManagers : RefusedMsg \in HeardVotes(rm)
        THEN {}
        ELSE { Committed }

\* After a commit, every resource manager voted yes, heard or not.
LOCAL PossibleVotes(rm) ==
    IF HeardVotes(rm) # {}
    THEN HeardVotes(rm)
    ELSE IF Committed \in HeardDecisions
    THEN { PreparedMsg }
    ELSE { PreparedMsg, RefusedMsg }

PossibleResponses(request) ==
    { Unavailable } \cup
        IF request.recipient = Database
        THEN { [ sender |-> Database, rows |-> { [ txn_id |-> Txn, decision |-> decision ] } ] :
                    decision \in PossibleDecisions }
                \cup IF Writes(request) THEN {} ELSE { [ sender |-> Database, rows |-> {} ] }
        ELSE IF request.message = PrepareMsg
        THEN { [ sender |-> request.recipient, message |-> vote ] :
                    vote \in PossibleVotes(request.recipient) }
        ELSE { Acknowledged }

TypeOK == \A handler \in Handlers : DOMAIN responses[handler] \subseteq outbox[handler]

Init == responses = [ handler \in Handlers |-> << >> ]

Respond(handler, request, response) ==
    /\ request \in outbox[handler]
    /\ request \notin DOMAIN responses[handler]
    /\ response \in PossibleResponses(request)
    /\ responses' = [ responses EXCEPT ![handler] = (request :> response) @@ @ ]

Next ==
    \E handler \in Handlers :
        \E request \in outbox[handler] :
            \E response \in PossibleResponses(request) : Respond(handler, request, response)

Spec == Init /\ [][Next]_responses

====
