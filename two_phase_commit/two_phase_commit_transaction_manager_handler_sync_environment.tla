---- MODULE two_phase_commit_transaction_manager_handler_sync_environment ----

(* The environment of a single synchronous handler: its adapter and its handler
   environment, which it only hears through the responses to its requests.  Each
   request gets at most one, and any can fail instead.  The database responds
   with the decision's row, if there is one, which a read can miss by running
   before it, but a write always finds, since it reads back after inserting.
   Once the handler hears a decision, every decision it hears is the same.  A
   resource manager responds to a request to prepare with its vote, and to a
   commit or an abort with an acknowledgment. *)

EXTENDS TLC

CONSTANTS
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

Received == Range(responses) \ { Unavailable, Acknowledged }

LOCAL HeardDecisions ==
    UNION { { row.decision : row \in reply.rows } : reply \in { m \in Received : m.sender = Database } }

\* Until the handler hears a decision, some handler's write can land at any time:
\* an abort, or a commit unless this handler heard a refusal, since another can
\* have heard every vote.
LOCAL PossibleDecisions ==
    IF HeardDecisions # {}
    THEN HeardDecisions
    ELSE { Aborted } \cup
        IF \E rm \in ResourceManagers : [ sender |-> rm, message |-> RefusedMsg ] \in Received
        THEN {}
        ELSE { Committed }

\* After a commit, every resource manager voted yes, heard or not.
PossibleResponses(request) ==
    { Unavailable } \cup
        IF request.recipient = Database
        THEN { [ sender |-> Database, rows |-> { [ txn_id |-> Txn, decision |-> decision ] } ] :
                    decision \in PossibleDecisions }
                \cup IF Writes(request) THEN {} ELSE { [ sender |-> Database, rows |-> {} ] }
        ELSE IF request.message = PrepareMsg
        THEN { [ sender |-> request.recipient, message |-> vote ] :
                    vote \in IF Committed \in HeardDecisions
                             THEN { PreparedMsg }
                             ELSE { PreparedMsg, RefusedMsg } }
        ELSE { Acknowledged }

TypeOK == DOMAIN responses \subseteq outbox

Init == responses = << >>

Respond(request, response) ==
    /\ request \in outbox
    /\ request \notin DOMAIN responses
    /\ response \in PossibleResponses(request)
    /\ responses' = (request :> response) @@ responses

Next == \E request \in outbox : \E response \in PossibleResponses(request) : Respond(request, response)

Spec == Init /\ [][Next]_responses

====
