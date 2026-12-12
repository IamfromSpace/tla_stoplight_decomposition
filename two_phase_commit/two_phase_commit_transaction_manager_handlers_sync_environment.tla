---- MODULE two_phase_commit_transaction_manager_handlers_sync_environment ----

(* The environment of a group of synchronous handlers, one or many, all of the
   transaction manager's or only some, such as a replica's: their adapters and
   their handler environment, which each only hears through the responses to
   its own requests.  Each request gets at most one, and any can fail instead.
   The database responds with the decision's row, if there is one, which a
   read can miss by running before it, but a write always finds, since it reads
   back after inserting.  The decision is recorded before any of the handlers
   hears it, so once one does, only a read already waiting can miss it.  Once
   any of the handlers hears a decision, every decision any of them hears is the
   same.  A resource manager responds to a request to prepare with its vote, the
   same for every handler, and to a commit or an abort with an acknowledgment.
   None of this is hidden: a trace of the handlers' steps fixes all of it. *)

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

VARIABLES
    outbox,
    responses,

    \* The reads each handler has been waiting on since any of them first heard
    \* a decision, so none until one has
    reads_waiting_since_decision_heard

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

\* A read can miss the decision until the handlers hear it, and after, only if
\* it was already waiting.
LOCAL CanMissDecision(handler, request) ==
    /\ ~Writes(request)
    /\ HeardDecisions = {} \/ request \in reads_waiting_since_decision_heard[handler]

PossibleResponses(handler, request) ==
    { Unavailable } \cup
        IF request.recipient = Database
        THEN { [ sender |-> Database, rows |-> { [ txn_id |-> Txn, decision |-> decision ] } ] :
                    decision \in PossibleDecisions }
                \cup IF CanMissDecision(handler, request)
                     THEN { [ sender |-> Database, rows |-> {} ] }
                     ELSE {}
        ELSE IF request.message = PrepareMsg
        THEN { [ sender |-> request.recipient, message |-> vote ] :
                    vote \in PossibleVotes(request.recipient) }
        ELSE { Acknowledged }

TypeOK ==
    \A handler \in Handlers :
        /\ DOMAIN responses[handler] \subseteq outbox[handler]
        /\ reads_waiting_since_decision_heard[handler] \subseteq outbox[handler]

Init ==
    /\ responses = [ handler \in Handlers |-> << >> ]
    /\ reads_waiting_since_decision_heard = [ handler \in Handlers |-> {} ]

Respond(handler, request, response) ==
    /\ request \in outbox[handler]
    /\ request \notin DOMAIN responses[handler]
    /\ response \in PossibleResponses(handler, request)
    /\ responses' = [ responses EXCEPT ![handler] = (request :> response) @@ @ ]
    \* The reads still waiting when the first decision is heard have been
    \* waiting since it, until each is answered.
    /\ reads_waiting_since_decision_heard' =
        [ each \in Handlers |->
            IF HeardDecisions = {} /\ HeardDecisions' # {}
            THEN { read \in outbox[each] \ DOMAIN responses'[each] :
                        read.recipient = Database /\ ~Writes(read) }
            ELSE reads_waiting_since_decision_heard[each] \ DOMAIN responses'[each] ]

Next ==
    \E handler \in Handlers :
        \E request \in outbox[handler] :
            \E response \in PossibleResponses(handler, request) : Respond(handler, request, response)

Spec == Init /\ [][Next]_<<responses, reads_waiting_since_decision_heard>>

====
