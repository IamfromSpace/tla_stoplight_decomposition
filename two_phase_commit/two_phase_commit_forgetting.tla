---- MODULE two_phase_commit_forgetting ----

(* Lamport's TwoPhase, except that the transaction manager needn't durably
   remember votes: it may forget any of them at any time, and receive them
   again even once it has decided, but only commits while it remembers them
   all.  two_phase_commit_forgetting_equivalence_a and _b show that each
   refines the other. *)

CONSTANT RM

VARIABLES
    rmState,
    tmState,
    tmPrepared,
    msgs

Message == [ type : { "Prepared" }, rm : RM ] \cup [ type : { "Commit", "Abort" } ]

TPTypeOK ==
    /\ rmState \in [ RM -> { "working", "prepared", "committed", "aborted" } ]
    /\ tmState \in { "init", "committed", "aborted" }
    /\ tmPrepared \subseteq RM
    /\ msgs \subseteq Message

TPInit ==
    /\ rmState = [ rm \in RM |-> "working" ]
    /\ tmState = "init"
    /\ tmPrepared = {}
    /\ msgs = {}

TMRcvPrepared(rm) ==
    /\ [ type |-> "Prepared", rm |-> rm ] \in msgs
    /\ tmPrepared' = tmPrepared \cup { rm }
    /\ UNCHANGED <<rmState, tmState, msgs>>

TMForget ==
    /\ tmPrepared' \in SUBSET tmPrepared
    /\ UNCHANGED <<rmState, tmState, msgs>>

TMCommit ==
    /\ tmState = "init"
    /\ tmPrepared = RM
    /\ tmState' = "committed"
    /\ msgs' = msgs \cup { [ type |-> "Commit" ] }
    /\ UNCHANGED <<rmState, tmPrepared>>

TMAbort ==
    /\ tmState = "init"
    /\ tmState' = "aborted"
    /\ msgs' = msgs \cup { [ type |-> "Abort" ] }
    /\ UNCHANGED <<rmState, tmPrepared>>

RMPrepare(rm) ==
    /\ rmState[rm] = "working"
    /\ rmState' = [ rmState EXCEPT ![rm] = "prepared" ]
    /\ msgs' = msgs \cup { [ type |-> "Prepared", rm |-> rm ] }
    /\ UNCHANGED <<tmState, tmPrepared>>

RMChooseToAbort(rm) ==
    /\ rmState[rm] = "working"
    /\ rmState' = [ rmState EXCEPT ![rm] = "aborted" ]
    /\ UNCHANGED <<tmState, tmPrepared, msgs>>

RMRcvCommitMsg(rm) ==
    /\ [ type |-> "Commit" ] \in msgs
    /\ rmState' = [ rmState EXCEPT ![rm] = "committed" ]
    /\ UNCHANGED <<tmState, tmPrepared, msgs>>

RMRcvAbortMsg(rm) ==
    /\ [ type |-> "Abort" ] \in msgs
    /\ rmState' = [ rmState EXCEPT ![rm] = "aborted" ]
    /\ UNCHANGED <<tmState, tmPrepared, msgs>>

TPNext ==
    \/ TMForget
    \/ TMCommit
    \/ TMAbort
    \/ \E rm \in RM :
        \/ TMRcvPrepared(rm)
        \/ RMPrepare(rm)
        \/ RMChooseToAbort(rm)
        \/ RMRcvCommitMsg(rm)
        \/ RMRcvAbortMsg(rm)

TPSpec == TPInit /\ [][TPNext]_<<rmState, tmState, tmPrepared, msgs>>

TC == INSTANCE TCommit

====
