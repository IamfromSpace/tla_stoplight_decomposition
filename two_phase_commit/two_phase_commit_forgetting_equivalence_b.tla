---- MODULE two_phase_commit_forgetting_equivalence_b ----

(* two_phase_commit_forgetting refines Lamport's TwoPhase, with tmReceived
   standing in for TwoPhase's tmPrepared: every vote the forgetting manager has
   received while undecided, whether it still remembers it or not.  It's a
   history variable, so it doesn't constrain the forgetting spec.
   two_phase_commit_forgetting_equivalence_a shows the other direction. *)

EXTENDS two_phase_commit_forgetting

VARIABLE tmReceived

TPSpecWithHistory ==
    /\ TPInit
    /\ tmReceived = {}
    /\ [][/\ TPNext
          /\ tmReceived' = IF tmState = "init" THEN tmReceived \cup tmPrepared' ELSE tmReceived
         ]_<<rmState, tmState, tmPrepared, msgs, tmReceived>>

TwoPhase == INSTANCE TwoPhase WITH tmPrepared <- tmReceived

ImplementsTwoPhase == TwoPhase!TPSpec

====
