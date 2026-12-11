---- MODULE two_phase_commit_forgetting_equivalence_a ----

(* Lamport's TwoPhase refines two_phase_commit_forgetting as it is: its
   transaction manager is one that happens never to forget a vote, nor to
   receive one once it has decided.  two_phase_commit_forgetting_equivalence_b
   shows the other direction. *)

EXTENDS TwoPhase

TwoPhaseCommitForgetting == INSTANCE two_phase_commit_forgetting

ImplementsTwoPhaseCommitForgetting == TwoPhaseCommitForgetting!TPSpec

====
