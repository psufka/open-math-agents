import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
  constructor
  · refine ⟨([2,7,13,17,19,23,29,31,41,43,47,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,241,251,271,281] : List ℕ).toFinset, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
  · refine ⟨([2,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,211,223,227,241,251,257,263,269,283] : List ℕ).toFinset, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
