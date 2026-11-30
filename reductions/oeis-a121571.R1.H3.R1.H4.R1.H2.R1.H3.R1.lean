import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1
open scoped Classical

def H1 : Prop := ((Finset.range 236760139).filter (fun q => 240*q+66 ≤ 340250525752 ∧ 0 < 240*q+66 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+66))).card=205690908

def H2 : Prop := ((Finset.range 236760139).filter (fun q => 240*q+66 ≤ 340250525752 ∧ 0 < 240*q+66 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+66))).card=((Finset.range 236760139).filter (fun q => 240*q+147 ≤ 340250525752 ∧ 0 < 240*q+147 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+147))).card+3556

section Proof

private theorem subtract_sparse (F : ℕ → ℕ) (high : F 66=205690908)
    (difference : F 66=F 147+3556) : F 147=205687352 := by omega

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1.H3 := by
  classical
  intro high difference
  let F (r : ℕ) := ((Finset.range 236760139).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  exact subtract_sparse F high difference

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1
