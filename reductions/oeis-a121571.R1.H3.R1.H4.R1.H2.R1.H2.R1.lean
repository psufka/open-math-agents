import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1
open scoped Classical

def H1 : Prop := ((Finset.range 212128782).filter (fun q => 240*q+65 ≤ 340250525752 ∧ 0 < 240*q+65 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+65))).card=185810515

def H2 : Prop := ((Finset.range 212128782).filter (fun q => 240*q+65 ≤ 340250525752 ∧ 0 < 240*q+65 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+65))).card=((Finset.range 212128782).filter (fun q => 240*q+146 ≤ 340250525752 ∧ 0 < 240*q+146 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+146))).card+86

section Proof

private theorem subtract_sparse (F : ℕ → ℕ) (high : F 65=185810515)
    (difference : F 65=F 146+86) : F 146=185810429 := by omega

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1.H2 := by
  classical
  intro high difference
  let F (r : ℕ) := ((Finset.range 212128782).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  exact subtract_sparse F high difference

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1
