import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1
open scoped Classical

/-- Positive exceptions in residue 85 modulo 240, through 340250525752. -/
def H1 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+85≤340250525752 ∧ 0<240*q+85 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+85))).card=1123960583

/-- Positive exceptions in residue 86 modulo 240, through 340250525752. -/
def H2 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+86≤340250525752 ∧ 0<240*q+86 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+86))).card=1076230561

/-- Positive exceptions in residue 87 modulo 240, through 340250525752. -/
def H3 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+87≤340250525752 ∧ 0<240*q+87 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+87))).card=226463300

/-- Positive exceptions in residue 88 modulo 240, through 340250525752. -/
def H4 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+88≤340250525752 ∧ 0<240*q+88 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))).card=3034186

section Proof

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H3 := by
  intro one two three four
  let miss (r : ℕ) := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  change miss 85=1123960583 at one
  change miss 86=1076230561 at two
  change miss 87=226463300 at three
  change miss 88=3034186 at four
  change miss 85+miss 86+miss 87+miss 88=2429688630
  exact (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) one two) three) four).trans (by decide)

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1
