import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1
open scoped Classical

/-- Positive exceptions in residue 81 modulo 240, through 340250525752. -/
def H1 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+81≤340250525752 ∧ 0<240*q+81 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+81))).card=820736525

/-- Positive exceptions in residue 82 modulo 240, through 340250525752. -/
def H2 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+82≤340250525752 ∧ 0<240*q+82 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+82))).card=890916797

/-- Positive exceptions in residue 83 modulo 240, through 340250525752. -/
def H3 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+83≤340250525752 ∧ 0<240*q+83 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+83))).card=965891219

/-- Positive exceptions in residue 84 modulo 240, through 340250525752. -/
def H4 : Prop := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+84≤340250525752 ∧ 0<240*q+84 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+84))).card=1045638562

section Proof

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H2 := by
  intro one two three four
  let miss (r : ℕ) := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  change miss 81=820736525 at one
  change miss 82=890916797 at two
  change miss 83=965891219 at three
  change miss 84=1045638562 at four
  change miss 81+miss 82+miss 83+miss 84=3723183103
  exact (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) one two) three) four).trans (by decide)

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1
