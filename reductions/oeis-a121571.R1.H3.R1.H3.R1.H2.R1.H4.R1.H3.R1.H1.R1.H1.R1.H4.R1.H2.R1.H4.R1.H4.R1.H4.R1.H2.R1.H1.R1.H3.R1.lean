import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
open private picked in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1

private def block (a b : ℕ) : List ℕ := List.range' a (b-a)
private def suffix (b : ℕ) : List ℕ := block b 132

private theorem pickedSplit (xs ys tail : List ℕ) :
    picked tail (xs++ys) = picked tail ys ++ picked (ys++tail) xs := by
  induction xs with
  | nil => simp [picked]
  | cons p ps ih =>
    simp only [List.cons_append, picked, ih, List.append_assoc]

def H1 : Prop := picked (suffix 77) (block 66 77) = [1048546681]
def H2 : Prop := picked (suffix 99) (block 77 99) = [1048520417, 1048548341]

section Proof
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro first second
  unfold H1 at first
  unfold H2 at second
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3
  change picked (suffix 99) (block 66 99) = [1048520417, 1048548341, 1048546681]
  rw [show block 66 99 = (block 66 77++block 77 99) by decide +kernel]
  rw [pickedSplit (block 66 77) (block 77 99) (suffix 99)]
  rw [show block 77 99++suffix 99 = suffix 77 by decide +kernel]
  rw [second, first] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
