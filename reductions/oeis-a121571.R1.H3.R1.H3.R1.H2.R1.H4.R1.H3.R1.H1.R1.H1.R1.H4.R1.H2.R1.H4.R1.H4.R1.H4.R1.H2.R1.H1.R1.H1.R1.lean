import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
open private picked contribution in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1

private def block (a b : ℕ) : List ℕ := List.range' a (b-a)
private def suffix (b : ℕ) : List ℕ := block b 132

private theorem pickedSplit (xs ys tail : List ℕ) :
    picked tail (xs++ys) = picked tail ys ++ picked (ys++tail) xs := by
  induction xs with
  | nil => simp [picked]
  | cons p ps ih =>
    simp only [List.cons_append, picked, ih, List.append_assoc]

def H1 : Prop := picked (suffix 5) (block 0 5) = []
def H2 : Prop := picked (suffix 13) (block 5 13) = []
def H3 : Prop := picked (suffix 21) (block 13 21) = [1048557034, 1048530762, 1048523560]
def H4 : Prop := picked (suffix 33) (block 21 33) = []

section Proof
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro first second third fourth
  unfold H1 at first
  unfold H2 at second
  unfold H3 at third
  unfold H4 at fourth
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1
  change picked (suffix 33) (block 0 33) = [1048557034, 1048530762, 1048523560]
  rw [show block 0 33 = (block 0 5++(block 5 13++(block 13 21++block 21 33))) by decide +kernel]
  rw [pickedSplit (block 0 5) ((block 5 13++(block 13 21++block 21 33))) (suffix 33)]
  rw [show (block 5 13++(block 13 21++block 21 33))++suffix 33 = suffix 5 by decide +kernel]
  rw [pickedSplit (block 5 13) ((block 13 21++block 21 33)) (suffix 33)]
  rw [show (block 13 21++block 21 33)++suffix 33 = suffix 13 by decide +kernel]
  rw [pickedSplit (block 13 21) (block 21 33) (suffix 33)]
  rw [show block 21 33++suffix 33 = suffix 21 by decide +kernel]
  rw [fourth, third, second, first] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
