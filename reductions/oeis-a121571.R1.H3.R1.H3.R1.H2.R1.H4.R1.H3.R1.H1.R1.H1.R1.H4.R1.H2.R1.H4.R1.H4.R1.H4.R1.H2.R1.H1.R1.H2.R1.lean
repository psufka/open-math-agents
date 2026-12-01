import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
open private picked contribution in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1

private def block (a b : ℕ) : List ℕ := List.range' a (b-a)
private def suffix (b : ℕ) : List ℕ := block b 132

private theorem pickedSplit (xs ys tail : List ℕ) :
    picked tail (xs++ys) = picked tail ys ++ picked (ys++tail) xs := by
  induction xs with
  | nil => simp [picked]
  | cons p ps ih =>
    simp only [List.cons_append, picked, ih, List.append_assoc]

def H1 : Prop := picked (suffix 39) (block 33 39) = []
def H2 : Prop := picked (suffix 47) (block 39 47) = []
def H3 : Prop := picked (suffix 58) (block 47 58) = [1048523037, 1048553641, 1048517372]
def H4 : Prop := picked (suffix 66) (block 58 66) = [1048564337, 1048563851]

section Proof
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro first second third fourth
  unfold H1 at first
  unfold H2 at second
  unfold H3 at third
  unfold H4 at fourth
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2
  change picked (suffix 66) (block 33 66) = [1048564337, 1048563851, 1048523037, 1048553641, 1048517372]
  rw [show block 33 66 = (block 33 39++(block 39 47++(block 47 58++block 58 66))) by decide +kernel]
  rw [pickedSplit (block 33 39) ((block 39 47++(block 47 58++block 58 66))) (suffix 66)]
  rw [show (block 39 47++(block 47 58++block 58 66))++suffix 66 = suffix 39 by decide +kernel]
  rw [pickedSplit (block 39 47) ((block 47 58++block 58 66)) (suffix 66)]
  rw [show (block 47 58++block 58 66)++suffix 66 = suffix 47 by decide +kernel]
  rw [pickedSplit (block 47 58) (block 58 66) (suffix 66)]
  rw [show block 58 66++suffix 66 = suffix 58 by decide +kernel]
  rw [fourth, third, second, first] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
