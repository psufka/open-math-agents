import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
open private candidates entries in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1
open private clipped cost ids from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1

private def contribution (p : ℕ) (suffix : List ℕ) : List ℕ :=
  if cost p < 1048576000 then
    (clipped cost suffix 2 (1048510464-cost p) (1048576000-cost p)).map (·+cost p)
  else []

private def picked (suffix : List ℕ) : List ℕ → List ℕ
  | [] => []
  | p::ps => picked suffix ps ++ contribution p (ps++suffix)

private theorem partition (xs suffix : List ℕ) :
    clipped cost (xs++suffix) 3 1048510464 1048576000 =
      clipped cost suffix 3 1048510464 1048576000 ++ picked suffix xs := by
  induction xs with
  | nil => simp [picked]
  | cons p ps ih =>
    change clipped cost (ps++suffix) 3 1048510464 1048576000 ++ contribution p (ps++suffix) =
      clipped cost suffix 3 1048510464 1048576000 ++ (picked suffix ps ++ contribution p (ps++suffix))
    rw [ih, List.append_assoc]

private def b0 := List.range' 0 33
private def b1 := List.range' 33 33
private def b2 := List.range' 66 33
private def b3 := List.range' 99 33

def H1 : Prop := picked (b1++(b2++b3)) b0 = [1048557034, 1048530762, 1048523560]
def H2 : Prop := picked (b2++b3) b1 = [1048564337, 1048563851, 1048523037, 1048553641, 1048517372]
def H3 : Prop := picked b3 b2 = [1048520417, 1048548341, 1048546681]
def H4 : Prop := clipped cost b3 3 1048510464 1048576000 = []

section Proof
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro first second third fourth
  unfold H1 at first
  unfold H2 at second
  unfold H3 at third
  unfold H4 at fourth
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 candidates
  have splitIds : ids = b0++(b1++(b2++b3)) := by decide +kernel
  rw [splitIds, partition b0 (b1++(b2++b3)), partition b1 (b2++b3), partition b2 b3]
  rw [first, second, third, fourth] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
