import OMAReductions.R_oeis_a121571_R1_H3_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1
open Finset
open scoped Classical

/-- Translation by 145 in the nine paired residues. -/
def H1 : Prop :=
  let row (r : ℕ) := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  ∀ r : ℕ, 81 ≤ r → r ≤ 89 → row (r+145) = row r+2

/-- The first four lower-residue counts. -/
def H2 : Prop :=
  let row (r : ℕ) := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  row 81 + row 82 + row 83 + row 84 = 3723183103

/-- The next four lower-residue counts. -/
def H3 : Prop :=
  let row (r : ℕ) := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  row 85 + row 86 + row 87 + row 88 = 2429688630

/-- The two counts that reduce to sums of eight large prime powers. -/
def H4 : Prop :=
  let row (r : ℕ) := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  row 89 = 749106 ∧ row 153 = 749108

section Proof

private theorem interval_sum (f : ℕ → ℕ) (a n : ℕ) (bound : a+n ≤ 240) :
    (∑ r ∈ range 240, if a ≤ r ∧ r < a+n then f r else 0) =
      ∑ i ∈ range n, f (a+i) := by
  classical
  rw [← Finset.sum_filter]
  have same : (range 240).filter (fun r => a ≤ r ∧ r < a+n) = Ico a (a+n) := by
    ext r
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [same, sum_Ico_eq_sum_range]
  simp

private theorem sum_parts (f : ℕ → ℕ) :
    (∑ r ∈ range 240, if (81 ≤ r ∧ r ≤ 89) ∨ r = 153 ∨ (226 ≤ r ∧ r ≤ 234) then f r else 0) =
    (∑ i ∈ range 9, f (81+i)) + (∑ i ∈ range 1, f (153+i)) + (∑ i ∈ range 9, f (226+i)) := by
  calc
    _ = (∑ r ∈ range 240, if 81 ≤ r ∧ r < 81+9 then f r else 0) +
        (∑ r ∈ range 240, if 153 ≤ r ∧ r < 153+1 then f r else 0) +
        (∑ r ∈ range 240, if 226 ≤ r ∧ r < 226+9 then f r else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro r _
      split_ifs <;> omega
    _ = _ := by rw [interval_sum f 81 9 (by decide), interval_sum f 153 1 (by decide), interval_sum f 226 9 (by decide)]

set_option maxHeartbeats 1200000 in
private theorem count_total (f : ℕ → ℕ)
    (pairing : ∀ r : ℕ, 81 ≤ r → r ≤ 89 → f (r+145) = f r+2)
    (other : f 153 = 749108)
    (one : f 81+f 82+f 83+f 84=3723183103)
    (two : f 85+f 86+f 87+f 88=2429688630) (singleton : f 89=749106) :
    (∑ r ∈ range 240, if (81 ≤ r ∧ r ≤ 89) ∨ r = 153 ∨ (226 ≤ r ∧ r ≤ 234) then f r else 0)=12307990804 := by
  rw [sum_parts]
  have match81 : f 226 = f 81+2 := pairing 81 (by decide) (by decide)
  have match82 : f 227 = f 82+2 := pairing 82 (by decide) (by decide)
  have match83 : f 228 = f 83+2 := pairing 83 (by decide) (by decide)
  have match84 : f 229 = f 84+2 := pairing 84 (by decide) (by decide)
  have match85 : f 230 = f 85+2 := pairing 85 (by decide) (by decide)
  have match86 : f 231 = f 86+2 := pairing 86 (by decide) (by decide)
  have match87 : f 232 = f 87+2 := pairing 87 (by decide) (by decide)
  have match88 : f 233 = f 88+2 := pairing 88 (by decide) (by decide)
  have match89 : f 234 = f 89+2 := pairing 89 (by decide) (by decide)
  norm_num [Finset.sum_range_succ] <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1.H3 := by
  classical
  intro pairing one two singleton
  let row (r : ℕ) := ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  change row 89=749106 ∧ row 153=749108 at singleton
  exact count_total row pairing singleton.2 one two singleton.1

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1
