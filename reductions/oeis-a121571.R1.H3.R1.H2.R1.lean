import OMAReductions.R_oeis_a121571_R1_H3_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1
open Finset
open scoped Classical

private theorem keep_initial (R : ℕ → Prop) [DecidablePred R] (b r n : ℕ)
    (small : 240*n+r ≤ b) (pos : 0 < r)
    (tail : ∀ q, n ≤ q → 240*q+r ≤ b → R q) :
    ((range (b/240+1)).filter (fun q => 240*q+r ≤ b ∧ 0 < 240*q+r ∧ ¬ R q)).card =
      ((range n).filter (fun q => ¬ R q)).card := by
  classical
  apply congrArg Finset.card
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨long, size, positive, absent⟩
    exact ⟨by by_contra bad; exact absent (tail q (by omega) size), absent⟩
  · rintro ⟨short, absent⟩
    exact ⟨by omega, by omega, by omega, absent⟩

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

private theorem pair_residues (f : ℕ → ℕ) :
    (∑ r ∈ range 240, if (68 ≤ r ∧ r ≤ 80) ∨ (213 ≤ r ∧ r ≤ 225) then f r else 0) =
      ∑ i ∈ range 13, (f (68+i) + f (213+i)) := by
  calc
    _ = (∑ r ∈ range 240, if 68 ≤ r ∧ r < 68+13 then f r else 0) +
        (∑ r ∈ range 240, if 213 ≤ r ∧ r < 213+13 then f r else 0) := by
      rw [← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      split_ifs <;> omega
    _ = _ := by rw [interval_sum f 68 13 (by decide), interval_sum f 213 13 (by decide), Finset.sum_add_distrib]


/-- Above each cutoff the two residue classes have no further exceptions up to the stated bound. -/
def H1 : Prop :=
  let width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
  ∀ i, i < 13 → ∀ q : ℕ,
    (width i ≤ q → 240*q+(68+i) ≤ 340250525752 → OMA.S_oeis_a121571.Rep (240*q+(68+i))) ∧
    (width i+2 ≤ q → 240*q+(213+i) ≤ 340250525752 → OMA.S_oeis_a121571.Rep (240*q+(213+i)))

/-- Below the cutoffs each pair has one fixed large-prime cardinality, with two extra exceptions in the second class. -/
def H2 : Prop :=
  let width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
  let attainable (k q : ℕ) := ∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = q
  let missed (i : ℕ) := ((Finset.range (width i)).filter (fun q => ¬ attainable (52+i) q)).card
  ∀ i, i < 13 →
    ((Finset.range (width i)).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+(68+i)))).card = missed i ∧
    ((Finset.range (width i+2)).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+(213+i)))).card = 2 + missed i

/-- The eight fixed-cardinality counts from 52 through 59. -/
def H3 : Prop :=
  let width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
  let attainable (k q : ℕ) := ∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = q
  let missed (i : ℕ) := ((Finset.range (width i)).filter (fun q => ¬ attainable (52+i) q)).card
  (∑ i ∈ Finset.range 8, missed i) = 2877445338

/-- The five fixed-cardinality counts from 60 through 64. -/
def H4 : Prop :=
  let width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
  let attainable (k q : ℕ) := ∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = q
  let missed (i : ℕ) := ((Finset.range (width i)).filter (fun q => ¬ attainable (52+i) q)).card
  (∑ j ∈ Finset.range 5, missed (8+j)) = 3202731524

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1.H2 := by
  classical
  intro tails paired small large
  let width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
  let attainable (k q : ℕ) := ∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = q
  let missed (i : ℕ) := ((Finset.range (width i)).filter (fun q => ¬ attainable (52+i) q)).card
  let row (r : ℕ) := ((range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  have widths : ∀ i ∈ range 13, width i ≤ 887161744 := by decide +kernel
  have each (i : ℕ) (hi : i < 13) : row (68+i) = missed i ∧ row (213+i) = 2+missed i := by
    have w := widths i (mem_range.mpr hi)
    have t := tails i hi
    have short := paired i hi
    exact ⟨(keep_initial (fun q => OMA.S_oeis_a121571.Rep (240*q+(68+i)))
          340250525752 (68+i) (width i) (by omega) (by omega) (fun q => (t q).1)).trans short.1,
      (keep_initial (fun q => OMA.S_oeis_a121571.Rep (240*q+(213+i)))
          340250525752 (213+i) (width i+2) (by omega) (by omega) (fun q => (t q).2)).trans short.2⟩
  have s : (∑ i ∈ range 8, missed i) = 2877445338 := small
  have l : (∑ j ∈ range 5, missed (8+j)) = 3202731524 := large
  have all : (∑ i ∈ range 13, missed i) = 6080176862 := by
    change (∑ i ∈ range (8+5), missed i) = 6080176862
    rw [sum_range_add, s, l]
  change (∑ r ∈ range 240, if (68 ≤ r ∧ r ≤ 80) ∨ (213 ≤ r ∧ r ≤ 225) then row r else 0) = 12160353750
  rw [pair_residues]
  calc
    _ = ∑ i ∈ range 13, (missed i + (2+missed i)) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨a,b⟩ := each i (mem_range.mp hi)
      rw [a,b]
    _ = 12160353750 := by simp [Finset.sum_add_distrib, all]

end OMA.R_oeis_a121571_R1_H3_R1_H2_R1
