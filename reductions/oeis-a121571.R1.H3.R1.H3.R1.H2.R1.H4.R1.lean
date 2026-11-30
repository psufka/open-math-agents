import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

/-- The region below the minimum possible sixty-eight-prime sum. -/
def H1 : Prop := ((range 788529152).filter (fun q => ¬ Rep (240*(0+q)+84))).card = 788314057

/-- The first range requiring both representation alternatives. -/
def H2 : Prop :=
  ((range 251658240).filter (fun q => ¬ Rep (240*(788529152+q)+84))).card = 241756185

/-- The remaining finite window before the archived interval certificate starts. -/
def H3 : Prop :=
  ((range 243279628).filter (fun q => ¬ Rep (240*(1040187392+q)+84))).card = 15568320

/-- The archived sixty-eight-prime interval covers every quotient in the suffix. -/
def H4 : Prop := ∀ q, 1283467020 ≤ q → q < 1417710524 → Rep (240*q+84)

section Proof

private theorem card_partition (P : ℕ → Prop) (a b c d n : ℕ)
    (size : n = ((a+b)+c)+d)
    (tail : ∀ q, (a+b)+c ≤ q → q < n → P q) :
    ((range n).filter (fun q => ¬ P q)).card =
      ((range a).filter (fun q => ¬ P (0+q))).card +
      ((range b).filter (fun q => ¬ P (a+q))).card +
      ((range c).filter (fun q => ¬ P ((a+b)+q))).card := by
  simp only [zero_add, card_filter]
  rw [size, sum_range_add, sum_range_add, sum_range_add]
  have zero : (∑ i ∈ range d, (if ¬ P (((a+b)+c)+i) then 1 else 0 : ℕ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have small := mem_range.mp hi
    simp [tail (((a+b)+c)+i) (by omega) (by omega)]
  rw [zero,add_zero]

private theorem bounded_count (P : ℕ → Prop) (r bound n : ℕ)
    (valid : ∀ q < n, 240*q+r ≤ bound ∧ 0 < 240*q+r) :
    ((range n).filter (fun q => 240*q+r ≤ bound ∧ 0 < 240*q+r ∧ ¬ P q)).card =
      ((range n).filter (fun q => ¬ P q)).card := by
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨lo, _, _, good⟩
    exact ⟨lo,good⟩
  · rintro ⟨lo,good⟩
    exact ⟨lo,(valid q lo).1,(valid q lo).2,good⟩

private theorem normalized_partition (P : ℕ → Prop)
    (residue bound a b c d n midStart lateStart earlyN middleN lateN answer : ℕ)
    (size : n = ((a+b)+c)+d)
    (midAt : midStart = a) (lateAt : lateStart = a+b)
    (total : earlyN+middleN+lateN = answer)
    (valid : ∀ q < n, 240*q+residue ≤ bound ∧ 0 < 240*q+residue)
    (tail : ∀ q, (a+b)+c ≤ q → q < n → P q)
    (early : ((range a).filter (fun q => ¬ P (0+q))).card = earlyN)
    (middle : ((range b).filter (fun q => ¬ P (midStart+q))).card = middleN)
    (late : ((range c).filter (fun q => ¬ P (lateStart+q))).card = lateN) :
    ((range n).filter (fun q => 240*q+residue ≤ bound ∧ 0 < 240*q+residue ∧ ¬ P q)).card = answer := by
  rw [midAt] at middle
  rw [lateAt] at late
  exact (bounded_count P residue bound n valid).trans
    ((card_partition P a b c d n size tail).trans
      ((congrArg₂ (fun x y : ℕ => x+y)
        (congrArg₂ (fun x y : ℕ => x+y) early middle) late).trans total))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro early middle late cover
  let P (q : ℕ) : Prop := Rep (240*q+84)
  have tail (q : ℕ) (lo : (788529152+251658240)+243279628 ≤ q)
      (hi : q < 340250525752/240+1) : P q :=
    cover q (by omega) (by omega)
  have admissible : ∀ q < 340250525752/240+1, 240*q+84 ≤ 340250525752 ∧ 0 < 240*q+84 := by
    intro q hq
    omega
  exact normalized_partition P 84 340250525752 788529152 251658240 243279628 134243504
    (340250525752/240+1) 788529152 1040187392 788314057 241756185 15568320 1045638562
    (by decide) rfl (by decide) (by decide) admissible tail early middle late

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1
