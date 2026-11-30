import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop :=
  ((range 864026624).filter (fun q => ¬ Rep (240*(0+q)+85))).card = 858364101

def H2 : Prop :=
  ((range 234881024).filter (fun q => ¬ Rep (240*(864026624+q)+85))).card = 229815244

def H3 : Prop :=
  ((range 301154926).filter (fun q => ¬ Rep (240*(1098907648+q)+85))).card = 35781238

def H4 : Prop := ∀ q, 1400062574 ≤ q → q < 1417710524 → Rep (240*q+85)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro early middle late cover
  let P (q : ℕ) : Prop := Rep (240*q+85)
  have tail (q : ℕ) (lo : (864026624+234881024)+301154926 ≤ q)
      (hi : q < 340250525752/240+1) : P q := cover q (by omega) (by omega)
  have valid : ∀ q < 340250525752/240+1, 240*q+85 ≤ 340250525752 ∧ 0 < 240*q+85 := by
    intro q hq
    omega
  exact normalized_partition P 85 340250525752 864026624 234881024 301154926 17647950
    (340250525752/240+1) 864026624 1098907648 858364101 229815244 35781238 1123960583
    (by decide) rfl (by decide) (by decide) valid tail early middle late

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1
