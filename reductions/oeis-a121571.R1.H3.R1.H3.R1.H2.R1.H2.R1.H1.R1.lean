import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 669228657).filter (fun q => ¬ Rep (240*q+82))).card = 669228545

def H2 : Prop :=
  ((range 677617265).filter (fun q => 669228657 ≤ q ∧ ¬ Rep (240*q+82))).card = 8388604

def H3 : Prop :=
  ((range 1072227193).filter (fun q => 677617265 ≤ q ∧ ¬ Rep (240*q+82))).card = 213299648

private theorem partition (p : ℕ → Prop) (a b : ℕ) (hab : a ≤ b) :
    ((range b).filter p).card =
      ((range a).filter p).card + ((range b).filter (fun q => a ≤ q ∧ p q)).card := by
  have d : Disjoint ((range a).filter p) ((range b).filter (fun q => a ≤ q ∧ p q)) := by
    apply disjoint_left.mpr
    intro q hl hr
    have l := mem_range.mp (mem_filter.mp hl).1
    have r := (mem_filter.mp hr).2.1
    omega
  have covers : (range b).filter p =
      (range a).filter p ∪ (range b).filter (fun q => a ≤ q ∧ p q) := by
    ext q
    simp only [mem_filter,mem_range,mem_union]
    constructor
    · intro h
      by_cases before : q < a
      · exact Or.inl ⟨before,h.2⟩
      · exact Or.inr ⟨h.1,by omega,h.2⟩
    · rintro (⟨lo,pq⟩ | ⟨hi,_,pq⟩)
      · exact ⟨by omega,pq⟩
      · exact ⟨hi,pq⟩
  rw [covers,Finset.card_union_of_disjoint d]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro low first upper
  let P : ℕ → Prop := fun q => ¬ Rep (240*q+82)
  change ((range 1072227193).filter P).card = 890916797
  have large := partition P 677617265 1072227193 (by decide)
  have small := partition P 669228657 677617265 (by decide)
  change ((range 669228657).filter P).card = 669228545 at low
  change ((range 677617265).filter (fun q => 669228657 ≤ q ∧ P q)).card = 8388604 at first
  change ((range 1072227193).filter (fun q => 677617265 ≤ q ∧ P q)).card = 213299648 at upper
  rw [large,small,low,first,upper]

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
