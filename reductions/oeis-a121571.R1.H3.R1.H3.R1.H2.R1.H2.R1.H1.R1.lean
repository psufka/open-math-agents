import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

private theorem joinSets (A B C : Finset ℕ) (u v w a b : ℕ) (ab : a ≤ b)
    (low : A.card = u) (first : B.card = v) (upper : C.card = w)
    (before : ∀ q ∈ A, q < a)
    (inside : ∀ q ∈ B, a ≤ q ∧ q < b)
    (after : ∀ q ∈ C, b ≤ q) :
    ((A ∪ B) ∪ C).card = u + v + w := by
  have sepAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro q al br
    have l := before q al
    have r := (inside q br).1
    omega
  have sepABC : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro q hl hr
    have r := after q hr
    rcases mem_union.mp hl with al | bl
    · have l := before q al
      omega
    · have l := (inside q bl).2
      omega
  rw [card_union_of_disjoint sepABC,card_union_of_disjoint sepAB,low,first,upper]

def H1 : Prop := ((range 669228657).filter (fun q => ¬ Rep (240*q+82))).card = 669228545

def H2 : Prop :=
  ((range 677617265).filter (fun q => 669228657 ≤ q ∧ ¬ Rep (240*q+82))).card = 8388604

def H3 : Prop :=
  ((range 1072227193).filter (fun q => 677617265 ≤ q ∧ ¬ Rep (240*q+82))).card = 213299648

set_option maxRecDepth 4000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro low first upper
  unfold H1 at low
  unfold H2 at first
  unfold H3 at upper
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  have counted := joinSets _ _ _ 669228545 8388604 213299648
    669228657 677617265 (by decide) low first upper
    (fun q h => Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    (fun q h => ⟨(Finset.mem_filter.mp h).2.1, Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩)
    (fun q h => (Finset.mem_filter.mp h).2.1)
  have total := counted.trans (by decide : 669228545 + 8388604 + 213299648 = 890916797)
  refine (congrArg Finset.card ?_).trans total
  apply Finset.ext
  intro q
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi,miss⟩
    by_cases little : q < 669228657
    · exact Or.inl (Or.inl ⟨little,miss⟩)
    by_cases inside : q < 677617265
    · exact Or.inl (Or.inr ⟨inside,by omega,miss⟩)
    · exact Or.inr ⟨hi,by omega,miss⟩
  · rintro ((⟨before,miss⟩ | ⟨before,_,miss⟩) | ⟨before,_,miss⟩) <;>
      exact ⟨by omega,miss⟩

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
