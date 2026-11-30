import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<58720256, OMA.S_oeis_a121571.Rep (240*q+150) ↔ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 345).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q

def H2 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 345).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (0+q))).card = 15463865

def H3 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 345).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (16777216+q))).card = 15155518

def H4 : Prop := ((range 25165824).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 345).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (33554432+q))).card = 22816256

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro classified u v w
  unfold H2 at u
  unfold H3 at v
  unfold H4 at w
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 345).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  have t1 := tally_join P 0 16777216 16777216 16777216 33554432 15463865 15155518 30619383
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans u
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans v
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  have t2 := tally_join P 0 33554432 25165824 33554432 58720256 30619383 22816256 53435639
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans t1
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans w
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1
  refine (congrArg Finset.card ?_).trans t2
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add]
  by_cases h : q < 58720256
  · have bound : 240*q+150 ≤ 340250525752 := by omega
    have positive : 0 < 240*q+150 := by omega
    simp only [h,Nat.zero_le,bound,positive,true_and]
    exact not_congr (classified q h)
  · simp only [h,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
