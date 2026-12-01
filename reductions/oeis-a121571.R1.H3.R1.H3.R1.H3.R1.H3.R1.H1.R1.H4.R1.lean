import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<1019215872, OMA.S_oeis_a121571.Rep (240*q+87) ↔ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 704).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) q

def H2 : Prop := ((range 109051904).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 704).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (683671552+q))).card = 13641012

def H3 : Prop := ((range 113246208).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 704).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (792723456+q))).card = 12453452

def H4 : Prop := ((range 113246208).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 704).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (905969664+q))).card = 11762446

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro classified t2 t3 t4
  let Low : ℕ → Prop := (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 704).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q)
  unfold H2 at t2
  unfold H3 at t3
  unfold H4 at t4
  have joined1 := tally_join Low 683671552 109051904 113246208 792723456 222298112 13641012 12453452 26094464
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have joined2 := tally_join Low 683671552 222298112 113246208 905969664 335544320 26094464 11762446 37856910
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans joined1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans t4
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4
  refine (congrArg Finset.card ?_).trans joined2
  ext q
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases inside : q<335544320
  · simp only [inside,true_and]
    exact not_congr (classified (683671552+q) (by omega))
  · simp only [inside,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
