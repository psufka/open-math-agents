import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<218103808, (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151)) q ↔ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 479).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q

def H2 : Prop := ((range 6873016).filter (fun i => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 479).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (209715200+i))).card = 1520724

def H3 : Prop := ((range 1515592).filter (fun i => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 479).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (216588216+i))).card = 351971

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro classified left right
  unfold H2 at left
  unfold H3 at right
  let Q : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151))
  have first : ((range 6873016).filter (fun i => ¬ Q (209715200+i))).card = 1520724 := by
    refine (congrArg Finset.card ?_).trans left
    ext i
    simp only [mem_filter,mem_range]
    by_cases h : i < 6873016
    · have atPage : 209715200+i < 218103808 := by omega
      simp only [h,true_and,Q,classified (209715200+i) atPage]
    · simp only [h,false_and]
  have last : ((range 1515592).filter (fun i => ¬ Q (216588216+i))).card = 351971 := by
    refine (congrArg Finset.card ?_).trans right
    ext i
    simp only [mem_filter,mem_range]
    by_cases h : i < 1515592
    · have atPage : 216588216+i < 218103808 := by omega
      simp only [h,true_and,Q,classified (216588216+i) atPage]
    · simp only [h,false_and]
  have joined := tally_join Q 209715200 6873016 1515592 216588216 8388608 1520724 351971 1872695
    (by decide) (by decide) (by decide) first last
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1
  refine (congrArg Finset.card ?_).trans joined
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
