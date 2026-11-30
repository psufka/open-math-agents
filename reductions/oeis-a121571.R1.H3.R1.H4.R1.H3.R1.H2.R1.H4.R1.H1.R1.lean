import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<176160768, (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) q ↔ (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 454).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q=174836279) q

def H2 : Prop := ((range 7064119).filter (fun i => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 454).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (167772160+i))).card = 7008208

def H3 : Prop := ((range 1324489).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 454).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q=174836279) (174836279+i))).card = 1315631

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro classified left right
  unfold H2 at left
  unfold H3 at right
  let Q : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149))
  have first : ((range 7064119).filter (fun i => ¬ Q (167772160+i))).card = 7008208 := by
    refine (congrArg Finset.card ?_).trans left
    ext i
    simp only [mem_filter,mem_range]
    by_cases h : i < 7064119
    · have atPage : 167772160+i < 176160768 := by omega
      have before : 167772160+i ≠ 174836279 := by omega
      have cls := classified (167772160+i) atPage
      simp only [h,true_and,Q,cls,before,or_false]
    · simp only [h,false_and]
  have last : ((range 1324489).filter (fun i => ¬ Q (174836279+i))).card = 1315631 := by
    refine (congrArg Finset.card ?_).trans right
    ext i
    simp only [mem_filter,mem_range]
    by_cases h : i < 1324489
    · have atPage : 174836279+i < 176160768 := by omega
      simp only [h,true_and,Q,classified (174836279+i) atPage]
    · simp only [h,false_and]
  have joined := tally_join Q 167772160 7064119 1324489 174836279 8388608 7008208 1315631 8323839
    (by decide) (by decide) (by decide) first last
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1
  refine (congrArg Finset.card ?_).trans joined
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
