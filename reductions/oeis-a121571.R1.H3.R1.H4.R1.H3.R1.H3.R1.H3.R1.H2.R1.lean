import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 464).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (125829120+q))).card = 7520942

def H2 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 464).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (134217728+q))).card = 7548321

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro u v
  unfold H1 at u
  unfold H2 at v
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 464).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  have t1 := tally_join P 125829120 8388608 8388608 134217728 16777216 7520942 7548321 15069263
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans u
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans v
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2
  refine (congrArg Finset.card ?_).trans t1
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
