import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (142606336+q))).card=8324968

def H2 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (150994944+q))).card=8326556

def H3 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (159383552+q))).card=8327756

section Proof

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro x y z
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  unfold H1 at x
  unfold H2 at y
  unfold H3 at z
  have tally1 := tally_join P 142606336 8388608 8388608 150994944 16777216 8324968 8326556 16651524
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans x
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans y
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have tally2 := tally_join P 142606336 16777216 8388608 159383552 25165824 16651524 8327756 24979280
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans z
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4
  refine (congrArg Finset.card ?_).trans tally2
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
