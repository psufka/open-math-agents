import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 504).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q) (125829120+q))).card=8327308

def H2 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 504).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q) (134217728+q))).card=8335095

def H3 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 504).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q) (142606336+q))).card=8324968

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro a b c
  let P : ℕ → Prop := (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 504).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q)
  unfold H1 at a
  unfold H2 at b
  unfold H3 at c
  have t1 := tally_join P 125829120 8388608 8388608 134217728 16777216 8327308 8335095 16662403
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans a
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans b
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl)
  have t2 := tally_join P 125829120 16777216 8388608 142606336 25165824 16662403 8324968 24987371
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans t1
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans c
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2
  refine (congrArg Finset.card ?_).trans t2
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
