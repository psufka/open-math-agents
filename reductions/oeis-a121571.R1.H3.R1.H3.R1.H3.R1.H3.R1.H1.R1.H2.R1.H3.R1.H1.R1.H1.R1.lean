import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 537).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (117440512+q))).card = 1252852

def H2 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 537).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (121634816+q))).card = 1301191

def H3 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 537).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (125829120+q))).card = 1314274

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro t1 t2 t3
  let Low : ℕ → Prop := (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 537).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q)
  unfold H1 at t1
  unfold H2 at t2
  unfold H3 at t3
  have joined1 := tally_join Low 117440512 4194304 4194304 121634816 8388608 1252852 1301191 2554043
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have joined2 := tally_join Low 117440512 8388608 4194304 125829120 12582912 2554043 1314274 3868317
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans joined1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1
  refine (congrArg Finset.card ?_).trans joined2
  ext q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
