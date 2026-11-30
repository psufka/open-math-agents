import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 637).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (595591168+q))).card = 627778

def H2 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 637).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (599785472+q))).card = 646262

def H3 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 637).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (603979776+q))).card = 594600

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro t1 t2 t3
  let Low : ℕ → Prop := (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 637).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q)
  unfold H1 at t1
  unfold H2 at t2
  unfold H3 at t3
  have joined1 := tally_join Low 595591168 4194304 4194304 599785472 8388608 627778 646262 1274040
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have joined2 := tally_join Low 595591168 8388608 4194304 603979776 12582912 1274040 594600 1868640
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans joined1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3
  refine (congrArg Finset.card ?_).trans joined2
  ext q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
