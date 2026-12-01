import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1073741824+i))).card = 3913318

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1077936128+i))).card = 3865979

def H3 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1082130432+i))).card = 3807568

def H4 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1086324736+i))).card = 3741776

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85))
  have t2 := tally_join P 1073741824 4194304 4194304 1077936128 8388608 3913318 3865979 7779297
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join P 1073741824 8388608 4194304 1082130432 12582912 7779297 3807568 11586865
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have t4 := tally_join P 1073741824 12582912 4194304 1086324736 16777216 11586865 3741776 15328641
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3
  refine (congrArg Finset.card ?_).trans t4
  ext q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
