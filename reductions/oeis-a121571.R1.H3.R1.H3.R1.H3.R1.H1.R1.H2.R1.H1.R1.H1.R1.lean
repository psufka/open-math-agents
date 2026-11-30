import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (864026624+i))).card = 4169884

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (868220928+i))).card = 4170696

def H3 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (872415232+i))).card = 4166780

def H4 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (876609536+i))).card = 4165898

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85))
  have t2 := tally_join P 864026624 4194304 4194304 868220928 8388608 4169884 4170696 8340580
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join P 864026624 8388608 4194304 872415232 12582912 8340580 4166780 12507360
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have t4 := tally_join P 864026624 12582912 4194304 876609536 16777216 12507360 4165898 16673258
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1
  refine (congrArg Finset.card ?_).trans t4
  ext q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
