import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1040187392+i))).card=4777509

def H2 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1048576000+i))).card=3850185

def H3 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1056964608+i))).card=2871425

def H4 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1065353216+i))).card=1948318

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total


set_option maxRecDepth 12000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84))
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  have join2 := tally_join P 1040187392 8388608 8388608 1048576000 16777216 4777509 3850185 8627694
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [mem_filter] <;> rfl)
  have join3 := tally_join P 1040187392 16777216 8388608 1056964608 25165824 8627694 2871425 11499119
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans join2
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [mem_filter] <;> rfl)
  have join4 := tally_join P 1040187392 25165824 8388608 1065353216 33554432 11499119 1948318 13447437
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans join3
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1
  refine (congrArg Finset.card ?_).trans join4
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
