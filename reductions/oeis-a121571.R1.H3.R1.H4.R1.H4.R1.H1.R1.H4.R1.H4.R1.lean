import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151)) (301989888+q))).card=1321747

def H2 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151)) (318767104+q))).card=118252

def H3 : Prop := ((range 14049183).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151)) (335544320+q))).card=160

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total





set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151))
  have t2 := tally_join P 301989888 16777216 16777216 318767104 33554432 1321747 118252 1439999
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join P 301989888 33554432 14049183 335544320 47603615 1439999 160 1440159
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4
  refine (congrArg Finset.card ?_).trans t3
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1
