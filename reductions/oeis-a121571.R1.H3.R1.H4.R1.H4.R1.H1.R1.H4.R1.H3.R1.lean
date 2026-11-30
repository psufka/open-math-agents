import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151)) (260046848+q))).card=3349345

def H2 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151)) (276824064+q))).card=3060636

def H3 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151)) (293601280+q))).card=1294208

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total





set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+151))
  have t2 := tally_join P 260046848 16777216 16777216 276824064 33554432 3349345 3060636 6409981
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join P 260046848 33554432 8388608 293601280 41943040 6409981 1294208 7704189
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3
  refine (congrArg Finset.card ?_).trans t3
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
