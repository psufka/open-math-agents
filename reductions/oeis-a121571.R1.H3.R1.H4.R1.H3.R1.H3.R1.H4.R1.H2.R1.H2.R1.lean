import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (218103808+q))).card=7399473

def H2 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (226492416+q))).card=7458058

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total





set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150))
  have t2 := tally_join P 218103808 8388608 8388608 226492416 16777216 7399473 7458058 14857531
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2
  refine (congrArg Finset.card ?_).trans t2
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
