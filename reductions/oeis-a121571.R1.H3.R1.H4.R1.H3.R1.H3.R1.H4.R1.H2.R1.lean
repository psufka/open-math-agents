import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (201326592+q))).card=14819634

def H2 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (218103808+q))).card=14857531

def H3 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (234881024+q))).card=7373585

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total





set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150))
  have t2 := tally_join P 201326592 16777216 16777216 218103808 33554432 14819634 14857531 29677165
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join P 201326592 33554432 8388608 234881024 41943040 29677165 7373585 37050750
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2
  refine (congrArg Finset.card ?_).trans t3
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
