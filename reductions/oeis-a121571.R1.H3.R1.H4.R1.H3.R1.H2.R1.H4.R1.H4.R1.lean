import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (243269632+i))).card = 5560287

def H2 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (251658240+i))).card = 3029286

def H3 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (260046848+i))).card = 819257

def H4 : Prop := ((range 16627127).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (268435456+i))).card = 67532

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let Q : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149))
  have t2 := tally_join Q 243269632 8388608 8388608 251658240 16777216 5560287 3029286 8589573
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join Q 243269632 16777216 8388608 260046848 25165824 8589573 819257 9408830
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have t4 := tally_join Q 243269632 25165824 16627127 268435456 41792951 9408830 67532 9476362
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4
  refine (congrArg Finset.card ?_).trans t4
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
