import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (209715200+i))).card = 8301642

def H2 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (218103808+i))).card = 8207746

def H3 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (226492416+i))).card = 7944961

def H4 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (234881024+i))).card = 7185910

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let Q : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149))
  have t2 := tally_join Q 209715200 8388608 8388608 218103808 16777216 8301642 8207746 16509388
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join Q 209715200 16777216 8388608 226492416 25165824 16509388 7944961 24454349
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have t4 := tally_join Q 209715200 25165824 8388608 234881024 33554432 24454349 7185910 31640259
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3
  refine (congrArg Finset.card ?_).trans t4
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1
