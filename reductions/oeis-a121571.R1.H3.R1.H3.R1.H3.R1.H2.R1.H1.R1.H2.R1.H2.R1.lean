import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 25165824).filter (fun q => ¬ Rep (240*(8388608+q)+86))).card = 22847837

def H2 : Prop := ((range 20971520).filter (fun q => ¬ Rep (240*(33554432+q)+86))).card = 18995847

def H3 : Prop := ((range 20971520).filter (fun q => ¬ Rep (240*(54525952+q)+86))).card = 18988498

def H4 : Prop := ((range 20971520).filter (fun q => ¬ Rep (240*(75497472+q)+86))).card = 18848480

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let P (q : ℕ) : Prop := Rep (240*q+86)
  have tally2 := tally_join P 8388608 25165824 20971520 33554432 46137344 22847837 18995847 41843684
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [mem_filter] <;> rfl)
  have tally3 := tally_join P 8388608 46137344 20971520 54525952 67108864 41843684 18988498 60832182
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally2
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [mem_filter] <;> rfl)
  have tally4 := tally_join P 8388608 67108864 20971520 75497472 88080384 60832182 18848480 79680662
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally3
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2
  refine (congrArg Finset.card ?_).trans tally4
  ext q
  simp only [mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
