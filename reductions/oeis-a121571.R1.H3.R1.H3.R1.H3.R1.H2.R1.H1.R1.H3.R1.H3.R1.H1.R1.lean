import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun q => ¬ Rep (240*(436207616+q)+86))).card = 7417677

def H2 : Prop := ((range 4194304).filter (fun q => ¬ Rep (240*(444596224+q)+86))).card = 3708675

def H3 : Prop := ((range 4194304).filter (fun q => ¬ Rep (240*(448790528+q)+86))).card = 3710353

def H4 : Prop := ((range 4194304).filter (fun q => ¬ Rep (240*(452984832+q)+86))).card = 3718824

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let P (q : ℕ) : Prop := Rep (240*q+86)
  have tally2 := tally_join P 436207616 8388608 4194304 444596224 12582912 7417677 3708675 11126352
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [mem_filter] <;> rfl)
  have tally3 := tally_join P 436207616 12582912 4194304 448790528 16777216 11126352 3710353 14836705
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally2
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [mem_filter] <;> rfl)
  have tally4 := tally_join P 436207616 16777216 4194304 452984832 20971520 14836705 3718824 18555529
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally3
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1
  refine (congrArg Finset.card ?_).trans tally4
  ext q
  simp only [mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
