import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 4194304).filter (fun q => ¬ Rep (240*(0+q)+86))).card = 3923660

def H2 : Prop := ((range 264241152).filter (fun q => ¬ Rep (240*(4194304+q)+86))).card = 236350239

def H3 : Prop := ((range 335544320).filter (fun q => ¬ Rep (240*(268435456+q)+86))).card = 297530198

def H4 : Prop := ((range 335544320).filter (fun q => ¬ Rep (240*(603979776+q)+86))).card = 292121608

section Proof

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro a b c d
  let P (q : ℕ) : Prop := Rep (240*q+86)
  unfold H2 at b
  unfold H1 at a
  have count2 := tally_join P 0 4194304 264241152 4194304 268435456 3923660 236350239 240273899
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans a
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans b
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold H3 at c
  have count3 := tally_join P 0 268435456 335544320 268435456 603979776 240273899 297530198 537804097
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans count2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans c
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold H4 at d
  have count4 := tally_join P 0 603979776 335544320 603979776 939524096 537804097 292121608 829925705
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans count3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans d
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1
  refine (congrArg Finset.card ?_).trans count4
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
