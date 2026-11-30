import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 16777216).filter (fun q => ¬ Rep (240*(0+q)+85))).card = 16600084

def H2 : Prop := ((range 251658240).filter (fun q => ¬ Rep (240*(16777216+q)+85))).card = 249778988

def H3 : Prop := ((range 268435456).filter (fun q => ¬ Rep (240*(268435456+q)+85))).card = 266858855

def H4 : Prop := ((range 327155712).filter (fun q => ¬ Rep (240*(536870912+q)+85))).card = 325126174

section Proof

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro a b c d
  let P (q : ℕ) : Prop := Rep (240*q+85)
  unfold H1 at a
  unfold H2 at b
  unfold H3 at c
  unfold H4 at d
  have sum1 := tally_join P 0 16777216 251658240 16777216 268435456 16600084 249778988 266379072
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans a
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans b
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have sum2 := tally_join P 0 268435456 268435456 268435456 536870912 266379072 266858855 533237927
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans sum1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans c
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have sum3 := tally_join P 0 536870912 327155712 536870912 864026624 533237927 325126174 858364101
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans sum2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans d
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1
  refine (congrArg Finset.card ?_).trans sum3
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
