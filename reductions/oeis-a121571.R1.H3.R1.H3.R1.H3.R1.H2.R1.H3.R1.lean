import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 41943040).filter (fun q => ¬ Rep (240*(1098907648+q)+86))).card = 36299013

def H2 : Prop := ((range 46137344).filter (fun q => ¬ Rep (240*(1140850688+q)+86))).card = 37499294

def H3 : Prop := ((range 46137344).filter (fun q => ¬ Rep (240*(1186988032+q)+86))).card = 26639399

def H4 : Prop := ((range 46137344).filter (fun q => ¬ Rep (240*(1233125376+q)+86))).card = 6926440

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let P (q : ℕ) : Prop := Rep (240*q+86)
  have tally2 := tally_join P 1098907648 41943040 46137344 1140850688 88080384 36299013 37499294 73798307
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [mem_filter] <;> rfl)
  have tally3 := tally_join P 1098907648 88080384 46137344 1186988032 134217728 73798307 26639399 100437706
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally2
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [mem_filter] <;> rfl)
  have tally4 := tally_join P 1098907648 134217728 46137344 1233125376 180355072 100437706 6926440 107364146
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally3
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3
  refine (congrArg Finset.card ?_).trans tally4
  ext q
  simp only [mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
