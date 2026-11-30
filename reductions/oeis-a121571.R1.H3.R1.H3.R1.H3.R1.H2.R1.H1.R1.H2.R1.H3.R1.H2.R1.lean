import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun q => ¬ Rep (240*(121634816+q)+86))).card = 7567944

def H2 : Prop := ((range 4194304).filter (fun q => ¬ Rep (240*(130023424+q)+86))).card = 3740098

def H3 : Prop := ((range 4194304).filter (fun q => ¬ Rep (240*(134217728+q)+86))).card = 3757442

def H4 : Prop := ((range 4194304).filter (fun q => ¬ Rep (240*(138412032+q)+86))).card = 3790878

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let P (q : ℕ) : Prop := Rep (240*q+86)
  have tally2 := tally_join P 121634816 8388608 4194304 130023424 12582912 7567944 3740098 11308042
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [mem_filter] <;> rfl)
  have tally3 := tally_join P 121634816 12582912 4194304 134217728 16777216 11308042 3757442 15065484
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally2
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [mem_filter] <;> rfl)
  have tally4 := tally_join P 121634816 16777216 4194304 138412032 20971520 15065484 3790878 18856362
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally3
      ext q
      simp only [mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2
  refine (congrArg Finset.card ?_).trans tally4
  ext q
  simp only [mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
