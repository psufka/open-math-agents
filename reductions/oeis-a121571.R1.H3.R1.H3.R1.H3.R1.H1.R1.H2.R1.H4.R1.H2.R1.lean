import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1056964608+i))).card = 4043547

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1061158912+i))).card = 4018807

def H3 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1065353216+i))).card = 3988347

def H4 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85)) (1069547520+i))).card = 3954123

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+85))
  have t2 := tally_join P 1056964608 4194304 4194304 1061158912 8388608 4043547 4018807 8062354
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join P 1056964608 8388608 4194304 1065353216 12582912 8062354 3988347 12050701
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  have t4 := tally_join P 1056964608 12582912 4194304 1069547520 16777216 12050701 3954123 16004824
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      ext q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2
  refine (congrArg Finset.card ?_).trans t4
  ext q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
