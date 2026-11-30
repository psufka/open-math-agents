import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop :=
  ((range 1019215872).filter (fun q => ¬ Rep (240*(0+q)+87))).card = 196697229

def H2 : Prop :=
  ((range 113246208).filter (fun q => ¬ Rep (240*(1019215872+q)+87))).card = 11677928

def H3 : Prop :=
  ((range 146800640).filter (fun q => ¬ Rep (240*(1132462080+q)+87))).card = 14318275

def H4 : Prop :=
  ((range 138447804).filter (fun q => ¬ Rep (240*(1279262720+q)+87))).card = 3769868

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro a b c d
  unfold H1 at a
  unfold H2 at b
  unfold H3 at c
  unfold H4 at d
  let P (q : ℕ) : Prop := Rep (240*q+87)
  have goal1 := tally_join P 0 1019215872 113246208 1019215872 1132462080 196697229 11677928 208375157
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans a
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans b
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  have goal2 := tally_join P 0 1132462080 146800640 1132462080 1279262720 208375157 14318275 222693432
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans goal1
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans c
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  have goal3 := tally_join P 0 1279262720 138447804 1279262720 1417710524 222693432 3769868 226463300
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans goal2
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans d
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1.H3
  refine (congrArg Finset.card ?_).trans goal3
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter,Finset.mem_range,Nat.zero_add]
  by_cases inside : q<1417710524
  · have bound : 240*q+87 ≤ 340250525752 := by omega
    have positive : 0 < 240*q+87 := by omega
    simp only [inside,bound,positive,true_and] <;> rfl
  · simp only [inside,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1
