import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+87)) (0+q))).card = 3164031

def H2 : Prop := ((range 339738624).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+87)) (4194304+q))).card = 97418709

def H3 : Prop := ((range 339738624).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+87)) (343932928+q))).card = 58257579

def H4 : Prop := ((range 335544320).filter (fun q => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+87)) (683671552+q))).card = 37856910

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro a b c d
  unfold H1 at a
  unfold H2 at b
  unfold H3 at c
  unfold H4 at d
  let P (q : ℕ) : Prop := OMA.S_oeis_a121571.Rep (240*q+87)
  have goal1 := tally_join P 0 4194304 339738624 4194304 343932928 3164031 97418709 100582740
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans a
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans b
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  have goal2 := tally_join P 0 343932928 339738624 343932928 683671552 100582740 58257579 158840319
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans goal1
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans c
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  have goal3 := tally_join P 0 683671552 335544320 683671552 1019215872 158840319 37856910 196697229
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans goal2
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans d
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  refine (congrArg Finset.card ?_).trans goal3
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
