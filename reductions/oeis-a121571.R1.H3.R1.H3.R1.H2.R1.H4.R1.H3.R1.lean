import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 33554432).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1040187392+i))).card=13447437

def H2 : Prop := ((range 33554432).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1073741824+i))).card=2097860

def H3 : Prop := ((range 33554432).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1107296256+i))).card=23023

def H4 : Prop := ∀ q : ℕ, 1140850688≤q → q<1283467020 → OMA.S_oeis_a121571.Rep (240*q+84)

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total


private theorem no_gaps (P : ℕ → Prop) (a b : ℕ)
    (sound : ∀ q, a≤q → q<b → P q) :
    ((range (b-a)).filter (fun i => ¬P (a+i))).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j member
  obtain ⟨inside,falls⟩ := Finset.mem_filter.mp member
  have less := Finset.mem_range.mp inside
  exact falls (sound (a+j) (by omega) (by omega))

set_option maxRecDepth 12000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84))
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  have last := no_gaps P 1140850688 1283467020 h4
  have join2 := tally_join P 1040187392 33554432 33554432 1073741824 67108864 13447437 2097860 15545297
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans h1
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans h2
      ext q
      simp only [mem_filter] <;> rfl)
  have join3 := tally_join P 1040187392 67108864 33554432 1107296256 100663296 15545297 23023 15568320
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans join2
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans h3
      ext q
      simp only [mem_filter] <;> rfl)
  have join4 := tally_join P 1040187392 100663296 142616332 1140850688 243279628 15568320 0 15568320
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans join3
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans last
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3
  refine (congrArg Finset.card ?_).trans join4
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
