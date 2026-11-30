import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 16777216).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (788529152+i))).card=16773135

def H2 : Prop := ((range 16777216).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (805306368+i))).card=16774050

def H3 : Prop := ((range 16777216).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (822083584+i))).card=16774549

def H4 : Prop := ((range 16777216).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (838860800+i))).card=16774272

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total


set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro t1 t2 t3 t4
  unfold H1 at t1
  unfold H2 at t2
  unfold H3 at t3
  unfold H4 at t4
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84))
  have joined2 := tally_join P 788529152 16777216 16777216 805306368 33554432 16773135 16774050 33547185
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans t1
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [mem_filter] <;> rfl)
  have joined3 := tally_join P 788529152 33554432 16777216 822083584 50331648 33547185 16774549 50321734
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans joined2
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [mem_filter] <;> rfl)
  have joined4 := tally_join P 788529152 50331648 16777216 838860800 67108864 50321734 16774272 67096006
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans joined3
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans t4
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1
  refine (congrArg Finset.card ?_).trans joined4
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
