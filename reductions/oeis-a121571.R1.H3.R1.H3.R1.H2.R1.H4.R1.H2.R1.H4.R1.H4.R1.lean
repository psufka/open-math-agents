import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 2097152).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1031798784+i))).card=1477317

def H2 : Prop := ((range 2097152).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1033895936+i))).card=1425270

def H3 : Prop := ((range 2097152).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1035993088+i))).card=1381907

def H4 : Prop := ((range 2097152).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84)) (1038090240+i))).card=1332764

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
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro t1 t2 t3 t4
  unfold H1 at t1
  unfold H2 at t2
  unfold H3 at t3
  unfold H4 at t4
  let P : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+84))
  have joined2 := tally_join P 1031798784 2097152 2097152 1033895936 4194304 1477317 1425270 2902587
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans t1
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans t2
      ext q
      simp only [mem_filter] <;> rfl)
  have joined3 := tally_join P 1031798784 4194304 2097152 1035993088 6291456 2902587 1381907 4284494
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans joined2
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans t3
      ext q
      simp only [mem_filter] <;> rfl)
  have joined4 := tally_join P 1031798784 6291456 2097152 1038090240 8388608 4284494 1332764 5617258
    (by decide) (by decide) (by decide)
    (by
      refine (congrArg Finset.card ?_).trans joined3
      ext q
      simp only [mem_filter] <;> rfl)
    (by
      refine (congrArg Finset.card ?_).trans t4
      ext q
      simp only [mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H4
  refine (congrArg Finset.card ?_).trans joined4
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
