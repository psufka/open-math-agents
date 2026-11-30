import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<201326592, (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) q ↔ (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 469).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈([194771073,196653422,197309531,198411256,199067365,199366860,200050191,200706300,200814777,200949714,201124694] : List ℕ)) q

def H2 : Prop := ((range 1833089).filter (fun i => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 469).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (192937984+i))).card = 1605104

def H3 : Prop := ((range 6555519).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 469).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈([194771073,196653422,197309531,198411256,199067365,199366860,200050191,200706300,200814777,200949714,201124694] : List ℕ)) (194771073+i))).card = 5736483

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro classified left right
  unfold H2 at left
  unfold H3 at right
  let Q : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150))
  have first : ((range 1833089).filter (fun i => ¬ Q (192937984+i))).card = 1605104 := by
    refine (congrArg Finset.card ?_).trans left
    ext i
    simp only [mem_filter,mem_range]
    by_cases h : i < 1833089
    · have atPage : 192937984+i < 201326592 := by omega
      have before : ¬ (192937984+i ∈ ([194771073,196653422,197309531,198411256,199067365,199366860,200050191,200706300,200814777,200949714,201124694] : List ℕ)) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      have cls := classified (192937984+i) atPage
      simp only [h,true_and,Q,cls,before,or_false]
    · simp only [h,false_and]
  have last : ((range 6555519).filter (fun i => ¬ Q (194771073+i))).card = 5736483 := by
    refine (congrArg Finset.card ?_).trans right
    ext i
    simp only [mem_filter,mem_range]
    by_cases h : i < 6555519
    · have atPage : 194771073+i < 201326592 := by omega
      simp only [h,true_and,Q,classified (194771073+i) atPage]
    · simp only [h,false_and]
  have joined := tally_join Q 192937984 1833089 6555519 194771073 8388608 1605104 5736483 7341587
    (by decide) (by decide) (by decide) first last
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1
  refine (congrArg Finset.card ?_).trans joined
  ext q
  simp only [mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
