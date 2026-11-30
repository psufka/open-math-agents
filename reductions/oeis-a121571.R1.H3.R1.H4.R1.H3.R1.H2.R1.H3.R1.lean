import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<167772160, OMA.S_oeis_a121571.Rep (240*q+149) ↔ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q

def H2 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (109051904+q))).card=16661293

def H3 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (125829120+q))).card=16662403

def H4 : Prop := ((range 25165824).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (142606336+q))).card=24979280

section Proof
private theorem forward_range (P : ℕ → Prop) (a n b : ℕ) (ends : a+n=b) :
    ((range n).filter (fun i => P (a+i))).card =
      ((range b).filter (fun q => a≤q ∧ P q)).card := by
  let e : ℕ ↪ ℕ := ⟨fun i => a+i, by intro x y h; exact Nat.add_left_cancel h⟩
  have sets : (((range n).filter (fun i => P (a+i))).map e) =
      (range b).filter (fun q => a≤q ∧ P q) := by
    ext q
    constructor
    · intro member
      obtain ⟨i,hi,hq⟩ := Finset.mem_map.mp member
      have bound := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change a+i=q at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hq ▸ (Finset.mem_filter.mp hi).2⟩
    · intro member
      have hi := Finset.mem_range.mp (Finset.mem_filter.mp member).1
      have lo := (Finset.mem_filter.mp member).2.1
      have fit : a+(q-a)=q := by omega
      apply Finset.mem_map.mpr
      refine ⟨q-a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,fit⟩
      rw [fit]
      exact (Finset.mem_filter.mp member).2.2
  exact Finset.card_map.symm.trans (congrArg Finset.card sets)


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro classify x y z
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 448).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  unfold H2 at x
  unfold H3 at y
  unfold H4 at z
  have tally1 := tally_join P 109051904 16777216 16777216 125829120 33554432 16661293 16662403 33323696
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans x
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans y
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have tally2 := tally_join P 109051904 33554432 25165824 142606336 58720256 33323696 24979280 58302976
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans z
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have absolute := (forward_range (fun q => ¬ P q) 109051904 58720256 167772160 (by decide)).symm.trans tally2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3
  refine (congrArg Finset.card ?_).trans absolute
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases inside : 109051904≤q ∧ q<167772160
  · have valid : 240*q+149≤340250525752 := by omega
    have positive : 0<240*q+149 := by omega
    have small := inside.2
    have large := inside.1
    simp only [small,large,valid,positive,true_and]
    exact not_congr (classify q small)
  · by_cases upper : q<167772160
    · have lower : ¬109051904≤q := fun h => inside ⟨h,upper⟩
      simp only [upper,lower,true_and,false_and]
    · simp only [upper,false_and]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
