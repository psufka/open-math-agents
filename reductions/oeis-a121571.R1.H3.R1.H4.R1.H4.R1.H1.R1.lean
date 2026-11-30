import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 67108864).filter (fun q => 0≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=31631304

def H2 : Prop := ((range 134217728).filter (fun q => 67108864≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=21894346

def H3 : Prop := ((range 209715200).filter (fun q => 134217728≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=19388537

def H4 : Prop := ((range 349593503).filter (fun q => 209715200≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=20168743

section Proof
private theorem filter_cut (F : ℕ → Prop) (a b : ℕ) (ab : a≤b) :
    ((range b).filter F).card = ((range a).filter F).card +
      ((range b).filter (fun q => a≤q ∧ F q)).card := by
  classical
  have join : (range a).filter F ∪ (range b).filter (fun q => a≤q ∧ F q) =
      (range b).filter F := by
    ext q
    simp only [mem_union,mem_filter,mem_range]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
  have sep : Disjoint ((range a).filter F) ((range b).filter (fun q => a≤q ∧ F q)) := by
    apply disjoint_left.mpr
    intro q l r
    have lo := mem_range.mp (mem_filter.mp l).1
    have hi := (mem_filter.mp r).2.1
    omega
  exact (congrArg card join).symm.trans (card_union_of_disjoint sep)

private theorem combine (F : ℕ → Prop)
    (u : ((range 67108864).filter (fun q => 0≤q ∧ F q)).card=31631304)
    (v : ((range 134217728).filter (fun q => 67108864≤q ∧ F q)).card=21894346)
    (w : ((range 209715200).filter (fun q => 134217728≤q ∧ F q)).card=19388537)
    (x : ((range 349593503).filter (fun q => 209715200≤q ∧ F q)).card=20168743) :
    ((range 349593503).filter F).card=93082930 := by
  simp only [Nat.zero_le,true_and] at u
  have e1 := filter_cut F 67108864 134217728 (by decide)
  have e2 := filter_cut F 134217728 209715200 (by decide)
  have e3 := filter_cut F 209715200 349593503 (by decide)
  rw [u,v] at e1
  rw [e1,w] at e2
  rw [e2,x] at e3
  exact e3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro u v w x
  exact combine (fun q => 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151)) u v w x
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1
