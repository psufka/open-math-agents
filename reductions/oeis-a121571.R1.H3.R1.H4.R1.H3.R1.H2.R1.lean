import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 50331648).filter (fun q => 0≤q ∧ 240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=49859841

def H2 : Prop := ((range 109051904).filter (fun q => 50331648≤q ∧ 240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=58276050

def H3 : Prop := ((range 167772160).filter (fun q => 109051904≤q ∧ 240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=58302976

def H4 : Prop := ((range 285062583).filter (fun q => 167772160≤q ∧ 240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=82730901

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
    (u : ((range 50331648).filter (fun q => 0≤q ∧ F q)).card=49859841)
    (v : ((range 109051904).filter (fun q => 50331648≤q ∧ F q)).card=58276050)
    (w : ((range 167772160).filter (fun q => 109051904≤q ∧ F q)).card=58302976)
    (x : ((range 285062583).filter (fun q => 167772160≤q ∧ F q)).card=82730901) :
    ((range 285062583).filter F).card=249169768 := by
  simp only [Nat.zero_le,true_and] at u
  have e1 := filter_cut F 50331648 109051904 (by decide)
  have e2 := filter_cut F 109051904 167772160 (by decide)
  have e3 := filter_cut F 167772160 285062583 (by decide)
  rw [u,v] at e1
  rw [e1,w] at e2
  rw [e2,x] at e3
  exact e3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro u v w x
  exact combine (fun q => 240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149)) u v w x
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1
