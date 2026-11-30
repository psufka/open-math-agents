import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 58720256).filter (fun q => 0≤q ∧ 240*q+150 ≤ 340250525752 ∧ 0 < 240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=53435639

def H2 : Prop := ((range 125829120).filter (fun q => 58720256≤q ∧ 240*q+150 ≤ 340250525752 ∧ 0 < 240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=60360878

def H3 : Prop := ((range 192937984).filter (fun q => 125829120≤q ∧ 240*q+150 ≤ 340250525752 ∧ 0 < 240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=59808749

def H4 : Prop := ((range 319670158).filter (fun q => 192937984≤q ∧ 240*q+150 ≤ 340250525752 ∧ 0 < 240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=74250403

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
    (u : ((range 58720256).filter (fun q => 0≤q ∧ F q)).card=53435639)
    (v : ((range 125829120).filter (fun q => 58720256≤q ∧ F q)).card=60360878)
    (w : ((range 192937984).filter (fun q => 125829120≤q ∧ F q)).card=59808749)
    (x : ((range 319670158).filter (fun q => 192937984≤q ∧ F q)).card=74250403) :
    ((range 319670158).filter F).card=247855669 := by
  simp only [Nat.zero_le,true_and] at u
  have e1 := filter_cut F 58720256 125829120 (by decide)
  have e2 := filter_cut F 125829120 192937984 (by decide)
  have e3 := filter_cut F 192937984 319670158 (by decide)
  rw [u,v] at e1
  rw [e1,w] at e2
  rw [e2,x] at e3
  exact e3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro u v w x
  exact combine (fun q => 240*q+150 ≤ 340250525752 ∧ 0 < 240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150)) u v w x
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1
