import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 41943040).filter (fun q => 0≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=32059

def H2 : Prop := ((range 83886080).filter (fun q => 41943040≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=17121

def H3 : Prop := ((range 125829120).filter (fun q => 83886080≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=14687

def H4 : Prop := ((range 156659319).filter (fun q => 125829120≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=10291

section Proof
private theorem cut (F : ℕ → Prop) (a b : ℕ) (ab : a≤b) :
    ((range b).filter F).card = ((range a).filter F).card +
      ((range b).filter (fun q => a≤q ∧ F q)).card := by
  classical
  let lo := (range a).filter F
  let hi := (range b).filter (fun q => a≤q ∧ F q)
  have joined : lo ∪ hi = (range b).filter F := by
    apply Finset.ext
    intro q
    simp only [lo,hi,mem_union,mem_filter,mem_range]
    by_cases active : F q
    · simp only [active,and_true]
      omega
    · simp [active]
  have sep : Disjoint lo hi := by
    apply disjoint_left.mpr
    intro q hl hh
    have lhs := mem_range.mp (mem_filter.mp hl).1
    have rhs := (mem_filter.mp hh).2.1
    omega
  exact (congrArg card joined).symm.trans (card_union_of_disjoint sep)

private theorem combine (F : ℕ → Prop)
    (a : ((range 41943040).filter (fun q => 0≤q ∧ F q)).card=32059)
    (b : ((range 83886080).filter (fun q => 41943040≤q ∧ F q)).card=17121)
    (c : ((range 125829120).filter (fun q => 83886080≤q ∧ F q)).card=14687)
    (d : ((range 156659319).filter (fun q => 125829120≤q ∧ F q)).card=10291) :
    ((range 156659319).filter F).card=74158 := by
  simp only [Nat.zero_le,true_and] at a
  have t1 := cut F 41943040 83886080 (by decide)
  have t2 := cut F 83886080 125829120 (by decide)
  have t3 := cut F 125829120 156659319 (by decide)
  rw [a,b] at t1
  rw [t1,c] at t2
  rw [t2,d] at t3
  exact t3

private theorem restrict (F : ℕ → Prop) (a b : ℕ) (bounds : a≤b) :
    ((range b).filter (fun q => q<a ∧ F q)).card = ((range a).filter F).card := by
  classical
  apply congrArg Finset.card
  apply Finset.ext
  intro q
  simp only [mem_filter,mem_range]
  constructor
  · exact fun x => ⟨x.2.1,x.2.2⟩
  · exact fun x => ⟨lt_of_lt_of_le x.1 bounds,x.1,x.2⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro a b c d
  let F (q : ℕ) := (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67)
  exact (restrict F 156659319 260055827 (by decide)).trans (combine F a b c d)

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
