import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 181825143).filter (fun q => 156659319≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=7900

def H2 : Prop := ((range 206990967).filter (fun q => 181825143≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=8934

def H3 : Prop := ((range 232156791).filter (fun q => 206990967≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=4638

def H4 : Prop := ((range 260055827).filter (fun q => 232156791≤q ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=399

section Proof
private theorem join (A B C D T : Finset ℕ) (F : ℕ → Prop)
    (start a b c d : ℕ) (sa : start≤a) (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (ma : ∀ q, q∈A ↔ start≤q ∧ q<a ∧ F q)
    (mb : ∀ q, q∈B ↔ a≤q ∧ q<b ∧ F q)
    (mc : ∀ q, q∈C ↔ b≤q ∧ q<c ∧ F q)
    (md : ∀ q, q∈D ↔ c≤q ∧ q<d ∧ F q)
    (mt : ∀ q, q∈T ↔ start≤q ∧ q<d ∧ F q) :
    T.card = A.card+B.card+C.card+D.card := by
  have mAB (q : ℕ) : q∈A ∪ B ↔ start≤q ∧ q<b ∧ F q := by
    rw [mem_union,ma,mb]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
  have mABC (q : ℕ) : q∈(A ∪ B) ∪ C ↔ start≤q ∧ q<c ∧ F q := by
    rw [mem_union,mAB,mc]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
  have all : T = ((A ∪ B) ∪ C) ∪ D := by
    ext q
    rw [mem_union,mABC,md,mt]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
  have dAB : Disjoint A B := disjoint_left.mpr (by
    intro q h k
    have lo := ((ma q).mp h).2.1
    have hi := ((mb q).mp k).1
    omega)
  have dABC : Disjoint (A ∪ B) C := disjoint_left.mpr (by
    intro q h k
    have lo := ((mAB q).mp h).2.1
    have hi := ((mc q).mp k).1
    omega)
  have dABCD : Disjoint ((A ∪ B) ∪ C) D := disjoint_left.mpr (by
    intro q h k
    have lo := ((mABC q).mp h).2.1
    have hi := ((md q).mp k).1
    omega)
  rw [all,card_union_of_disjoint dABCD,card_union_of_disjoint dABC,card_union_of_disjoint dAB]

private theorem filtered_mem (F : ℕ → Prop) (a b q : ℕ)
    (decidable : DecidablePred (fun q => a≤q ∧ F q)) :
    q ∈ @Finset.filter ℕ (fun q => a≤q ∧ F q) decidable (range b) ↔ a≤q ∧ q<b ∧ F q := by
  simp only [mem_filter,mem_range]
  tauto

private theorem close_counts {A B C D T : Finset ℕ} {a b c d n : ℕ}
    (sum : T.card=A.card+B.card+C.card+D.card)
    (ha : A.card=a) (hb : B.card=b) (hc : C.card=c) (hd : D.card=d)
    (total : a+b+c+d=n) : T.card=n := by
  rw [sum,ha,hb,hc,hd,total]


set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4
  exact close_counts (join _ _ _ _ _ (fun q => (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67)) 156659319 181825143 206990967 232156791 260055827
    (by decide) (by decide) (by decide) (by decide)
    (fun q => filtered_mem (fun q => (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67)) 156659319 181825143 q inferInstance)
    (fun q => filtered_mem (fun q => (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67)) 181825143 206990967 q inferInstance)
    (fun q => filtered_mem (fun q => (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67)) 206990967 232156791 q inferInstance)
    (fun q => filtered_mem (fun q => (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67)) 232156791 260055827 q inferInstance)
    (fun q => filtered_mem (fun q => (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67)) 156659319 260055827 q inferInstance)) h1 h2 h3 h4 (by decide)
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
