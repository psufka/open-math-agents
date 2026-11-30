import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((Ico 878943857 887332465).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 5502762

def H2 : Prop := ((Ico 887332465 895721073).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 4542659

def H3 : Prop := ((Ico 895721073 904109681).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 3477132

def H4 : Prop := ((Ico 904109681 912498289).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 2403137

section Proof

private theorem combine (P : ℕ → Prop) (a b c : ℕ) (ab : a≤b) (bc : b≤c)
    (L R T : Finset ℕ)
    (left : ∀ q, q∈L ↔ (a≤q ∧ q<b) ∧ P q)
    (right : ∀ q, q∈R ↔ (b≤q ∧ q<c) ∧ P q)
    (target : ∀ q, q∈T ↔ (a≤q ∧ q<c) ∧ P q) :
    T.card=L.card+R.card := by
  have sep : Disjoint L R := by
    apply disjoint_left.mpr
    intro q hl hr
    have lo := ((right q).mp hr).1.1
    have hi := ((left q).mp hl).1.2
    omega
  have sets : T=L∪R := by
    apply Finset.ext
    intro q
    rw [target, mem_union, left, right]
    constructor
    · rintro ⟨⟨lo,hi⟩,hit⟩
      by_cases smaller : q<b
      · exact Or.inl ⟨⟨lo,smaller⟩,hit⟩
      · exact Or.inr ⟨⟨Nat.le_of_not_gt smaller,hi⟩,hit⟩
    · rintro (⟨⟨lo,hi⟩,hit⟩ | ⟨⟨lo,hi⟩,hit⟩)
      · exact ⟨⟨lo,hi.trans_le bc⟩,hit⟩
      · exact ⟨⟨ab.trans lo,hi⟩,hit⟩
  rw [sets,Finset.card_union_of_disjoint sep]


private theorem united (P : ℕ → Prop) (a b c : ℕ) (ab : a≤b) (bc : b≤c)
    (L R : Finset ℕ)
    (left : ∀ q, q∈L ↔ (a≤q ∧ q<b) ∧ P q)
    (right : ∀ q, q∈R ↔ (b≤q ∧ q<c) ∧ P q) :
    (∀ q, q∈L∪R ↔ (a≤q ∧ q<c) ∧ P q) ∧ Disjoint L R := by
  constructor
  · intro q
    rw [mem_union,left,right]
    constructor
    · rintro (⟨⟨lo,hi⟩,hit⟩ | ⟨⟨lo,hi⟩,hit⟩)
      · exact ⟨⟨lo,hi.trans_le bc⟩,hit⟩
      · exact ⟨⟨ab.trans lo,hi⟩,hit⟩
    · rintro ⟨⟨lo,hi⟩,hit⟩
      by_cases earlier : q<b
      · exact Or.inl ⟨⟨lo,earlier⟩,hit⟩
      · exact Or.inr ⟨⟨Nat.le_of_not_gt earlier,hi⟩,hit⟩
  · apply disjoint_left.mpr
    intro q hl hr
    have lo := ((right q).mp hr).1.1
    have hi := ((left q).mp hl).1.2
    omega

private theorem close (P : ℕ → Prop) (p0 p1 p2 p3 p4 n1 n2 n3 n4 n : ℕ)
    (ord1 : p0≤p1) (ord2 : p1≤p2) (ord3 : p2≤p3) (ord4 : p3≤p4)
    (S1 S2 S3 S4 T : Finset ℕ)
    (card1 : S1.card=n1) (card2 : S2.card=n2) (card3 : S3.card=n3) (card4 : S4.card=n4)
    (total : n1+n2+n3+n4=n)
    (in1 : ∀ q, q∈S1 ↔ (p0≤q ∧ q<p1) ∧ P q)
    (in2 : ∀ q, q∈S2 ↔ (p1≤q ∧ q<p2) ∧ P q)
    (in3 : ∀ q, q∈S3 ↔ (p2≤q ∧ q<p3) ∧ P q)
    (in4 : ∀ q, q∈S4 ↔ (p3≤q ∧ q<p4) ∧ P q)
    (out : ∀ q, q∈T ↔ (p0≤q ∧ q<p4) ∧ P q) : T.card=n := by
  have joined2 := united P p0 p1 p2 ord1 ord2 S1 S2 in1 in2
  have joined3 := united P p0 p2 p3 (ord1.trans ord2) ord3 (S1 ∪ S2) S3 joined2.1 in3
  have exactCount := combine P p0 p3 p4 ((ord1.trans ord2).trans ord3) ord4 ((S1 ∪ S2) ∪ S3) S4 T joined3.1 in4 out
  rw [Finset.card_union_of_disjoint joined3.2] at exactCount
  rw [Finset.card_union_of_disjoint joined2.2] at exactCount
  rw [card1,card2,card3,card4,total] at exactCount
  exact exactCount

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2
  refine close (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)) 878943857 887332465 895721073 904109681 912498289 5502762 4542659 3477132 2403137 15925690
    (by decide) (by decide) (by decide) (by decide) _ _ _ _ _
    h1 h2 h3 h4 (by decide) ?_ ?_ ?_ ?_ ?_
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
