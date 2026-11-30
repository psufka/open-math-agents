import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((Ico 847249408 855638016).filter (fun q => ¬ Rep (240*q+83))).card = 8371127

def H2 : Prop := ((Ico 855638016 864026624).filter (fun q => ¬ Rep (240*q+83))).card = 8360325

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

private theorem close (P : ℕ → Prop) (p0 p1 p2 n1 n2 n : ℕ)
    (ord1 : p0≤p1) (ord2 : p1≤p2)
    (S1 S2 T : Finset ℕ)
    (card1 : S1.card=n1) (card2 : S2.card=n2)
    (total : n1+n2=n)
    (in1 : ∀ q, q∈S1 ↔ (p0≤q ∧ q<p1) ∧ P q)
    (in2 : ∀ q, q∈S2 ↔ (p1≤q ∧ q<p2) ∧ P q)
    (out : ∀ q, q∈T ↔ (p0≤q ∧ q<p2) ∧ P q) : T.card=n := by
  have exactCount := combine P p0 p1 p2 ord1 ord2 S1 S2 T in1 in2 out
  rw [card1,card2,total] at exactCount
  exact exactCount

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4
  refine close (fun q => ¬ Rep (240*q+83)) 847249408 855638016 864026624 8371127 8360325 16731452
    (by decide) (by decide) _ _ _ h1 h2 (by decide) ?_ ?_ ?_ 
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
