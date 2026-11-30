import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((Ico 998244352 1015021568).filter (fun q => ¬ Rep (240*q+83))).card = 994446

def H2 : Prop := ((Ico 1015021568 1031798784).filter (fun q => ¬ Rep (240*q+83))).card = 114956

def H3 : Prop := ((Ico 1031798784 1048576000).filter (fun q => ¬ Rep (240*q+83))).card = 3472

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

private theorem close (P : ℕ → Prop) (p0 p1 p2 p3 n1 n2 n3 n : ℕ)
    (ord1 : p0≤p1) (ord2 : p1≤p2) (ord3 : p2≤p3)
    (S1 S2 S3 T : Finset ℕ)
    (card1 : S1.card=n1) (card2 : S2.card=n2) (card3 : S3.card=n3)
    (total : n1+n2+n3=n)
    (in1 : ∀ q, q∈S1 ↔ (p0≤q ∧ q<p1) ∧ P q)
    (in2 : ∀ q, q∈S2 ↔ (p1≤q ∧ q<p2) ∧ P q)
    (in3 : ∀ q, q∈S3 ↔ (p2≤q ∧ q<p3) ∧ P q)
    (out : ∀ q, q∈T ↔ (p0≤q ∧ q<p3) ∧ P q) : T.card=n := by
  have joined2 := united P p0 p1 p2 ord1 ord2 S1 S2 in1 in2
  have exactCount := combine P p0 p2 p3 (ord1.trans ord2) ord3 (S1 ∪ S2) S3 T joined2.1 in3 out
  rw [Finset.card_union_of_disjoint joined2.2] at exactCount
  rw [card1,card2,card3,total] at exactCount
  exact exactCount

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1
  refine close (fun q => ¬ Rep (240*q+83)) 998244352 1015021568 1031798784 1048576000 994446 114956 3472 1112874
    (by decide) (by decide) (by decide) _ _ _ _ h1 h2 h3 (by decide) ?_ ?_ ?_ ?_ 
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]
  · intro q
    simp only [mem_filter,mem_Ico]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
