import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

private theorem split (P : ℕ → Prop) (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    ((Ico a c).filter P).card = ((Ico a b).filter P).card + ((Ico b c).filter P).card := by
  have d : Disjoint ((Ico a b).filter P) ((Ico b c).filter P) := by
    apply disjoint_left.mpr
    intro q l r
    have below := (mem_Ico.mp (mem_filter.mp l).1).2
    have above := (mem_Ico.mp (mem_filter.mp r).1).1
    omega
  have sets : (Ico a c).filter P = (Ico a b).filter P ∪ (Ico b c).filter P := by
    ext q
    simp only [mem_filter,mem_Ico,mem_union]
    constructor
    · rintro ⟨⟨lo,hi⟩,keep⟩
      by_cases left : q < b
      · exact Or.inl ⟨⟨lo,left⟩,keep⟩
      · exact Or.inr ⟨⟨by omega,hi⟩,keep⟩
    · rintro (⟨⟨lo,hi⟩,keep⟩ | ⟨⟨lo,hi⟩,keep⟩)
      · exact ⟨⟨lo,by omega⟩,keep⟩
      · exact ⟨⟨by omega,hi⟩,keep⟩
  rw [sets,Finset.card_union_of_disjoint d]

def H1 : Prop := ((Ico 677617265 820223601).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 142292787

def H2 : Prop := ((Ico 820223601 979607153).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 71006870

def H3 : Prop := ∃ E : Finset ℕ, E.card = 9 ∧ ∀ q, q ∈ E ↔ 677617265 ≤ q ∧ q < 979607153 ∧ Rep (240*q+82) ∧ ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)

def H4 : Prop := ∀ q, 979607153 ≤ q → q < 1072227193 → Rep (240*q+82)

private theorem high_imp (q : ℕ) (h : (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)) : Rep (240*q+82) := by
  obtain ⟨s, sub, _, total⟩ := h
  have noTwo : 2 ∉ s := by
    intro hit
    have enough := (mem_filter.mp (sub hit)).2.1
    omega
  change ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime) ∧ 240*q+82 = ∑ p ∈ t, p^4
  refine ⟨insert 2 s,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | rest
    · decide
    · exact (mem_filter.mp (sub rest)).2.2
  · rw [sum_insert noTwo]
    omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro b1 b2 fix tail
  let H (q : ℕ) : Prop := ∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4
  let R (q : ℕ) : Prop := Rep (240*q+82)
  let X := (Ico 677617265 979607153).filter (fun q => ¬H q)
  let Y := (Ico 677617265 979607153).filter (fun q => ¬R q)
  obtain ⟨E, eCard, eMem⟩ := fix
  have sizeX : X.card = 213299657 := by
    change ((Ico 677617265 820223601).filter (fun q => ¬H q)).card = 142292787 at b1
    change ((Ico 820223601 979607153).filter (fun q => ¬H q)).card = 71006870 at b2
    exact (split (fun q => ¬H q) 677617265 820223601 979607153 (by decide) (by decide)).trans
      (by rw [b1,b2])
  have united : Y ∪ E = X := by
    ext q
    simp only [Y,X,mem_union,mem_filter,mem_Ico,eMem q]
    have incl : H q → R q := high_imp q
    tauto
  have disj : Disjoint Y E := by
    apply disjoint_left.mpr
    intro q y e
    exact (mem_filter.mp y).2 ((eMem q).mp e).2.2.1
  have totals := Finset.card_union_of_disjoint disj
  rw [united,sizeX,eCard] at totals
  have yCard : Y.card = 213299648 := by omega
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3
  refine (congrArg Finset.card (show _ = Y from ?_)).trans yCard
  ext q
  simp only [Y,mem_filter,mem_range,mem_Ico]
  constructor
  · rintro ⟨hi,lo,miss⟩
    have early : q < 979607153 := by
      by_contra! late
      exact miss (tail q late hi)
    exact ⟨⟨lo,early⟩,miss⟩
  · rintro ⟨⟨lo,hi⟩,miss⟩
    exact ⟨by omega,lo,miss⟩

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
