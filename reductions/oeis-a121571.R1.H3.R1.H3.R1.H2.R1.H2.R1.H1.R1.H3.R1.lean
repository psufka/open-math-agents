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

private theorem count_upper (H R : ℕ → Prop) (a b c d u v w n : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (sum : u + v = n + w)
    (incl : ∀ q, H q → R q)
    (left : ((Ico a b).filter (fun q => ¬ H q)).card = u)
    (right : ((Ico b c).filter (fun q => ¬ H q)).card = v)
    (fix : ∃ E : Finset ℕ, E.card = w ∧ ∀ q, q ∈ E ↔ a ≤ q ∧ q < c ∧ R q ∧ ¬ H q)
    (tail : ∀ q, c ≤ q → q < d → R q) :
    ((range d).filter (fun q => a ≤ q ∧ ¬ R q)).card = n := by
  obtain ⟨E, eCard, eMem⟩ := fix
  let X := (Ico a c).filter (fun q => ¬ H q)
  let Y := (Ico a c).filter (fun q => ¬ R q)
  have sizeX : X.card = u + v :=
    (split (fun q => ¬ H q) a b c ab bc).trans (congrArg₂ Nat.add left right)
  have united : Y ∪ E = X := by
    ext q
    simp only [Y, X, mem_union, mem_filter, mem_Ico, eMem q]
    constructor
    · rintro (⟨bounds, miss⟩ | ⟨ha, hc, _, miss⟩)
      · exact ⟨bounds, fun hit => miss (incl q hit)⟩
      · exact ⟨⟨ha, hc⟩, miss⟩
    · rintro ⟨⟨ha, hc⟩, miss⟩
      by_cases hit : R q
      · exact Or.inr ⟨ha, hc, hit, miss⟩
      · exact Or.inl ⟨⟨ha, hc⟩, hit⟩
  have disj : Disjoint Y E := by
    apply disjoint_left.mpr
    intro q y e
    exact (mem_filter.mp y).2 ((eMem q).mp e).2.2.1
  have totals : Y.card + E.card = (Y ∪ E).card :=
    (Finset.card_union_of_disjoint disj).symm
  have yCard : Y.card = n := Nat.add_right_cancel
    ((congrArg (fun z : ℕ => Y.card + z) eCard.symm).trans
      (totals.trans ((congrArg Finset.card united).trans (sizeX.trans sum))))
  have full : (range d).filter (fun q => a ≤ q ∧ ¬ R q) = Y := by
    ext q
    simp only [Y, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hi, lo, miss⟩
      exact ⟨⟨lo, lt_of_not_ge fun late => miss (tail q late hi)⟩, miss⟩
    · rintro ⟨⟨lo, hi⟩, miss⟩
      exact ⟨lt_of_lt_of_le hi cd, lo, miss⟩
  exact (congrArg Finset.card full).trans yCard

def H1 : Prop := ((Ico 677617265 820223601).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 142292787

def H2 : Prop := ((Ico 820223601 979607153).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 71006870

def H3 : Prop := ∃ E : Finset ℕ, E.card = 9 ∧ ∀ q, q ∈ E ↔ 677617265 ≤ q ∧ q < 979607153 ∧ Rep (240*q+82) ∧ ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)

def H4 : Prop := ∀ q, 979607153 ≤ q → q < 1072227193 → Rep (240*q+82)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro left right fix tail
  exact count_upper
    (fun q => (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))
    (fun q => Rep (240*q+82))
    677617265 820223601 979607153 1072227193 142292787 71006870 9 213299648
    (by decide) (by decide) (by decide) rfl high_imp left right fix tail

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
