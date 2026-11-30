import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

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
    (A B T E : Finset ℕ) (left : A.card = u) (right : B.card = v) (fix : E.card = w)
    (ma : ∀ q, q ∈ A ↔ (a ≤ q ∧ q < b) ∧ ¬ H q)
    (mb : ∀ q, q ∈ B ↔ (b ≤ q ∧ q < c) ∧ ¬ H q)
    (mt : ∀ q, q ∈ T ↔ q < d ∧ a ≤ q ∧ ¬ R q)
    (me : ∀ q, q ∈ E ↔ a ≤ q ∧ q < c ∧ R q ∧ ¬ H q)
    (incl : ∀ q, H q → R q) (tail : ∀ q, c ≤ q → q < d → R q) :
    T.card = n := by
  have two (q : ℕ) : q ∈ A ∪ B ↔ a ≤ q ∧ q < c ∧ ¬ H q := by
    rw [mem_union, ma, mb]
    constructor
    · rintro (⟨⟨ha, hb⟩, miss⟩ | ⟨⟨hb, hc⟩, miss⟩)
      · exact ⟨ha, lt_of_lt_of_le hb bc, miss⟩
      · exact ⟨le_trans ab hb, hc, miss⟩
    · rintro ⟨ha, hc, miss⟩
      by_cases hb : q < b
      · exact Or.inl ⟨⟨ha, hb⟩, miss⟩
      · exact Or.inr ⟨⟨le_of_not_gt hb, hc⟩, miss⟩
  have united : A ∪ B = T ∪ E := by
    apply Finset.ext
    intro q
    rw [two, mem_union, mt, me]
    constructor
    · rintro ⟨ha, hc, miss⟩
      by_cases hit : R q
      · exact Or.inr ⟨ha, hc, hit, miss⟩
      · exact Or.inl ⟨lt_of_lt_of_le hc cd, ha, hit⟩
    · rintro (⟨hd, ha, miss⟩ | ⟨ha, hc, _, miss⟩)
      · have hc : q < c := lt_of_not_ge fun late => miss (tail q late hd)
        exact ⟨ha, hc, fun hit => miss (incl q hit)⟩
      · exact ⟨ha, hc, miss⟩
  have disAB : Disjoint A B := disjoint_left.mpr (by
    intro q aMem bMem
    exact (not_lt_of_ge ((mb q).mp bMem).1.1) ((ma q).mp aMem).1.2)
  have disTE : Disjoint T E := disjoint_left.mpr (by
    intro q tMem eMem
    exact ((mt q).mp tMem).2.2 ((me q).mp eMem).2.2.1)
  have tally := congrArg Finset.card united
  rw [card_union_of_disjoint disAB, card_union_of_disjoint disTE, left, right, fix] at tally
  exact Nat.add_right_cancel (tally.symm.trans sum)

def H1 : Prop := ((Ico 677617265 820223601).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 142292787

def H2 : Prop := ((Ico 820223601 979607153).filter (fun q => ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4))).card = 71006870

def H3 : Prop := ∃ E : Finset ℕ, E.card = 9 ∧ ∀ q, q ∈ E ↔ 677617265 ≤ q ∧ q < 979607153 ∧ Rep (240*q+82) ∧ ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)

def H4 : Prop := ∀ q, 979607153 ≤ q → q < 1072227193 → Rep (240*q+82)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro left right fix tail
  unfold H1 at left
  unfold H2 at right
  obtain ⟨E, size, members⟩ := fix
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3
  refine count_upper
    (fun q => (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)) (fun q => Rep (240*q+82))
    677617265 820223601 979607153 1072227193 142292787 71006870 9 213299648
    (by decide) (by decide) (by decide) rfl _ _ _ E left right size
    ?_ ?_ ?_ members high_imp tail
  · intro q
    simp only [mem_filter, mem_Ico]
  · intro q
    simp only [mem_filter, mem_Ico]
  · intro q
    simp only [mem_filter, mem_range]

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
