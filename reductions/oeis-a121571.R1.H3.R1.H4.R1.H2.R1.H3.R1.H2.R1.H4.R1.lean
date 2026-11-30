import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∃ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image
    (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) ∧ seen.card = 53 ∧
    (∀ q ∈ seen, 140121294 ≤ q ∧ q < 211410080 ∧ OMA.S_oeis_a121571.Rep (240*q+66))

def H2 : Prop :=
  ∃ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image
    (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) ∧ seen.card = 52 ∧
    (∀ q ∈ seen, 211410080 ≤ q ∧ q < 219995528 ∧ OMA.S_oeis_a121571.Rep (240*q+66))

def H3 : Prop :=
  ∃ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image
    (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) ∧ seen.card = 53 ∧
    (∀ q ∈ seen, 219995528 ≤ q ∧ q < 231160197 ∧ OMA.S_oeis_a121571.Rep (240*q+66))

def H4 : Prop :=
  ∃ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image
    (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) ∧ seen.card = 52 ∧
    (∀ q ∈ seen, 231160197 ≤ q ∧ q < 236760139 ∧ OMA.S_oeis_a121571.Rep (240*q+66))

section Proof

private theorem combine (C : Finset ℕ) (P : ℕ → Prop) (a b c n m : ℕ)
    (ab : a ≤ b) (bc : b ≤ c)
    (left : ∃ s : Finset ℕ, s ⊆ C ∧ s.card = n ∧ (∀ q ∈ s, a ≤ q ∧ q < b ∧ P q))
    (right : ∃ s : Finset ℕ, s ⊆ C ∧ s.card = m ∧ (∀ q ∈ s, b ≤ q ∧ q < c ∧ P q)) :
    ∃ s : Finset ℕ, s ⊆ C ∧ s.card = n+m ∧ (∀ q ∈ s, a ≤ q ∧ q < c ∧ P q) := by
  obtain ⟨s, sC, sn, ss⟩ := left
  obtain ⟨t, tC, tm, tt⟩ := right
  have separated : Disjoint s t := disjoint_left.mpr (by
    intro q h k
    have qSmall := (ss q h).2.1
    have qLarge := (tt q k).1
    omega)
  refine ⟨s ∪ t, ?_, ?_, ?_⟩
  · intro q h
    rcases mem_union.mp h with h | h
    · exact sC h
    · exact tC h
  · rw [card_union_of_disjoint separated, sn, tm]
  · intro q h
    rcases mem_union.mp h with h | h
    · obtain ⟨low,high,hit⟩ := ss q h
      exact ⟨low, by omega, hit⟩
    · obtain ⟨low,high,hit⟩ := tt q h
      exact ⟨by omega,high,hit⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro first second third fourth
  let C : Finset ℕ := (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image
    (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139))
  let P (q : ℕ) : Prop := OMA.S_oeis_a121571.Rep (240*q+66)
  have left := combine C P 140121294 211410080 219995528 53 52 (by decide) (by decide) first second
  have right := combine C P 219995528 231160197 236760139 53 52 (by decide) (by decide) third fourth
  obtain ⟨seen, sub, count, holds⟩ :=
    combine C P 140121294 219995528 236760139 (53+52) (53+52) (by decide) (by decide) left right
  exact ⟨seen, sub, count, fun q h => (holds q h).2.2⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
