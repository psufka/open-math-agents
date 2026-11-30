import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
open Finset

def H1 : Prop := ∀ q : ℕ, q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) → 165000000 ≤ q → q < 170498768 → OMA.S_oeis_a121571.Rep (240*q+66) → q = 178650587

def H2 : Prop := ∀ q : ℕ, q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) → 170498768 ≤ q → q < 181741333 → OMA.S_oeis_a121571.Rep (240*q+66) → q = 178650587

def H3 : Prop := ∀ q : ℕ, q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) → 181741333 ≤ q → q < 187522472 → OMA.S_oeis_a121571.Rep (240*q+66) → q = 178650587

def H4 : Prop := ∀ q : ℕ, q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) → 187522472 ≤ q → q < 190000000 → OMA.S_oeis_a121571.Rep (240*q+66) → q = 178650587

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro a b c d seen sub good
  have bound : seen ⊆ ({178650587} : Finset ℕ) := by
    intro q h
    obtain ⟨lo,hi,yes⟩ := good q h
    apply Finset.mem_singleton.mpr
    by_cases first : q < 170498768
    · exact a q (sub h) lo first yes
    by_cases second : q < 181741333
    · exact b q (sub h) (by omega) second yes
    by_cases third : q < 187522472
    · exact c q (sub h) (by omega) third yes
    exact d q (sub h) (by omega) hi yes
  simpa using Finset.card_le_card bound

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
