import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)), 140121294 ≤ q → q < 146468356 → ¬ OMA.S_oeis_a121571.Rep (240*q+66)

def H2 : Prop := ∀ q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)), 146468356 ≤ q → q < 152954186 → ¬ OMA.S_oeis_a121571.Rep (240*q+66)

def H3 : Prop := ∀ q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)), 152954186 ≤ q → q < 158488039 → ¬ OMA.S_oeis_a121571.Rep (240*q+66)

def H4 : Prop := ∀ q ∈ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)), 158488039 ≤ q → q < 165000000 → ¬ OMA.S_oeis_a121571.Rep (240*q+66)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 seen sub good
  have no : ∀ q, q ∉ seen := by
    intro q hq
    obtain ⟨lo,hi,hit⟩ := good q hq
    by_cases b1 : q < 146468356
    · exact h1 q (sub hq) lo b1 hit
    by_cases b2 : q < 152954186
    · exact h2 q (sub hq) (by omega) b2 hit
    by_cases b3 : q < 158488039
    · exact h3 q (sub hq) (by omega) b3 hit
    exact h4 q (sub hq) (by omega) hi hit
  have empty : seen = ∅ := by
    ext q
    simp [no q]
  simp [empty]

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
