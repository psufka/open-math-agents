import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
open Finset

def H1 : Prop := ∀ q : ℕ, 140121294 ≤ q → q < 146468356 →
  OMA.S_oeis_a121571.Rep (240*q+66) → q ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ)

def H2 : Prop := ∀ q ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ), q ∉ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139))

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro classify exclude q member lo hi rep
  exact exclude q (classify q lo hi rep) member

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
