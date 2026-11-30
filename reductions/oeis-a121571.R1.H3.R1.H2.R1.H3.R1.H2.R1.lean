import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range (285062583-181873231)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 52 ∧ (∑ p ∈ s, p^4/240) = (181873231+t)))).card = 69226064

def H2 : Prop := ((Finset.range (319670158-200949714)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 53 ∧ (∑ p ∈ s, p^4/240) = (200949714+t)))).card = 76020248

def H3 : Prop := ((Finset.range (349593503-221840112)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 54 ∧ (∑ p ∈ s, p^4/240) = (221840112+t)))).card = 83363227

def H4 : Prop := ((Finset.range (388418762-245280152)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 55 ∧ (∑ p ∈ s, p^4/240) = (245280152+t)))).card = 90683014

private theorem four_counts (F : ℕ → ℕ → ℕ → ℕ)
    (h0 : F 52 181873231 285062583 = 69226064)
    (h1 : F 53 200949714 319670158 = 76020248)
    (h2 : F 54 221840112 349593503 = 83363227)
    (h3 : F 55 245280152 388418762 = 90683014) :
    (∑ j ∈ Finset.range 4, F (52+j)
      (([181873231,200949714,221840112,245280152,269292747,296496046,331312569,365561488] : List ℕ)[j]?.getD 0) (([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[j]?.getD 0)) = 319292553 := by
  calc
    _ = F 52 181873231 285062583 + F 53 200949714 319670158 + F 54 221840112 349593503 + F 55 245280152 388418762 := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] <;> rfl
    _ = _ := by rw [h0,h1,h2,h3]

set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 h4
  let F (k a n : ℕ) := ((Finset.range (n-a)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = (a+t)))).card
  exact four_counts F h1 h2 h3 h4

end OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1_H2_R1
