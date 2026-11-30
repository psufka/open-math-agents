import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range (429052610-269292747)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 56 ∧ (∑ p ∈ s, p^4/240) = (269292747+t)))).card = 100134485

def H2 : Prop := ((Finset.range (471967726-296496046)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 57 ∧ (∑ p ∈ s, p^4/240) = (296496046+t)))).card = 109278497

def H3 : Prop := ((Finset.range (515902763-331312569)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 58 ∧ (∑ p ∈ s, p^4/240) = (331312569+t)))).card = 113876778

def H4 : Prop := ((Finset.range (575740684-365561488)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = 59 ∧ (∑ p ∈ s, p^4/240) = (365561488+t)))).card = 122257059

private theorem four_counts (F : ℕ → ℕ → ℕ → ℕ)
    (h4 : F 56 269292747 429052610 = 100134485)
    (h5 : F 57 296496046 471967726 = 109278497)
    (h6 : F 58 331312569 515902763 = 113876778)
    (h7 : F 59 365561488 575740684 = 122257059) :
    (∑ j ∈ Finset.range 4, F (52+(4+j))
      (([181873231,200949714,221840112,245280152,269292747,296496046,331312569,365561488] : List ℕ)[(4+j)]?.getD 0) (([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[(4+j)]?.getD 0)) = 445546819 := by
  calc
    _ = F 56 269292747 429052610 + F 57 296496046 471967726 + F 58 331312569 515902763 + F 59 365561488 575740684 := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] <;> rfl
    _ = _ := by rw [h4,h5,h6,h7]

set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 h4
  let F (k a n : ℕ) := ((Finset.range (n-a)).filter (fun t => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = (a+t)))).card
  exact four_counts F h1 h2 h3 h4

end OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1_H3_R1
