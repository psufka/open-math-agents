import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

private theorem sum_parts (f : ℕ → ℕ) (a b c n : ℕ) (sizes : n=(a+b)+c) :
    (∑ q ∈ range n, f q) =
      (∑ q ∈ range a, f q)+(∑ q ∈ range b, f (a+q))+(∑ q ∈ range c, f ((a+b)+q)) := by
  rw [sizes,Finset.sum_range_add,Finset.sum_range_add]

/-- The first 17 counting tranches, plus the portion below the least 65-prime sum. -/
def H1 : Prop := ((range 751425296).filter (fun q => ¬ Rep (240*q+81))).card=751173513

/-- The next 18 counting tranches. -/
def H2 : Prop :=
  ((range 150994944).filter (fun q => ¬ Rep (240*(751425296+q)+81))).card=69563012

/-- The final part of the prefix has no exceptions. -/
def H3 : Prop := ∀ q, 902420240 ≤ q → q < 976818672 → Rep (240*q+81)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro first middle last
  let f : ℕ → ℕ := fun q => if ¬ Rep (240*q+81) then 1 else 0
  have one : (∑ q ∈ range 751425296, f q) = 751173513 := by
    change ((range 751425296).filter (fun q => ¬ Rep (240*q+81))).card = _ at first
    rw [Finset.card_filter] at first
    exact first
  have two : (∑ q ∈ range 150994944, f (751425296+q)) = 69563012 := by
    change ((range 150994944).filter (fun q => ¬ Rep (240*(751425296+q)+81))).card = _ at middle
    rw [Finset.card_filter] at middle
    exact middle
  have three : (∑ q ∈ range 74398432, f ((751425296+150994944)+q)) = 0 := by
    apply Finset.sum_eq_zero
    intro q mem
    have sq := Finset.mem_range.mp mem
    have hit := last ((751425296+150994944)+q) (by omega) (by omega)
    simp [f,hit]
  change ((range 976818672).filter (fun q => ¬ Rep (240*q+81))).card = 820736525
  rw [Finset.card_filter]
  have split := sum_parts f 751425296 150994944 74398432 976818672 (by decide)
  rw [one,two,three] at split
  exact split

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
