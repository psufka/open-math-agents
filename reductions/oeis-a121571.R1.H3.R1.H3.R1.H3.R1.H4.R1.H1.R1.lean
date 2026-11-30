import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

/-- Count the initial seven-prime missing values. -/
def H1 : Prop := ((range 385875968).filter (fun q => ¬ Rep (240*q+88))).card = 3034155

/-- Count the late gaps in the rest of the seven-prime counting window. -/
def H2 : Prop :=
  ((range 330430326).filter (fun q => ¬ Rep (240*(385875968+q)+88))).card = 31

private theorem partition (P : ℕ → Prop) (a b n : ℕ) (size : n = a+b) :
    ((range n).filter (fun q => ¬ P q)).card =
      ((range a).filter (fun q => ¬ P q)).card +
      ((range b).filter (fun q => ¬ P (a+q))).card := by
  simp only [Finset.card_filter]
  rw [size, Finset.sum_range_add]

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro early late
  exact (partition (fun q => Rep (240*q+88)) 385875968 330430326 716306294 (by decide)).trans
    (congrArg₂ (fun a b : ℕ => a+b) early late)

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
