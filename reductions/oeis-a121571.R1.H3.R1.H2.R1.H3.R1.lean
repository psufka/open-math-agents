import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1
open Finset
open scoped Classical

/-- Before two prime exchanges are possible, all eight initial intervals contain this many exceptions. -/
def H1 : Prop :=
  let cutoff (i : ℕ) := ([181873231,200949714,221840112,245280152,269292747,296496046,331312569,365561488] : List ℕ)[i]?.getD 0
  let attainable (k q : ℕ) := ∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = q
  let first (i : ℕ) := ((Finset.range (cutoff i)).filter (fun q => ¬ attainable (52+i) q)).card
  ∑ i ∈ Finset.range 8, first i = 2112605966

/-- Remaining exceptions across four consecutive cardinalities. -/
def H2 : Prop :=
  let cutoff (i : ℕ) := ([181873231,200949714,221840112,245280152,269292747,296496046,331312569,365561488] : List ℕ)[i]?.getD 0
  let width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
  let attainable (k q : ℕ) := ∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = q
  let last (i : ℕ) := ((Finset.range (width i-cutoff i)).filter (fun t => ¬ attainable (52+i) (cutoff i+t))).card
  ∑ i ∈ Finset.range 4, last i = 319292553

/-- Remaining exceptions across four consecutive cardinalities. -/
def H3 : Prop :=
  let cutoff (i : ℕ) := ([181873231,200949714,221840112,245280152,269292747,296496046,331312569,365561488] : List ℕ)[i]?.getD 0
  let width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
  let attainable (k q : ℕ) := ∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = k ∧ (∑ p ∈ s, p^4/240) = q
  let last (i : ℕ) := ((Finset.range (width i-cutoff i)).filter (fun t => ¬ attainable (52+i) (cutoff i+t))).card
  ∑ i ∈ Finset.range 4, last (4+i) = 445546819

private theorem parts (P : ℕ → Prop) [DecidablePred P] (n a : ℕ) (enough : a≤n) :
    ((range n).filter P).card =
    ((range a).filter P).card+((range (n-a)).filter (fun i => P (a+i))).card := by
  simp only [Finset.card_filter]
  conv_lhs => rw [show n=a+(n-a) by omega,Finset.sum_range_add]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H3
  intro width attainable missed
  let cutoff (i : ℕ) := ([181873231,200949714,221840112,245280152,269292747,296496046,331312569,365561488] : List ℕ)[i]?.getD 0
  let first (i : ℕ) := ((Finset.range (cutoff i)).filter (fun q => ¬ attainable (52+i) q)).card
  let last (i : ℕ) := ((Finset.range (width i-cutoff i)).filter (fun t => ¬ attainable (52+i) (cutoff i+t))).card
  have whole (i : ℕ) (hi : i<8) : missed i=first i+last i := by
    apply parts (fun q => ¬ attainable (52+i) q)
    have checked : ∀ j : Fin 8,
        ([181873231,200949714,221840112,245280152,269292747,296496046,331312569,365561488] : List ℕ)[(j:ℕ)]?.getD 0 ≤
        ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[(j:ℕ)]?.getD 0 := by decide +kernel
    exact checked ⟨i,hi⟩
  have one : ∑ i ∈ range 8, first i=2112605966 := h1
  have two : ∑ i ∈ range 4, last i=319292553 := h2
  have three : ∑ i ∈ range 4, last (4+i)=445546819 := h3
  have halves : (∑ i ∈ range 8, last i)=(∑ i ∈ range 4, last i)+(∑ i ∈ range 4, last (4+i)) := sum_range_add last 4 4
  calc
    _ = ∑ i ∈ range 8, (first i+last i) := sum_congr rfl (fun i hi=>whole i (mem_range.mp hi))
    _ = (∑ i ∈ range 8, first i) + ((∑ i ∈ range 4, last i)+(∑ i ∈ range 4, last (4+i))) := by
      rw [sum_add_distrib,halves]
    _ = _ := by rw [one,two,three]

end OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1
