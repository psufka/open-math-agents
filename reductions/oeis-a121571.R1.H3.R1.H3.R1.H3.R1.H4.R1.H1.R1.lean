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

section Proof

private theorem typed_partition
    (P Q R : ℕ → Prop) (dP : DecidablePred P) (dQ : DecidablePred Q) (dR : DecidablePred R)
    (a b n x y answer : ℕ) (size : n=a+b)
    (leftPoint : ∀ q, P q ↔ R q) (rightPoint : ∀ q, Q q ↔ R (a+q))
    (left : (@Finset.filter ℕ P dP (range a)).card=x)
    (right : (@Finset.filter ℕ Q dQ (range b)).card=y)
    (total : x+y=answer) :
    (@Finset.filter ℕ R dR (range n)).card=answer := by
  have leftSum : (∑ q ∈ range a, @ite ℕ (R q) (dR q) 1 0) =
      ∑ q ∈ range a, @ite ℕ (P q) (dP q) 1 0 := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hit : R q
    · simp only [if_pos hit, if_pos ((leftPoint q).mpr hit)]
    · have miss : ¬ P q := fun yes => hit ((leftPoint q).mp yes)
      simp only [if_neg hit, if_neg miss]
  have rightSum : (∑ q ∈ range b, @ite ℕ (R (a+q)) (dR (a+q)) 1 0) =
      ∑ q ∈ range b, @ite ℕ (Q q) (dQ q) 1 0 := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hit : R (a+q)
    · simp only [if_pos hit, if_pos ((rightPoint q).mpr hit)]
    · have miss : ¬ Q q := fun yes => hit ((rightPoint q).mp yes)
      simp only [if_neg hit, if_neg miss]
  simp only [Finset.card_filter] at left right ⊢
  rw [size,Finset.sum_range_add,leftSum,rightSum,left,right]
  exact total

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro early late
  let P (q : ℕ) : Prop := ¬ Rep (240*q+88)
  let Q (q : ℕ) : Prop := ¬ Rep (240*(385875968+q)+88)
  let dP : DecidablePred P := fun q => Classical.propDecidable (P q)
  let dQ : DecidablePred Q := fun q => Classical.propDecidable (Q q)
  unfold H1 at early
  unfold H2 at late
  have first : (@Finset.filter ℕ P dP (range 385875968)).card=3034155 := by
    refine (congrArg Finset.card ?_).trans early
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter, P]
  have second : (@Finset.filter ℕ Q dQ (range 330430326)).card=31 := by
    refine (congrArg Finset.card ?_).trans late
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter, Q]
  have count := typed_partition P Q P dP dQ dP
    385875968 330430326 716306294 3034155 31 3034186
    (by decide) (fun _ => Iff.rfl) (fun _ => Iff.rfl) first second (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1
  refine (congrArg Finset.card ?_).trans count
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter, P]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
