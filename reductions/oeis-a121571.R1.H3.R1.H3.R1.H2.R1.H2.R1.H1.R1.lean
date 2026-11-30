import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

private theorem joinFilters
    (P Q R : ℕ → Prop) (dp dt : DecidablePred P)
    (dQ : DecidablePred Q) (dR : DecidablePred R)
    (a b c u v w result : ℕ) (ab : a ≤ b) (bc : b ≤ c)
    (qShape : ∀ q, Q q ↔ a ≤ q ∧ P q)
    (rShape : ∀ q, R q ↔ b ≤ q ∧ P q)
    (low : (@Finset.filter ℕ P dp (range a)).card = u)
    (first : (@Finset.filter ℕ Q dQ (range b)).card = v)
    (upper : (@Finset.filter ℕ R dR (range c)).card = w)
    (sum : u+v+w=result) :
    (@Finset.filter ℕ P dt (range c)).card = result := by
  let A := @Finset.filter ℕ P dp (range a)
  let B := @Finset.filter ℕ Q dQ (range b)
  let C := @Finset.filter ℕ R dR (range c)
  let T := @Finset.filter ℕ P dt (range c)
  have ma (q : ℕ) : q ∈ A ↔ q < a ∧ P q := by
    simp only [A,mem_filter,mem_range]
  have mb (q : ℕ) : q ∈ B ↔ q < b ∧ a ≤ q ∧ P q := by
    simp only [B,mem_filter,mem_range,qShape q]
  have mc (q : ℕ) : q ∈ C ↔ q < c ∧ b ≤ q ∧ P q := by
    simp only [C,mem_filter,mem_range,rShape q]
  have mt (q : ℕ) : q ∈ T ↔ q < c ∧ P q := by
    simp only [T,mem_filter,mem_range]
  have abSep : Disjoint A B := by
    apply disjoint_left.mpr
    intro q l r
    have := (ma q).mp l
    have := (mb q).mp r
    omega
  have abcSep : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro q l r
    have rr := (mc q).mp r
    rcases mem_union.mp l with h | h
    · have := (ma q).mp h; omega
    · have := (mb q).mp h; omega
  have sets : T = (A ∪ B) ∪ C := by
    ext q
    rw [mt q,mem_union,mem_union,ma q,mb q,mc q]
    constructor
    · rintro ⟨hi,hp⟩
      by_cases little : q < a
      · exact Or.inl (Or.inl ⟨little,hp⟩)
      by_cases middle : q < b
      · exact Or.inl (Or.inr ⟨middle,by omega,hp⟩)
      · exact Or.inr ⟨hi,by omega,hp⟩
    · rintro ((⟨before,hp⟩ | ⟨before,_,hp⟩) | ⟨before,_,hp⟩) <;>
        exact ⟨by omega,hp⟩
  change T.card = result
  rw [sets,card_union_of_disjoint abcSep,card_union_of_disjoint abSep,
      show A.card = u from low, show B.card = v from first, show C.card = w from upper]
  exact sum

def H1 : Prop := ((range 669228657).filter (fun q => ¬ Rep (240*q+82))).card = 669228545

def H2 : Prop :=
  ((range 677617265).filter (fun q => 669228657 ≤ q ∧ ¬ Rep (240*q+82))).card = 8388604

def H3 : Prop :=
  ((range 1072227193).filter (fun q => 677617265 ≤ q ∧ ¬ Rep (240*q+82))).card = 213299648

set_option maxRecDepth 4000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro low first upper
  unfold H1 at low
  unfold H2 at first
  unfold H3 at upper
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  exact joinFilters (fun q => ¬ Rep (240*q+82))
    (fun q => 669228657 ≤ q ∧ ¬ Rep (240*q+82))
    (fun q => 677617265 ≤ q ∧ ¬ Rep (240*q+82))
    _ _ _ 669228657 677617265 1072227193 669228545 8388604 213299648 890916797
    (by decide) (by decide) (fun _ => Iff.rfl) (fun _ => Iff.rfl) low first upper (by decide)

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
