import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

private theorem exception_iff {P Q A B : Prop} (r : P ↔ Q ∨ A ∨ B)
    (hit : A → Q) (miss : B → ¬Q) : (P ∧ ¬Q) ↔ B := by
  constructor
  · rintro ⟨reach,notQ⟩
    rcases r.mp reach with a|a|b
    · exact (notQ a).elim
    · exact (notQ (hit a)).elim
    · exact b
  · intro b
    exact ⟨r.mpr (Or.inr (Or.inr b)),miss b⟩

def H1 : Prop := ∀ q, 677617265 ≤ q → q < 979607153 → (Rep (240*q+82) ↔ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4) ∨ q ∈ ([949950439,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613] : List ℕ))

def H2 : Prop := ∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*949950439+66 = ∑ p ∈ s, p^4

def H3 : Prop := ∀ q ∈ ([703429984,712250315,730139562,757602647,785833279,795416501] : List ℕ), ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)

def H4 : Prop := ∀ q ∈ ([854769496,875272801,906716613] : List ℕ), ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro classify present early late
  let E : Finset ℕ := ([703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613] : List ℕ).toFinset
  have inBand : ∀ q ∈ E, 677617265 ≤ q ∧ q < 979607153 := by decide +kernel
  refine ⟨E, by decide +kernel, ?_⟩
  intro q
  constructor
  · intro hit
    have ⟨lo,hi⟩ := inBand q hit
    have asList : q ∈ ([703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613] : List ℕ) := List.mem_toFinset.mp hit
    have miss : ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4) := by
      have halves : q ∈ ([703429984,712250315,730139562,757602647,785833279,795416501] : List ℕ) ∨ q ∈ ([854769496,875272801,906716613] : List ℕ) := by
        rw [← List.mem_append]
        exact asList
      exact halves.elim (early q) (late q)
    have rep := (classify q lo hi).mpr (Or.inr (List.mem_cons.mpr (Or.inr asList)))
    exact ⟨lo,hi,rep,miss⟩
  · rintro ⟨lo,hi,rep,miss⟩
    apply List.mem_toFinset.mpr
    have expanded : Rep (240*q+82) ↔ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4) ∨ q = 949950439 ∨ q ∈ ([703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613] : List ℕ) := by
      simpa only [List.mem_cons] using (classify q lo hi)
    have knownPositive : (q = 949950439) → (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4) := by
      intro eq
      subst q
      exact present
    have knownAbsent : q ∈ ([703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613] : List ℕ) → ¬ (∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*q+66 = ∑ p ∈ s, p^4) := by
      intro mem
      have halves : q ∈ ([703429984,712250315,730139562,757602647,785833279,795416501] : List ℕ) ∨ q ∈ ([854769496,875272801,906716613] : List ℕ) := by
        rw [← List.mem_append]
        exact mem
      exact halves.elim (early q) (late q)
    exact (exception_iff expanded knownPositive knownAbsent).mp ⟨rep,miss⟩

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
