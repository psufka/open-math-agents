import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace R84OrderedTriples
open Finset
private def value (cost : ℕ → ℕ) (i j k : ℕ) := cost i + cost j + cost k
private theorem tripleSum (cost : ℕ → ℕ) (i j k : ℕ) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (∑ p ∈ ({i,j,k} : Finset ℕ), cost p) = value cost i j k := by
  have fresh : i ∉ ({j,k} : Finset ℕ) := by simp [ij,ik]
  rw [Finset.sum_insert fresh,Finset.sum_pair jk]
  unfold value
  omega

private theorem triple (cost : ℕ → ℕ) (q : ℕ) :
    (∃ s : Finset ℕ, s ⊆ range 132 ∧ s.card = 3 ∧ (∑ i ∈ s, cost i) = q) ↔ ∃ i j k, i<j ∧ j<k ∧ k<132 ∧ value cost i j k=q := by
  constructor
  · rintro ⟨s,sub,card,total⟩
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp card
    have il := mem_range.mp (sub (by simp : i∈({i,j,k}:Finset ℕ)))
    have jl := mem_range.mp (sub (by simp : j∈({i,j,k}:Finset ℕ)))
    have kl := mem_range.mp (sub (by simp : k∈({i,j,k}:Finset ℕ)))
    rw [tripleSum cost i j k ij ik jk] at total
    unfold value at total
    by_cases l : i<j
    · by_cases r : j<k
      · exact ⟨i,j,k,l,r,kl,total⟩
      · by_cases mid : i<k
        · exact ⟨i,k,j,mid,by omega,jl,by unfold value; omega⟩
        · exact ⟨k,i,j,by omega,l,jl,by unfold value; omega⟩
    · by_cases r : i<k
      · exact ⟨j,i,k,by omega,r,kl,by unfold value; omega⟩
      · by_cases mid : j<k
        · exact ⟨j,k,i,mid,by omega,il,by unfold value; omega⟩
        · exact ⟨k,j,i,by omega,by omega,il,by unfold value; omega⟩
  · rintro ⟨i,j,k,ij,jk,inside,total⟩
    have iNe : i≠j := Nat.ne_of_lt ij
    have jNe : j≠k := Nat.ne_of_lt jk
    have kNe : i≠k := Nat.ne_of_lt (ij.trans jk)
    refine ⟨{i,j,k},?_,Finset.card_eq_three.mpr ⟨i,j,k,iNe,kNe,jNe,rfl⟩,?_⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> exact mem_range.mpr (by omega)
    · rw [tripleSum cost _ _ _ iNe kNe jNe,total]


theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := triple
end R84OrderedTriples
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := R84OrderedTriples.result
