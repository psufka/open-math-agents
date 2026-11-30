import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<50331648, OMA.S_oeis_a121571.Rep (240*q+149) ↔ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q

def H2 : Prop := ((range 16777216).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (0+q)))).card=16600084

def H3 : Prop := ((range 16777216).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (16777216+q)))).card=16616525

def H4 : Prop := ((range 16777216).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (33554432+q)))).card=16643232

section Proof
private theorem windows (P F : ℕ → Prop) (n u v w total : ℕ)
    (matchPoint : ∀ q<n+n+n, F q ↔ ¬ P q)
    (first : ((range n).filter (fun q => ¬ P (0+q))).card=u)
    (second : ((range n).filter (fun q => ¬ P (n+q))).card=v)
    (third : ((range n).filter (fun q => ¬ P ((n+n)+q))).card=w)
    (sum : u+v+w=total) :
    ((range (n+n+n)).filter F).card=total := by
  simp only [Finset.card_filter, Nat.zero_add] at first second third ⊢
  have same : (∑ q ∈ range (n+n+n), (if F q then 1 else 0 : ℕ)) =
      ∑ q ∈ range (n+n+n), (if ¬P q then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro q hq
    simp only [matchPoint q (mem_range.mp hq)]
  rw [same, Finset.sum_range_add, Finset.sum_range_add, first, second, third]
  exact sum

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro classify first second third
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  let F (q : ℕ) : Prop :=
    240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149)
  have total := windows P F 16777216 16600084 16616525 16643232 49859841
    (by
      intro q h
      have under : 240*q+149 ≤ 340250525752 := by omega
      have positive : 0 < 240*q+149 := by omega
      change (240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149)) ↔ _
      simp only [under,positive,true_and]
      exact not_congr (classify q h))
    (by
      unfold H2 at first
      refine (congrArg Finset.card ?_).trans first
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    (by
      unfold H3 at second
      refine (congrArg Finset.card ?_).trans second
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    (by
      unfold H4 at third
      refine (congrArg Finset.card ?_).trans third
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    rfl
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1
  refine (congrArg Finset.card ?_).trans total
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter,Nat.zero_le,true_and] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
