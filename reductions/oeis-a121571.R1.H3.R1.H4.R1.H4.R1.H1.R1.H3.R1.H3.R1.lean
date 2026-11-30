import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<184549376, OMA.S_oeis_a121571.Rep (240*(q)+151) ↔ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (q))

def H2 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (167772160+q)))).card=2084365

def H3 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (176160768+q)))).card=2141173

section Proof

private theorem two_pages (P F : ℕ → Prop) (a n u v answer : ℕ)
    (classification : ∀ q, a ≤ q → q < a+(n+n) → (F q ↔ ¬ P q))
    (first : ((range n).filter (fun q => ¬ P (a+q))).card = u)
    (second : ((range n).filter (fun q => ¬ P ((a+n)+q))).card = v)
    (total : u+v=answer) :
    ((range (a+(n+n))).filter (fun q => a ≤ q ∧ F q)).card=answer := by
  simp only [Finset.card_filter] at first second ⊢
  rw [Finset.sum_range_add]
  have zero : (∑ q ∈ range a, (if a ≤ q ∧ F q then 1 else 0 : ℕ)) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    have out : ¬ a ≤ q := Nat.not_le_of_lt (mem_range.mp hq)
    simp [out]
  rw [zero, Nat.zero_add]
  have shift :
      (∑ q ∈ range (n+n), (if a ≤ a+q ∧ F (a+q) then 1 else 0 : ℕ)) =
      ∑ q ∈ range (n+n), (if ¬ P (a+q) then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro q hq
    have lower : a ≤ a+q := by omega
    have upper : a+q < a+(n+n) := by
      have inside := mem_range.mp hq
      omega
    simp only [lower, true_and, classification _ lower upper]
  rw [shift, Finset.sum_range_add, first]
  have next :
      (∑ q ∈ range n, (if ¬ P (a+(n+q)) then 1 else 0 : ℕ)) = v := by
    simpa only [Nat.add_assoc] using second
  rw [next]
  exact total

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro classify lo hi
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  let F (q : ℕ) : Prop :=
    240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151)
  have total := two_pages P F 167772160 8388608 2084365 2141173 4225538
    (by
      intro q lower upper
      have under : 240*q+151 ≤ 340250525752 := by omega
      have positive : 0 < 240*q+151 := by omega
      change (240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151)) ↔ _
      simp only [under, positive, true_and]
      exact not_congr (classify q upper))
    (by
      unfold H2 at lo
      refine (congrArg Finset.card ?_).trans lo
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter] <;> rfl)
    (by
      unfold H3 at hi
      refine (congrArg Finset.card ?_).trans hi
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter] <;> rfl)
    rfl
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3
  refine (congrArg Finset.card ?_).trans total
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
