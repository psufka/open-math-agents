import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<209715200, OMA.S_oeis_a121571.Rep (240*(q)+151) ↔ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (q))

def H2 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (184549376+q)))).card=2029668

def H3 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (192937984+q)))).card=1855371

def H4 : Prop := ((range 8388608).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (201326592+q))).card=1865232

section Proof

private theorem three_pages (P F : ℕ → Prop) (a n u v w total : ℕ)
    (point : ∀ q, a≤q → q<a+(n+n+n) → (F q ↔ ¬P q))
    (first : ((range n).filter (fun q => ¬P (a+q))).card=u)
    (second : ((range n).filter (fun q => ¬P ((a+n)+q))).card=v)
    (third : ((range n).filter (fun q => ¬P ((a+(n+n))+q))).card=w)
    (number : u+v+w=total) :
    ((range (a+(n+n+n))).filter (fun q => a≤q ∧ F q)).card=total := by
  simp only [Finset.card_filter] at first second third ⊢
  rw [Finset.sum_range_add]
  have zero : (∑ q ∈ range a, (if a≤q ∧ F q then 1 else 0 : ℕ))=0 := by
    apply Finset.sum_eq_zero
    intro q hq
    have out : ¬ a≤q := Nat.not_le_of_lt (mem_range.mp hq)
    simp [out]
  rw [zero,Nat.zero_add]
  have shift : (∑ q ∈ range (n+n+n), (if a≤a+q ∧ F (a+q) then 1 else 0 : ℕ)) =
      ∑ q ∈ range (n+n+n), (if ¬P (a+q) then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro q hq
    have inside := mem_range.mp hq
    have lo : a≤a+q := by omega
    have hi : a+q<a+(n+n+n) := by omega
    simp only [lo,true_and,point _ lo hi]
  rw [shift,Finset.sum_range_add,Finset.sum_range_add,first]
  simp only [Nat.add_assoc] at second third ⊢
  rw [second, third]
  simpa only [Nat.add_assoc] using number

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro classify x y z
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  let F (q : ℕ) : Prop :=
    240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151)
  have total := three_pages P F 184549376 8388608 2029668 1855371 1865232 5750271
    (by
      intro q lo hi
      have valid : 240*q+151 ≤ 340250525752 := by omega
      have positive : 0 < 240*q+151 := by omega
      change (240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151)) ↔ _
      simp only [valid,positive,true_and]
      exact not_congr (classify q hi))
    (by
      unfold H2 at x
      refine (congrArg Finset.card ?_).trans x
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    (by
      unfold H3 at y
      refine (congrArg Finset.card ?_).trans y
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    (by
      unfold H4 at z
      refine (congrArg Finset.card ?_).trans z
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    rfl
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4
  refine (congrArg Finset.card ?_).trans total
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
