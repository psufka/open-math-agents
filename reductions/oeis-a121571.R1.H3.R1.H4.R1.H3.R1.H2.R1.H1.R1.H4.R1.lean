import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (33554432+q)))).card=8321025

def H2 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (41943040+q)))).card=8322207

section Proof
private theorem pair (P : ℕ → Prop) (a n u v total : ℕ)
    (left : ((range n).filter (fun q => ¬P (a+q))).card=u)
    (right : ((range n).filter (fun q => ¬P ((a+n)+q))).card=v)
    (sum : u+v=total) :
    ((range (n+n)).filter (fun q => ¬P (a+q))).card=total := by
  simp only [Finset.card_filter] at left right ⊢
  rw [Finset.sum_range_add,left]
  have last : (∑ q ∈ range n, (if ¬P (a+(n+q)) then 1 else 0 : ℕ))=v := by
    simpa only [Nat.add_assoc] using right
  rw [last]
  exact sum

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro first second
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 332).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  have total := pair P 33554432 8388608 8321025 8322207 16643232
    (by
      unfold H1 at first
      refine (congrArg Finset.card ?_).trans first
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    (by
      unfold H2 at second
      refine (congrArg Finset.card ?_).trans second
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
    rfl
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4
  refine (congrArg Finset.card ?_).trans total
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
