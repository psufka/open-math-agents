import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ∀ q<16777216, Rep (240*q+85) ↔ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q) q

def H2 : Prop := ((range 8388608).filter (fun j => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q) (0+j))).card=8291311

def H3 : Prop := ((range 8388608).filter (fun j => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q) (8388608+j))).card=8308773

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
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro classify left right
  let P : ℕ → Prop := (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q)
  unfold H2 at left
  unfold H3 at right
  have tally := pair P 0 8388608 8291311 8308773 16600084
    (by
      refine (congrArg Finset.card ?_).trans left
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans right
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1
  refine (congrArg Finset.card ?_).trans tally
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter,Finset.mem_range,Nat.zero_add]
  by_cases h : q<16777216
  · simp only [h,true_and]
    exact not_congr (classify q h)
  · simp only [h,false_and]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
