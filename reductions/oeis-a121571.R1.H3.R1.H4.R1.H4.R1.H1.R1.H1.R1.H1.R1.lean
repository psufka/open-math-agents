import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<16777216, OMA.S_oeis_a121571.Rep (240*(q)+151) ↔ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (q))

def H2 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (0+q)))).card=5738346

def H3 : Prop := ((range 8388608).filter (fun q => ¬ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (8388608+q)))).card=4689445

section Proof

private theorem two_pages (P : ℕ → Prop) (n a b : ℕ)
    (first : ((range n).filter (fun q => ¬ P (0+q))).card=a)
    (second : ((range n).filter (fun q => ¬ P (n+q))).card=b) :
    ((range (n+n)).filter (fun q => ¬ P q)).card=a+b := by
  simp only [Finset.card_filter,zero_add] at first second ⊢
  rw [Finset.sum_range_add,first,second]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro classify lo hi
  let P (q : ℕ) : Prop := ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 252).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (q))
  have lo' : ((range 8388608).filter (fun q => ¬P (0+q))).card=5738346 := by
    unfold H2 at lo
    refine (congrArg Finset.card ?_).trans lo
    ext q
    simp only [Finset.mem_filter] <;> rfl
  have hi' : ((range 8388608).filter (fun q => ¬P (8388608+q))).card=4689445 := by
    unfold H3 at hi
    refine (congrArg Finset.card ?_).trans hi
    ext q
    simp only [Finset.mem_filter] <;> rfl
  have total : ((range 16777216).filter (fun q => ¬ P q)).card=10427791 :=
    two_pages P 8388608 5738346 4689445 lo' hi'
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1
  refine (congrArg Finset.card ?_).trans total
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases h : q<16777216
  · have under : 240*q+151 ≤ 340250525752 := by omega
    have positive : 0 < 240*q+151 := by omega
    simp only [h, Nat.zero_le, under, positive, true_and]
    exact not_congr (classify q h)
  · simp only [h,false_and]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
