import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

/-- The two rows have the same normalized representation problem in the counting window. -/
def H1 : Prop :=
  (∀ q < 15976560, Rep (240*q+89) ↔ (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q)) ∧
  (∀ q < 15976562, Rep (240*q+153) ↔ 2 ≤ q ∧ (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = (q-2)))

/-- The only enumeration of missing quotient sums needed by the reduction. -/
def H2 : Prop :=
  ((range 15976560).filter (fun q => ¬ (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q))).card = 749106

/-- Eight-prime coverage using the central range of the quotient table. -/
def H3 : Prop :=
  ∀ q, 15976560 ≤ q → q ≤ 220000000 → (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q)

/-- Eight-prime coverage after the central range. -/
def H4 : Prop :=
  ∀ q, 220000000 < q → q ≤ 1417710523 → (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q)

section Proof

private theorem prime_scale {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*(p^4/240)+1 := by
  have div (d : ℕ) (n1 : 1<d) (n2 : d<7) : p%d ≠ 0 := by
    intro h
    have h' := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 := div 2 (by decide) (by decide)
  have h3 := div 3 (by decide) (by decide)
  have h5 := div 5 (by decide) (by decide)
  have tbl : ∀ u ∈ range 240, u%2≠0 → u%3≠0 → u%5≠0 → u^4%240=1 := by decide +kernel
  have t := tbl (p%240) (mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega) (by omega)
  rw [← Nat.pow_mod] at t
  omega

private theorem rep_add (q e : ℕ) (eight : (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q)) (ep : e.Prime) (small : e < 7) :
    Rep (240*q+8+e^4) := by
  obtain ⟨s,primes,size,weights⟩ := eight
  have sum : (∑ p ∈ s, p^4) = 240*q+8 := by
    calc
      _ = ∑ p ∈ s, (240*(p^4/240)+1) :=
        Finset.sum_congr rfl fun p hp => prime_scale (primes p hp).1 (primes p hp).2
      _ = 240*q+8 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, weights]
        simp [size]
  have fresh : e ∉ s := fun h => (Nat.not_le_of_gt small) (primes e h).2
  refine ⟨insert e s, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ep
    · exact (primes p hp).1
  · rw [Finset.sum_insert fresh, sum]
    omega

private theorem rep89 (q : ℕ) (eight : (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q)) : Rep (240*q+89) := by
  have h := rep_add q 3 eight (by decide) (by decide)
  convert h using 1 <;> norm_num <;> omega

private theorem rep153 (q : ℕ) (eight : (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q)) : Rep (240*(q+2)+153) := by
  have h := rep_add q 5 eight (by decide) (by decide)
  convert h using 1 <;> norm_num <;> omega

private theorem normalized_row (bound residue n : ℕ) (P : ℕ → Prop)
    (positive : 0 < residue)
    (fits : ∀ q < n, 240*q+residue ≤ bound)
    (low : ∀ q < n, Rep (240*q+residue) ↔ P q)
    (tail : ∀ q, n ≤ q → 240*q+residue ≤ bound → Rep (240*q+residue)) :
    ((range (bound/240+1)).filter (fun q =>
      240*q+residue ≤ bound ∧ 0 < 240*q+residue ∧ ¬ Rep (240*q+residue))).card =
    ((range n).filter (fun q => ¬ P q)).card := by
  apply congrArg Finset.card
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, upper, _, missing⟩
    have small : q < n := by
      by_contra outside
      exact missing (tail q (by omega) upper)
    exact ⟨small, fun h => missing ((low q small).mpr h)⟩
  · rintro ⟨small, missing⟩
    have upper := fits q small
    exact ⟨by omega, upper, by omega, fun h => missing ((low q small).mp h)⟩

private theorem shift_two (P Q : ℕ → Prop) (n : ℕ)
    (shape : ∀ q, Q q ↔ 2 ≤ q ∧ P (q-2)) :
    ((range (n+2)).filter (fun q => ¬ Q q)).card =
      2+((range n).filter (fun q => ¬ P q)).card := by
  simp only [Finset.card_filter]
  rw [Nat.add_comm n 2, Finset.sum_range_add]
  have first : (∑ q ∈ range 2, (if ¬ Q q then 1 else 0 : ℕ)) = 2 := by
    calc
      _ = ∑ q ∈ range 2, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro q hq
        have small := mem_range.mp hq
        simp [shape q, show ¬ 2 ≤ q by omega]
      _ = 2 := by simp
  rw [first]
  apply congrArg (fun x : ℕ => 2+x)
  apply Finset.sum_congr rfl
  intro q _
  have lower : 2 ≤ 2+q := by omega
  have shift : 2+q-2=q := by omega
  simp [shape (2+q),lower,shift]

private theorem normalized_shifted_row (bound residue n expected : ℕ) (P Q : ℕ → Prop)
    (positive : 0 < residue)
    (fits : ∀ q < n+2, 240*q+residue ≤ bound)
    (low : ∀ q < n+2, Rep (240*q+residue) ↔ Q q)
    (tail : ∀ q, n+2 ≤ q → 240*q+residue ≤ bound → Rep (240*q+residue))
    (shape : ∀ q, Q q ↔ 2 ≤ q ∧ P (q-2))
    (tally : ((range n).filter (fun q => ¬ P q)).card = expected) :
    ((range (bound/240+1)).filter (fun q =>
      240*q+residue ≤ bound ∧ 0 < 240*q+residue ∧ ¬ Rep (240*q+residue))).card = 2+expected :=
  (normalized_row bound residue (n+2) Q positive fits low tail).trans
    ((shift_two P Q n shape).trans (congrArg (fun x : ℕ => 2+x) tally))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H4 := by
  intro low count central late
  let P (q : ℕ) : Prop :=
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
      (∑ p ∈ s, p^4/240) = q
  have covered (q : ℕ) (lo : 15976560 ≤ q) (hi : q ≤ 1417710523) : P q := by
    by_cases small : q ≤ 220000000
    · exact central q lo small
    · exact late q (by omega) hi
  have fits89 : ∀ q < 15976560, 240*q+89 ≤ 340250525752 := by
    intro q small
    omega
  have fits153 : ∀ q < 15976560+2, 240*q+153 ≤ 340250525752 := by
    intro q small
    omega
  have tail89 (q : ℕ) (lo : 15976560 ≤ q) (hi : 240*q+89 ≤ 340250525752) :
      Rep (240*q+89) :=
    rep89 q (covered q lo (by omega))
  have tail153 (q : ℕ) (lo : 15976560+2 ≤ q) (hi : 240*q+153 ≤ 340250525752) :
      Rep (240*q+153) := by
    have restored : q-2+2=q := by omega
    simpa only [restored] using rep153 (q-2) (covered (q-2) (by omega) (by omega))
  have row89 := normalized_row 340250525752 89 15976560 P
    (by decide) fits89 low.1 tail89
  have tally : ((range 15976560).filter (fun q => ¬ P q)).card = 749106 := count
  have row153 := normalized_shifted_row 340250525752 153 15976560 749106 P
    (fun q => 2 ≤ q ∧ P (q-2)) (by decide) fits153 low.2 tail153 (fun _ => Iff.rfl) tally
  exact ⟨row89.trans tally, row153⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1
