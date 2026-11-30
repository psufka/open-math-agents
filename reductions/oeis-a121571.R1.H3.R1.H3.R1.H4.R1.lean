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

private theorem truncate (r n : ℕ) (pos : 0 < r) (fits : ∀ q < n, 240*q+r ≤ 340250525752)
    (tail : ∀ q, n ≤ q → 240*q+r ≤ 340250525752 → Rep (240*q+r)) :
    ((range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))).card = ((range n).filter (fun q => ¬ Rep (240*q+r))).card := by
  apply congrArg Finset.card
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, upper, _, missing⟩
    have hq : q < n := by
      by_contra h
      exact missing (tail q (by omega) upper)
    exact ⟨hq, missing⟩
  · rintro ⟨hq, missing⟩
    have upper := fits q hq
    exact ⟨by omega, upper, by omega, missing⟩

private theorem shift_two (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((range (n+2)).filter (fun q => ¬ (2 ≤ q ∧ P (q-2)))).card =
      2+((range n).filter (fun q => ¬ P q)).card := by
  simp only [Finset.card_filter]
  rw [Nat.add_comm n 2, Finset.sum_range_add]
  have first :
      (∑ q ∈ range 2, (if ¬ (2 ≤ q ∧ P (q-2)) then 1 else 0 : ℕ)) = 2 := by
    calc
      _ = ∑ q ∈ range 2, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro q hq
        have small := mem_range.mp hq
        simp [show ¬ 2 ≤ q by omega]
      _ = 2 := by simp
  rw [first]
  apply congrArg (fun x : ℕ => 2+x)
  apply Finset.sum_congr rfl
  intro q _
  have lower : 2 ≤ 2+q := by omega
  have shift : 2+q-2=q := by omega
  simp [lower,shift]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H4 := by
  classical
  intro low count central late
  have covered (q : ℕ) (lo : 15976560 ≤ q) (hi : q ≤ 1417710523) : (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q) := by
    by_cases h : q ≤ 220000000
    · exact central q lo h
    · exact late q (by omega) hi
  change ((range (340250525752/240+1)).filter (fun q =>
    240*q+89 ≤ 340250525752 ∧ 0 < 240*q+89 ∧ ¬ Rep (240*q+89))).card = 749106 ∧
    ((range (340250525752/240+1)).filter (fun q =>
    240*q+153 ≤ 340250525752 ∧ 0 < 240*q+153 ∧ ¬ Rep (240*q+153))).card = 749108
  constructor
  · rw [truncate 89 15976560 (by decide) (by omega)
      (fun q lo hi => rep89 q (covered q lo (by omega)))]
    calc
      _ = ((range 15976560).filter (fun q => ¬ (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q))).card := by
        apply congrArg Finset.card
        ext q
        simp only [mem_filter, mem_range]
        exact ⟨fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.1 q h).mpr hh)⟩,
          fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.1 q h).mp hh)⟩⟩
      _ = 749106 := count
  · rw [truncate 153 15976562 (by decide) (by omega) ?_]
    · calc
        _ = ((range (15976560+2)).filter (fun q => ¬ (2 ≤ q ∧ (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = (q-2))))).card := by
          apply congrArg Finset.card
          ext q
          simp only [mem_filter, mem_range]
          exact ⟨fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.2 q h).mpr hh)⟩,
            fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.2 q h).mp hh)⟩⟩
        _ = 2 + ((range 15976560).filter (fun q => ¬ (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q))).card := shift_two (fun q => (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q)) _
        _ = 749108 := by rw [count]
    · intro q lo hi
      have eq : q-2+2=q := by omega
      simpa only [eq] using rep153 (q-2) (covered (q-2) (by omega) (by omega))

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1
