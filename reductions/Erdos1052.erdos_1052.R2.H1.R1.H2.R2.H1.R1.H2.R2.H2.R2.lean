import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! If the simple odd prime factors are exactly 3, 5, 7, 13 and the exponent a of
2 is at least 14, then 11 occurs exactly twice and 61 occurs at least twice.
The class a = 6 modulo 12 is impossible. When a = 2 modulo 4, 19 also occurs
exactly twice and 181 occurs at least twice. The normalized divisor product and
the uniqueness of a supplier for a simple prime give four exponent profiles.
A finite integer certificate and a telescoping tail rule each of them out.
The tail estimate and unique-supplier argument build on Erdos1052H28. -/

namespace FourPrimeNumerics
open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem finite_certificate (k : Fin 4) :
    let E := fun (i : Fin 4) (q : ℕ) =>
    if i = 0 then (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2)
    else if i = 1 then (if q=11 ∨ q=17 then 3 else 2)
    else if i = 2 then (if q=11 ∨ q=23 ∨ q=37 then 3 else 2)
    else (if q=19 ∨ (q^2+1)%5 = 0 then 3 else 2)
    (∑ q ∈ (Finset.Icc 11 1200).filter (fun q => q.Prime ∧ q ≠ 13),
      (100000000 / q^(E k q) + 1)) ≤ 1485046 := by
  let E := fun (i : Fin 4) (q : ℕ) =>
    if i = 0 then (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2)
    else if i = 1 then (if q=11 ∨ q=17 then 3 else 2)
    else if i = 2 then (if q=11 ∨ q=23 ∨ q=37 then 3 else 2)
    else (if q=19 ∨ (q^2+1)%5 = 0 then 3 else 2)
  let f (q : ℕ) (i : Fin 4) :=
    if q.Prime ∧ q ≠ 13 then 100000000 / q^(E i q) + 1 else 0
  have b11 : (∑ q ∈ Finset.Ico 11 61, f q) = ![1347380, 1080716, 1154493, 1185653] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b61 : (∑ q ∈ Finset.Ico 61 111, f q) = ![86293, 177931, 177931, 94632] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b111 : (∑ q ∈ Finset.Ico 111 161, f q) = ![15723, 43313, 43313, 20079] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b161 : (∑ q ∈ Finset.Ico 161 211, f q) = ![11537, 27397, 27397, 11537] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b211 : (∑ q ∈ Finset.Ico 211 261, f q) = ![5607, 16524, 16524, 9248] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b261 : (∑ q ∈ Finset.Ico 261 311, f q) = ![2773, 10237, 10237, 4035] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b311 : (∑ q ∈ Finset.Ico 311 361, f q) = ![2789, 8077, 8077, 3562] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b361 : (∑ q ∈ Finset.Ico 361 411, f q) = ![2587, 5357, 5357, 2587] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b411 : (∑ q ∈ Finset.Ico 411 461, f q) = ![2133, 4213, 4213, 2696] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b461 : (∑ q ∈ Finset.Ico 461 511, f q) = ![1714, 3854, 3854, 2115] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b511 : (∑ q ∈ Finset.Ico 511 561, f q) = ![373, 1735, 1735, 714] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b561 : (∑ q ∈ Finset.Ico 561 611, f q) = ![1177, 2637, 2637, 1177] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b611 : (∑ q ∈ Finset.Ico 611 661, f q) = ![733, 2234, 2234, 993] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b661 : (∑ q ∈ Finset.Ico 661 711, f q) = ![845, 1497, 1497, 845] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b711 : (∑ q ∈ Finset.Ico 711 761, f q) = ![560, 1290, 1290, 560] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b761 : (∑ q ∈ Finset.Ico 761 811, f q) = ![499, 984, 984, 499] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b811 : (∑ q ∈ Finset.Ico 811 861, f q) = ![579, 1297, 1297, 731] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b861 : (∑ q ∈ Finset.Ico 861 911, f q) = ![134, 774, 774, 134] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b911 : (∑ q ∈ Finset.Ico 911 961, f q) = ![360, 806, 806, 472] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b961 : (∑ q ∈ Finset.Ico 961 1011, f q) = ![214, 725, 725, 312] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1011 : (∑ q ∈ Finset.Ico 1011 1061, f q) = ![469, 755, 755, 565] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1061 : (∑ q ∈ Finset.Ico 1061 1111, f q) = ![261, 769, 769, 349] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1111 : (∑ q ∈ Finset.Ico 1111 1161, f q) = ![158, 392, 392, 158] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1161 : (∑ q ∈ Finset.Ico 1161 1201, f q) = ![148, 361, 361, 148] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have total : (∑ q ∈ Finset.Ico 11 1201, f q) = ![1485046, 1393875, 1467652, 1343801] := by
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1161 by decide) (show 1161 ≤ 1201 by decide), b1161]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1111 by decide) (show 1111 ≤ 1161 by decide), b1111]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1061 by decide) (show 1061 ≤ 1111 by decide), b1061]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1011 by decide) (show 1011 ≤ 1061 by decide), b1011]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 961 by decide) (show 961 ≤ 1011 by decide), b961]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 911 by decide) (show 911 ≤ 961 by decide), b911]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 861 by decide) (show 861 ≤ 911 by decide), b861]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 811 by decide) (show 811 ≤ 861 by decide), b811]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 761 by decide) (show 761 ≤ 811 by decide), b761]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 711 by decide) (show 711 ≤ 761 by decide), b711]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 661 by decide) (show 661 ≤ 711 by decide), b661]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 611 by decide) (show 611 ≤ 661 by decide), b611]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 561 by decide) (show 561 ≤ 611 by decide), b561]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 511 by decide) (show 511 ≤ 561 by decide), b511]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 461 by decide) (show 461 ≤ 511 by decide), b461]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 411 by decide) (show 411 ≤ 461 by decide), b411]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 361 by decide) (show 361 ≤ 411 by decide), b361]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 311 by decide) (show 311 ≤ 361 by decide), b311]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 261 by decide) (show 261 ≤ 311 by decide), b261]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 211 by decide) (show 211 ≤ 261 by decide), b211]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 161 by decide) (show 161 ≤ 211 by decide), b161]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 111 by decide) (show 111 ≤ 161 by decide), b111]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 61 by decide) (show 61 ≤ 111 by decide), b61]
    rw [b11]
    funext i
    fin_cases i <;> decide
  have he : Finset.Icc 11 1200 = Finset.Ico 11 1201 := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  change (∑ q ∈ (Finset.Icc 11 1200).filter (fun q => q.Prime ∧ q ≠ 13),
    (100000000 / q^(E k q) + 1)) ≤ 1485046
  rw [he, Finset.sum_filter]
  have hk := congrFun total k
  simp only [Finset.sum_apply] at hk
  change (∑ q ∈ Finset.Ico 11 1201, f q k) ≤ 1485046
  rw [hk]
  fin_cases k <;> decide

end FourPrimeNumerics

namespace FourPrimeBound
open scoped BigOperators

private theorem prod_add_one_mul_sub_sum_le_one {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (1 + f i)) * (1 - ∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum := Finset.sum_nonneg hfs
    have hpositive : 0 ≤ ∏ j ∈ s, (1 + f j) :=
      Finset.prod_nonneg (fun j hj => by linarith [hfs j hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hstep : (1 + f i) * (1 - (f i + ∑ j ∈ s, f j)) ≤ 1 - ∑ j ∈ s, f j := by
      nlinarith [sq_nonneg (f i), mul_nonneg hfi hsum]
    calc
      _ = (∏ j ∈ s, (1 + f j)) * ((1 + f i) * (1 - (f i + ∑ j ∈ s, f j))) := by ring
      _ ≤ (∏ j ∈ s, (1 + f j)) * (1 - ∑ j ∈ s, f j) :=
        mul_le_mul_of_nonneg_left hstep hpositive
      _ ≤ 1 := ih hfs

private theorem odd_upper_single (i : ℕ) :
    (1 : ℚ) / (1201 + 2 * i) ^ 2 ≤
      1 / (2400 + 4 * i) - 1 / (2400 + 4 * (i + 1)) := by
  have h : (0 : ℚ) ≤ i := by positivity
  have h₁ : (0 : ℚ) < 1201 + 2 * (i : ℚ) := by positivity
  have h₂ : (0 : ℚ) < 2400 + 4 * (i : ℚ) := by positivity
  have h₃ : (0 : ℚ) < 2400 + 4 * ((i : ℚ) + 1) := by positivity
  field_simp
  nlinarith

private theorem odd_upper_partial (j : ℕ) :
    (∑ i ∈ Finset.range j, (1 : ℚ) / (1201 + 2 * i) ^ 2) ≤
      (1 : ℚ) / 2400 - 1 / (2400 + 4 * (j : ℚ)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h := odd_upper_single j
    rw [Nat.cast_succ]
    linarith

private theorem odd_tail_sum (S : Finset ℕ)
    (hS : ∀ p ∈ S, 1201 ≤ p ∧ Odd p) :
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) ≤ 1 / 2400 := by
  let f (p : ℕ) := (p - 1201) / 2
  let T := S.image f
  have hp (p : ℕ) (hm : p ∈ S) : p = 1201 + 2 * f p := by
    obtain ⟨hl, k, hk⟩ := hS p hm
    dsimp only [f]
    omega
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    rw [hp a ha, hp b hb, hab]
  have hcomp :
      (∑ i ∈ T, (1 : ℚ) / (1201 + 2 * i) ^ 2) =
        ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hm
    exact congrArg (fun q : ℚ => 1 / q ^ 2) (by exact_mod_cast (hp p hm).symm)
  obtain ⟨j, hT⟩ := Finset.exists_nat_subset_range T
  rw [← hcomp]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT (fun i _ _ => by positivity)).trans ?_
  have hsum := odd_upper_partial j
  have hnonneg : (0 : ℚ) ≤ 1 / (2400 + 4 * j) := by positivity
  linarith

theorem weight_bound (E : ℕ → ℕ) {q : ℕ} (hq : 0 < q) :
    (1 : ℚ) / (q : ℚ)^(E q) ≤ ((100000000 / q^(E q) + 1 : ℕ) : ℚ) / 100000000 := by
  have hd : 0 < q^(E q) := pow_pos hq _
  have h := Nat.mod_lt 100000000 hd
  have hh := Nat.mod_add_div 100000000 (q^(E q))
  have hu : 100000000 ≤ (100000000 / q^(E q) + 1) * q^(E q) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast hu

theorem repeated_sum (S : Finset ℕ) (e E : ℕ → ℕ) (hE : ∀ q, 2 ≤ E q)
    (certificate : ∑ q ∈ ((Finset.Icc 11 1200).filter (fun q : ℕ => q.Prime ∧ q ≠ 13)), (100000000 / q^(E q) + 1) ≤ 1485046)
    (h : ∀ q ∈ S, q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧ E q ≤ e q) :
    (∑ q ∈ S, (1 : ℚ) / (q : ℚ)^e q) ≤ 153 / 10000 := by
  classical
  let small := ((Finset.Icc 11 1200).filter (fun q : ℕ => q.Prime ∧ q ≠ 13))
  let L := S.filter (fun q => q ≤ 1200)
  let H := S.filter (fun q => ¬q ≤ 1200)
  have sub : L ⊆ small := by
    intro q hq
    obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp,hl,hn,_⟩ := h q hqS
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hqL⟩,hp,hn⟩
  have low : (∑ q ∈ L, (1 : ℚ)/(q:ℚ)^e q) ≤ 1485046 / 100000000 := calc
    _ ≤ ∑ q ∈ L, ((100000000 / q^(E q) + 1 : ℕ) : ℚ)/100000000 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hp,_,_,he⟩ := h q (Finset.mem_filter.mp hq).1
      have hpos : 0 < (q : ℚ) := by exact_mod_cast hp.pos
      exact (one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_right₀
        (show (1 : ℚ) ≤ q by exact_mod_cast hp.one_lt.le) he)).trans (weight_bound E hp.pos)
    _ ≤ ∑ q ∈ small, ((100000000 / q^(E q) + 1 : ℕ) : ℚ)/100000000 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (by exact_mod_cast certificate) (by norm_num)
  have tail : (∑ q ∈ H, (1:ℚ)/(q:ℚ)^e q) ≤ 1/2400 := calc
    _ ≤ ∑ q ∈ H, (1:ℚ)/(q:ℚ)^2 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hp,hl,_,he⟩ := h q (Finset.mem_filter.mp hq).1
      have hex := hE q
      have hpos : 0 < (q:ℚ) := by exact_mod_cast hp.pos
      exact one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_right₀
        (show (1:ℚ) ≤ q by exact_mod_cast hp.one_lt.le) (hex.trans he))
    _ ≤ _ := odd_tail_sum H (by
      intro q hq
      obtain ⟨hqS,hql⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp,hl,_,_⟩ := h q hqS
      exact ⟨by omega,hp.odd_of_ne_two (by omega)⟩)
  have hs := Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ 1200)
    (fun q => (1:ℚ)/(q:ℚ)^e q)
  change (∑ q ∈ L, _) + (∑ q ∈ H, _) = _ at hs
  linarith

theorem repeated_product (S : Finset ℕ) (e E : ℕ → ℕ) (hE : ∀ q, 2 ≤ E q)
    (certificate : ∑ q ∈ ((Finset.Icc 11 1200).filter (fun q : ℕ => q.Prime ∧ q ≠ 13)), (100000000 / q^(E q) + 1) ≤ 1485046)
    (h : ∀ q ∈ S, q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧ E q ≤ e q) :
    (∏ q ∈ S, (1 + (1 : ℚ)/(q : ℚ)^e q)) ≤ 10000 / 9847 := by
  have hs := repeated_sum S e E hE certificate h
  have ht := prod_add_one_mul_sub_sum_le_one S (fun q => (1:ℚ)/(q:ℚ)^e q)
    (by intros; positivity)
  have hp : 0 ≤ ∏ q ∈ S, (1 + (1:ℚ)/(q:ℚ)^e q) :=
    Finset.prod_nonneg (by intros; positivity)
  have hb := mul_le_mul_of_nonneg_left
    (show (9847:ℚ)/10000 ≤ 1 - ∑ q ∈ S, (1:ℚ)/(q:ℚ)^e q by linarith) hp
  linarith

end FourPrimeBound

namespace FourPrimeSupport
open scoped BigOperators

private theorem shift_sum {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) (r : ℕ) :
    (∑ p ∈ n.primeFactors, ((1 + p ^ n.factorization p)).factorization r) =
      (2 : ℕ).factorization r + n.factorization r := by
  have h := congrArg (fun m : ℕ => m.factorization r) hbal
  rw [Nat.factorization_prod (fun p _ => by positivity),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide) hn, Finsupp.add_apply] at h
  exact h

private theorem two_suppliers_forbidden {n q p r : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : p ≠ r)
    (hpq : q ∣ (1 + p ^ n.factorization p)) (hrq : q ∣ (1 + r ^ n.factorization r)) : False := by
  have hs := shift_sum hn hbal q
  have hqnd : ¬q ∣ 2 := fun hd => hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  rw [Nat.factorization_eq_zero_of_not_dvd hqnd, hq1, zero_add] at hs
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => ((1 + x ^ n.factorization x)).factorization q)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hs] at hle
  have h₁ := (hq.dvd_iff_one_le_factorization (n := (1 + p ^ n.factorization p))
    (by positivity)).mp hpq
  have h₂ := (hq.dvd_iff_one_le_factorization (n := (1 + r ^ n.factorization r))
    (by positivity)).mp hrq
  omega

private theorem ratio_prod {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n) :
    (∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ (n.factorization p))) = 2 := by
  let P := n.primeFactors
  let e := n.factorization
  have hp0 (p : ℕ) (hp : p ∈ P) : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod_nat : (∏ p ∈ P, p ^ e p) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn
  have hprod : (∏ p ∈ P, (p : ℚ) ^ e p) = n := by exact_mod_cast hprod_nat
  have hb : (∏ p ∈ P, (1 + (p : ℚ) ^ e p)) = 2 * n := by
    change (∏ p ∈ P, (1 + p ^ e p)) = 2 * n at hbal
    exact_mod_cast hbal
  have hrat : (∏ p ∈ P, (1 + (1 : ℚ) / (p : ℚ) ^ (e p))) = 2 := by
    calc
      _ = ∏ p ∈ P, (1 + (p : ℚ) ^ e p) / (p : ℚ) ^ e p := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [add_div, div_self (pow_ne_zero _ (hp0 p hp)), add_comm]
      _ = (2 * (n : ℚ)) / n := by rw [Finset.prod_div_distrib, hb, hprod]
      _ = 2 := by field_simp
  exact hrat

theorem exact_product {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) :
    (1 + (1 : ℚ) / (2 : ℚ) ^ (n.factorization 2)) * (128 / 65) *
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ), (1 + (1 : ℚ) / (p : ℚ) ^ (n.factorization p))) = 2 := by
  let T := n.primeFactors.erase 2
  have hs (q : ℕ) (hq : q ∈ ({3, 5, 7, 13} : Finset ℕ)) : q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 :=
    Finset.mem_filter.mp (hc.symm ▸ hq : q ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)))
  have hsub : ({3, 5, 7, 13} : Finset ℕ) ⊆ T := by
    intro q hq
    exact Finset.mem_erase.mpr ⟨(hs q hq).2.1,(hs q hq).1⟩
  have hcore : (∏ q ∈ ({3, 5, 7, 13} : Finset ℕ), (1 + (1 : ℚ) / (q : ℚ) ^ (n.factorization q))) = 128/65 := calc
    _ = ∏ q ∈ ({3, 5, 7, 13} : Finset ℕ), (1 + (1 : ℚ) / (q : ℚ) ^ 1) :=
      Finset.prod_congr rfl (fun q hq => congrArg (fun z : ℕ => 1 + (1 : ℚ) / (q : ℚ)^z) (hs q hq).2.2)
    _ = _ := by norm_num [Finset.prod_insert]
  have ht := Finset.prod_sdiff hsub (f := fun q : ℕ => (1 + (1 : ℚ) / (q : ℚ) ^ (n.factorization q)))
  rw [hcore, mul_comm] at ht
  have all := ratio_prod hn hbal
  rw [← Finset.mul_prod_erase n.primeFactors _ h2] at all
  rw [mul_assoc, ht]
  exact all

theorem seed_divisors {a : ℕ} (ha : a % 12 = 6) :
    5 ∣ 1+2^a ∧ 13 ∣ 1+2^a := by
  have hh : a = 12*(a/12)+6 := by omega
  have hmod : (2^a)%65 = 64 := by
    conv_lhs => rw [hh, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  constructor <;> omega

theorem base_constraints {n q : ℕ} (hn : n ≠ 0) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ))
    (hq : q ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)) :
    q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧ 2 ≤ n.factorization q := by
  obtain ⟨hqT,hqC⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2,hqP⟩ := Finset.mem_erase.mp hqT
  have hp := Nat.prime_of_mem_primeFactors hqP
  have hp0 := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqP)
  have hq1 : n.factorization q ≠ 1 := by
    intro he
    apply hqC
    rw [← hc]
    exact Finset.mem_filter.mpr ⟨hqP,hq2,he⟩
  have hlo : 11 ≤ q := by
    by_contra! h
    have test : ∀ k ∈ Finset.range 11, Nat.Prime k → k ≠ 2 → k ∈ ({3, 5, 7, 13} : Finset ℕ) := by decide
    exact hqC (test q (Finset.mem_range.mpr h) hp hq2)
  exact ⟨hp,hlo,fun he => hqC (by rw [he]; decide),by omega⟩

theorem repeated_constraints {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) (ha : n.factorization 2 % 12 = 6)
    {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)) :
    q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧
      (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2) ≤ n.factorization q := by
  obtain ⟨hp,hlo,not13,hqrep⟩ := base_constraints hn hc hq
  obtain ⟨hq2,hqP⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
  refine ⟨hp,hlo,not13,?_⟩
  split_ifs with bad
  · by_contra! h
    have he : n.factorization q = 2 := by omega
    have hf {p : ℕ} (hm : p ∈ ({3, 5, 7, 13} : Finset ℕ)) : n.factorization p = 1 :=
      (Finset.mem_filter.mp (hc.symm ▸ hm : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)))).2.2
    obtain ⟨h5,h13⟩ := seed_divisors ha
    rcases bad with b | b
    · have hd : 5 ∣ (1 + q ^ n.factorization q) := by rw [he,add_comm]; exact Nat.dvd_of_mod_eq_zero b
      exact two_suppliers_forbidden hn hbal (by decide : Nat.Prime 5) (by decide)
        (hf (by decide)) h2 hqP hq2.symm h5 hd
    · have hd : 13 ∣ (1 + q ^ n.factorization q) := by rw [he,add_comm]; exact Nat.dvd_of_mod_eq_zero b
      exact two_suppliers_forbidden hn hbal (by decide : Nat.Prime 13) (by decide)
        (hf (by decide)) h2 hqP hq2.symm h13 hd
  · omega


theorem binary_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1+2^a := by
  have hh : a = 4*(a/4)+2 := by omega
  have hmod : (2^a)%5 = 4 := by
    conv_lhs => rw [hh, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

theorem square_constraints {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ))
    {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)) :
    (n.factorization 11 ≠ 2 → n.factorization 17 ≠ 2 →
      (if q=11 ∨ q=17 then 3 else 2) ≤ n.factorization q) ∧
    (n.factorization 11 ≠ 2 → n.factorization 17 = 2 →
      (if q=11 ∨ q=23 ∨ q=37 then 3 else 2) ≤ n.factorization q) ∧
    (n.factorization 2 % 4 = 2 → n.factorization 19 ≠ 2 →
      (if q=19 ∨ (q^2+1)%5=0 then 3 else 2) ≤ n.factorization q) := by
  obtain ⟨hp,hl,_,hrep⟩ := base_constraints hn hc hq
  obtain ⟨hq2,hqP⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
  have hf : n.factorization 5 = 1 :=
    (Finset.mem_filter.mp (hc.symm ▸ (show 5 ∈ ({3, 5, 7, 13} : Finset ℕ) by decide) : 5 ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)))).2.2
  have unique5 {r : ℕ} (hr : r ∈ n.primeFactors) (hne : r ≠ q) (h5 : 5 ∣ (1 + r ^ n.factorization r))
      (hw : (q^2+1)%5=0) : n.factorization q ≠ 2 := by
    intro he
    have hd : 5 ∣ (1 + q ^ n.factorization q) := by
      rw [he,add_comm]; exact Nat.dvd_of_mod_eq_zero hw
    exact two_suppliers_forbidden hn hbal (by decide : Nat.Prime 5) (by decide)
      hf hr hqP hne h5 hd
  refine ⟨?_,?_,?_⟩
  · intro h11 h17
    split_ifs with h
    · rcases h with rfl | rfl <;> omega
    · exact hrep
  · intro h11 h17
    have h17P : 17 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff,h17]; decide
    have h17d : 5 ∣ (1 + 17 ^ n.factorization 17) := by rw [h17]; decide
    split_ifs with h
    · rcases h with rfl | rfl | rfl
      · omega
      · have hh := unique5 h17P (by decide) h17d (by decide)
        omega
      · have hh := unique5 h17P (by decide) h17d (by decide)
        omega
    · exact hrep
  · intro ha h19
    split_ifs with h
    · rcases h with rfl | hw
      · omega
      · have hh := unique5 h2 hq2.symm (binary_five ha) hw
        omega
    · exact hrep

theorem covered_exponents {n p r : ℕ} (hn : n ≠ 0)
    (hbal : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2*n)
    (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) (he : n.factorization p = 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrC : r ∉ ({3, 5, 7, 13} : Finset ℕ)) (hd : r ∣ 1+p^2) :
    2 ≤ n.factorization r := by
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff,he]; decide
  have hrs : r ∣ (1 + p ^ n.factorization p) := by simpa [he] using hd
  have hn2 : r ∣ 2*n := hbal ▸ (hrs.trans
    (Finset.dvd_prod_of_mem (fun q => (1 + q ^ n.factorization q)) hp))
  have hnr := hr.dvd_mul.mp hn2 |>.resolve_left (fun h =>
    hr2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hr.ne_one))
  have hpos := hr.factorization_pos_of_dvd hn hnr
  have h1 : n.factorization r ≠ 1 := by
    intro h
    apply hrC
    rw [← hc]
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hnr,hn⟩,hr2,h⟩
  omega

end FourPrimeSupport

namespace FourPrimeSupport
open scoped BigOperators

/-- The six smallest odd primes contribute separately. Every other odd prime is governed
by the same numerical profile used when 11 and 17 do not occur squared. -/
theorem odd_square_bound (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) :
    (∏ q ∈ T, (1 + (1:ℚ)/(q:ℚ)^2)) ≤ 1219/1000 := by
  let F : Finset ℕ := {3,5,7,11,13,17}
  let R := T \ F
  let E (q : ℕ) := if q=11 ∨ q=17 then 3 else 2
  have he (q : ℕ) : 2 ≤ E q := by unfold E; split <;> decide
  have hr := FourPrimeBound.repeated_product R (fun _ => 2) E he
    (FourPrimeNumerics.finite_certificate 1) (by
      intro q hq
      obtain ⟨hqT,hqF⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hp,h2⟩ := hT q hqT
      have hl : 11 ≤ q := by
        by_contra! h
        have test : ∀ k ∈ Finset.range 11, Nat.Prime k → k ≠ 2 → k ∈ F := by decide
        exact hqF (test q (Finset.mem_range.mpr h) hp h2)
      have hne : q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 17 := by
        unfold F at hqF
        simp only [Finset.mem_insert,Finset.mem_singleton] at hqF
        tauto
      exact ⟨hp,hl,hne.2.1,by simp [E,hne.1,hne.2.2]⟩)
  have hsub : T ⊆ F ∪ R := by
    intro q hq
    by_cases h : q ∈ F
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq,h⟩)
  have dis : Disjoint F R := Finset.disjoint_left.mpr (fun q hq hR => (Finset.mem_sdiff.mp hR).2 hq)
  have hp := Finset.prod_le_prod_of_subset_of_one_le (f := fun q : ℕ => (1 + (1:ℚ)/(q:ℚ)^2))
    hsub (by intros; positivity) (by intros; exact le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_union dis] at hp
  refine hp.trans ?_
  calc
    _ ≤ (∏ q ∈ F, (1 + (1:ℚ)/(q:ℚ)^2)) * (10000/9847) :=
      mul_le_mul_of_nonneg_left hr (Finset.prod_nonneg (by intros; positivity))
    _ ≤ _ := by norm_num [F,Finset.prod_insert]

private theorem sorted_four (S : Finset ℕ) (hS : S.card = 4) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ S = {p₁,p₂,p₃,p₄} := by
  obtain ⟨a, b, c, d, h⟩ := List.length_eq_four.mp (by simpa using hS : S.sort.length = 4)
  have hpair : List.Pairwise (· < ·) [a,b,c,d] := h ▸ S.sortedLT_sort.pairwise
  have hab := (List.pairwise_cons.mp hpair).1 b (by simp)
  have htail := (List.pairwise_cons.mp hpair).2
  have hbc := (List.pairwise_cons.mp htail).1 c (by simp)
  have hcd := (List.pairwise_cons.mp ((List.pairwise_cons.mp htail).2)).1 d (by simp)
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  simpa [h] using (S.sort_toFinset (· ≤ ·)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- A binary exponent of at least 14 and four simple odd prime factors determine all four primes. -/
theorem canonical_of_four {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (ha : 14 ≤ n.factorization 2) (h4 : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))).card = 4) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ) := by
  let singles (m : ℕ) := m.primeFactors.filter (fun q => q ≠ 2 ∧ m.factorization q = 1)
  let ratio (p e : ℕ) : ℚ := 1 + 1/(p:ℚ)^e
  let shift (m p : ℕ) := 1 + p ^ m.factorization p
  let squareRatio (q : ℕ) : ℚ := 1 + 1/(q:ℚ)^2
  let simpleGain (q : ℕ) : ℚ := (1+1/(q:ℚ)) / squareRatio q
  have simpleGain_nonneg (p : ℕ) : 0 ≤ simpleGain p := by
    unfold simpleGain squareRatio
    positivity

  have simpleGain_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
      simpleGain q ≤ simpleGain p := by
    have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
    have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
    have hA : (0 : ℚ) < (p : ℚ)^2 + 1 := by positivity
    have hB : (0 : ℚ) < (q : ℚ)^2 + 1 := by positivity
    have gain (r : ℕ) (hr : 3 ≤ r) : simpleGain r = (r : ℚ) * (r + 1) / ((r : ℚ)^2 + 1) := by
      have hr' : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
      unfold simpleGain squareRatio
      field_simp
    rw [gain p hp, gain q (hp.trans hpq), div_le_div_iff₀ hB hA]
    have hfactor : (0 : ℚ) ≤ (q : ℚ) - p := by linarith
    have hpos : (0 : ℚ) ≤ (p : ℚ) * q - p - q - 1 := by
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 3 by linarith)
        (show (0 : ℚ) ≤ (q : ℚ) - 3 by linarith)]
    nlinarith [mul_nonneg hfactor hpos]


  let P := n.primeFactors
  let S := singles n
  let T := P.erase 2
  let e := n.factorization
  have hrat := ratio_prod hn hbal
  have hsplit : ratio 2 (e 2) * (∏ p ∈ T, ratio p (e p)) = 2 := by
    rw [mul_comm, Finset.prod_erase_mul _ _ h2, hrat]
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne⟩
  have hs : (T.filter (fun p => e p = 1)) = S := by
    ext p
    simp only [T, S, P, e, singles, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hl (p : ℕ) (hp : p ∈ T) :
      ratio p (e p) ≤ squareRatio p * (if e p = 1 then simpleGain p else 1) := by
    split_ifs with he
    · change 1 + (1:ℚ)/(p:ℚ)^(e p) ≤ squareRatio p * ((1+1/(p:ℚ))/squareRatio p)
      rw [he,pow_one,mul_div_cancel₀ _ (by dsimp only [squareRatio]; positivity)]
    · have hpos : 0 < e p := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸
        (Finset.mem_erase.mp hp).2) |> Nat.pos_of_ne_zero
      have h₂ : 2 ≤ e p := by omega
      have hpq : (1 : ℚ) ≤ p := by exact_mod_cast (ht p hp).1.one_lt.le
      unfold ratio squareRatio
      rw [mul_one]
      exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hpq h₂))
  have hupper := Finset.prod_le_prod (s := T)
    (f := fun p => ratio p (e p)) (g := fun p => squareRatio p *
      (if e p = 1 then simpleGain p else 1)) (fun p _ => by unfold ratio; positivity) hl
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, hs] at hupper
  have hS0 : 0 ≤ ∏ p ∈ S, simpleGain p := Finset.prod_nonneg fun p _ => simpleGain_nonneg p
  have hT := odd_square_bound T ht
  have hsum : (∏ p ∈ T, ratio p (e p)) ≤ (1219/1000)*(∏ p ∈ S, simpleGain p) := by
    exact hupper.trans (mul_le_mul_of_nonneg_right hT hS0)
  have hbin : ratio 2 (e 2) ≤ 1 + (1:ℚ)/2^14 := by
    unfold ratio
    exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) ha))
  have hb := mul_le_mul hbin hsum
    (Finset.prod_nonneg (by intro q _; unfold ratio; positivity)) (by norm_num)
  rw [hsplit] at hb
  obtain ⟨p₁,p₂,p₃,p₄,h12,h23,h34,hsort⟩ := sorted_four S h4
  have hP {p : ℕ} (hp : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  have h₁ : p₁ ∈ S := by simp [hsort]
  have h₂ : p₂ ∈ S := by simp [hsort]
  have h₃ : p₃ ∈ S := by simp [hsort]
  have h₄ : p₄ ∈ S := by simp [hsort]
  have d₁ : p₁ ∉ ({p₂,p₃,p₄}:Finset ℕ) := by simp; omega
  have d₂ : p₂ ∉ ({p₃,p₄}:Finset ℕ) := by simp; omega
  have d₃ : p₃ ∉ ({p₄}:Finset ℕ) := by simp; omega
  rw [hsort,Finset.prod_insert d₁,Finset.prod_insert d₂,Finset.prod_insert d₃,
    Finset.prod_singleton] at hb
  have spread {x : ℕ} (hx : x ∈ S) :
      x=3 ∨ x=5 ∨ x=7 ∨ x=11 ∨ x=13 ∨ 17 ≤ x := by
    by_cases high : 17 ≤ x
    · tauto
    have test : ∀ y ∈ Finset.range 17, Nat.Prime y → y ≠ 2 →
      y=3 ∨ y=5 ∨ y=7 ∨ y=11 ∨ y=13 := by decide
    have small := test x (Finset.mem_range.mpr (by omega)) (hP hx).1 (hP hx).2
    tauto
  have a1 := spread h₁
  have a2 := spread h₂
  have a3 := spread h₃
  have a4 := spread h₄
  have last : p₄ < 17 := by
    by_contra! hh
    have g1 := simpleGain_antitone (p := 3) (by decide) (show 3 ≤ p₁ by omega)
    have g2 := simpleGain_antitone (p := 5) (by decide) (show 5 ≤ p₂ by omega)
    have g3 := simpleGain_antitone (p := 7) (by decide) (show 7 ≤ p₃ by omega)
    have g4 := simpleGain_antitone (p := 17) (by decide) hh
    have gu := mul_le_mul g1 (mul_le_mul g2 (mul_le_mul g3 g4
      (simpleGain_nonneg p₄) (simpleGain_nonneg 7))
      (mul_nonneg (simpleGain_nonneg p₃) (simpleGain_nonneg p₄)) (simpleGain_nonneg 5))
      (mul_nonneg (simpleGain_nonneg p₂) (mul_nonneg (simpleGain_nonneg p₃) (simpleGain_nonneg p₄)))
      (simpleGain_nonneg 3)
    have hfinal := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left gu (by norm_num : (0:ℚ) ≤ 1219/1000))
      (by norm_num : (0:ℚ) ≤ 1 + 1/2^14)
    have hf := hb.trans hfinal
    norm_num [simpleGain,squareRatio] at hf
  let C : Finset ℕ := {3,5,7,11,13}
  have inC {x : ℕ} (h : x=3 ∨ x=5 ∨ x=7 ∨ x=11 ∨ x=13 ∨ 17 ≤ x) (hx : x<17) : x ∈ C := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]
    omega
  have verify : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C, a < b → b < c → c < d →
      (2:ℚ) ≤ (1 + 1/2^14)*((1219/1000)*(simpleGain a*(simpleGain b*(simpleGain c*simpleGain d)))) →
      a=3 ∧ b=5 ∧ c=7 ∧ (d=11 ∨ d=13) := by
    dsimp only [C,simpleGain,squareRatio]
    decide +kernel
  obtain ⟨rfl,rfl,rfl,hp4⟩ := verify p₁ (inC a1 (by omega)) p₂ (inC a2 (by omega))
    p₃ (inC a3 (by omega)) p₄ (inC a4 last) h12 h23 h34 hb
  rcases hp4 with rfl | rfl
  · exfalso
    have hs3 := (Finset.mem_filter.mp h₁).2.2
    have hs5 := (Finset.mem_filter.mp h₂).2.2
    have hs11 := (Finset.mem_filter.mp h₄).2.2
    apply two_suppliers_forbidden hn hbal Nat.prime_three (by decide) hs3
      (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₄).1 (by decide)
    · change 3 ∣ 1+5^n.factorization 5
      rw [hs5]; decide
    · change 3 ∣ 1+11^n.factorization 11
      rw [hs11]; decide
  · exact hsort

end FourPrimeSupport

namespace FourPrimeResult
open scoped BigOperators
open FourPrimeSupport

set_option maxRecDepth 4096 in
/-- Three necessary restrictions for the four specified simple odd primes once v₂ reaches 14. -/
theorem restrictions {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) (ha : 14 ≤ n.factorization 2) :
    n.factorization 2 % 12 ≠ 6 ∧ n.factorization 11 = 2 ∧
      2 ≤ n.factorization 61 ∧
      (n.factorization 2 % 4 = 2 → n.factorization 19 = 2 ∧ 2 ≤ n.factorization 181) := by
  let e := n.factorization
  let R := (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)
  let E := fun (i : Fin 4) (q : ℕ) =>
    if i = 0 then (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2)
    else if i = 1 then (if q=11 ∨ q=17 then 3 else 2)
    else if i = 2 then (if q=11 ∨ q=23 ∨ q=37 then 3 else 2)
    else (if q=19 ∨ (q^2+1)%5 = 0 then 3 else 2)
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hn := hyp.2.ne'
  have hbal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hyp).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn] at hbal
  have identity := exact_product hn hbal h2 hc
  have impossible (k : Fin 4) (hk : ∀ q ∈ R, E k q ≤ e q) : False := by
    have cert := FourPrimeNumerics.finite_certificate k
    have hE (q : ℕ) : 2 ≤ E k q := by
      dsimp only [E]
      split_ifs <;> decide
    have hb := FourPrimeBound.repeated_product R (fun q => e q) (E k) hE cert (by
      intro q hq
      obtain ⟨hp,hl,h13,_⟩ := base_constraints hn hc hq
      exact ⟨hp,hl,h13,hk q hq⟩)
    change (∏ q ∈ R, (1 + (1 : ℚ) / (q : ℚ) ^ (e q))) ≤ 10000 / 9847 at hb
    have low : (2:ℚ)^14 ≤ 2^e 2 := pow_le_pow_right₀ (by norm_num) ha
    have hu : (1 + (1 : ℚ) / (2 : ℚ) ^ (e 2)) ≤ 1 + (1:ℚ)/2^14 := by
      exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by norm_num) low)
    have hpos : 0 ≤ (∏ q ∈ R, (1 + (1 : ℚ) / (q : ℚ) ^ (e q))) :=
      Finset.prod_nonneg (by intro q _; positivity)
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℚ) ≤ 128/65)) hb
      hpos (by norm_num)
    change (1 + (1 : ℚ) / (2 : ℚ) ^ (e 2)) * (128/65) * (∏ q ∈ R, (1 + (1 : ℚ) / (q : ℚ) ^ (e q))) = 2 at identity
    rw [identity] at hh
    norm_num at hh
  have hmod : n.factorization 2 % 12 ≠ 6 := by
    intro h
    apply impossible 0
    intro q hq
    exact (repeated_constraints hn hbal h2 hc h hq).2.2.2
  have h11 : n.factorization 11 = 2 := by
    by_contra h
    by_cases h17 : n.factorization 17 = 2
    · apply impossible 2
      intro q hq
      exact (square_constraints hn hbal h2 hc hq).2.1 h h17
    · apply impossible 1
      intro q hq
      exact (square_constraints hn hbal h2 hc hq).1 h h17
  have h61 : 2 ≤ n.factorization 61 :=
    covered_exponents (p := 11) (r := 61) hn hbal hc h11 (by norm_num) (by decide) (by decide) (by norm_num)
  refine ⟨hmod,h11,h61,?_⟩
  intro h4
  have h19 : n.factorization 19 = 2 := by
    by_contra h
    apply impossible 3
    intro q hq
    exact (square_constraints hn hbal h2 hc hq).2.2 h4 h
  exact ⟨h19,covered_exponents (p := 19) (r := 181) hn hbal hc h19 (by norm_num) (by decide) (by decide) (by norm_num)⟩

end FourPrimeResult

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2

/-- Bound the branch with at least five different odd primes of exponent one. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    14 ≤ n.factorization 2 →
    5 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 2 ≤ A

/-- Bound the surviving four-prime support after the exact squares and congruence restrictions. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    14 ≤ n.factorization 2 → (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ) →
    n.factorization 2 % 12 ≠ 6 → n.factorization 11 = 2 →
    2 ≤ n.factorization 61 →
    (n.factorization 2 % 4 = 2 → n.factorization 19 = 2 ∧ 2 ≤ n.factorization 181) →
    n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 13 (max A B),?_⟩
  intro n hn hfour
  by_cases ha : 14 ≤ n.factorization 2
  · by_cases h5 : 5 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card
    · exact (hA n hn ha h5).trans ((le_max_left A B).trans (le_max_right ..))
    · have h4 : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card = 4 := by omega
      have h2 : 2 ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        omega
      have hbal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
      rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at hbal
      have hc := FourPrimeSupport.canonical_of_four hn.2.ne' hbal h2 ha h4
      obtain ⟨hmod,h11,h61,h19⟩ := FourPrimeResult.restrictions hn hc ha
      exact (hB n hn ha hc hmod h11 h61 h19).trans ((le_max_right A B).trans (le_max_right ..))
  · exact (show n.factorization 2 ≤ 13 by omega).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2
