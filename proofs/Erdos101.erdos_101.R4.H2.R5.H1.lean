import OMAReductions.R_Erdos101_erdos_101_R4_H2_R5
import Mathlib
namespace OMAProof77259H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R4_H2_R5.H1 := by
  intro η hη
  refine ⟨⌈3 / η ^ 4⌉₊ + 1, ?_⟩
  intro n X Y E hN hX hY hE hEc
  classical
  let A : ℝ² × ℝ² → ℝ² → Prop := fun yp x => (x, yp.1) ∈ E ∧ (x, yp.2) ∈ E
  let c : ℝ² × ℝ² → ℕ := fun yp => (X.filter (A yp)).card
  let d : ℝ² → ℕ := fun x => (Y.filter (fun y => (x, y) ∈ E)).card
  let P : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Prop := fun pq =>
    (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧
    (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E
  let Fu := ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter P
  have hFu : Fu.card = ∑ yp ∈ Y ×ˢ Y, c yp ^ 2 := by
    show (((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter P).card = _
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro yp _
    rw [← Finset.card_filter]
    calc _ = ((X.filter (A yp)) ×ˢ (X.filter (A yp))).card := by
          congr 1; ext ⟨x1, x2⟩
          simp only [Finset.mem_filter, Finset.mem_product, A]; tauto
      _ = c yp ^ 2 := by rw [Finset.card_product, sq]
  have hS1 : ∑ yp ∈ Y ×ˢ Y, c yp = ∑ x ∈ X, d x ^ 2 := by
    calc ∑ yp ∈ Y ×ˢ Y, c yp = ∑ yp ∈ Y ×ˢ Y, ∑ x ∈ X, (if A yp x then 1 else 0) := by
          apply Finset.sum_congr rfl; intro yp _
          show (X.filter (A yp)).card = _
          rw [Finset.card_filter]
      _ = ∑ x ∈ X, ∑ yp ∈ Y ×ˢ Y, (if A yp x then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ X, d x ^ 2 := by
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.card_filter]
          calc _ = ((Y.filter fun y => (x, y) ∈ E) ×ˢ (Y.filter fun y => (x, y) ∈ E)).card := by
                congr 1; ext ⟨y1, y2⟩
                simp only [Finset.mem_filter, Finset.mem_product, A]; tauto
            _ = d x ^ 2 := by rw [Finset.card_product, sq]
  have hEXY : (X ×ˢ Y).filter (fun p => p ∈ E) = E := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  have hE1 : ∑ x ∈ X, d x = E.card := by
    calc ∑ x ∈ X, d x = ∑ x ∈ X, ∑ y ∈ Y, (if (x, y) ∈ E then 1 else 0) := by
          apply Finset.sum_congr rfl; intro x _
          show (Y.filter (fun y => (x, y) ∈ E)).card = _
          rw [Finset.card_filter]
      _ = ((X ×ˢ Y).filter (fun p => p ∈ E)).card := by
          rw [Finset.card_filter, Finset.sum_product]
      _ = E.card := by rw [hEXY]
  -- target set
  set T := ((X.offDiag ×ˢ Y.offDiag).filter (fun pq =>
          (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧
          (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E)) with hT
  have hsplit := Finset.card_filter_add_card_filter_not (s := Fu)
    (p := fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2)
  have hgood : Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2) = T := by
    ext ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
    simp only [Fu, P, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    tauto
  have hbad : Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => ¬ (pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2)) ⊆
      Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.1.1 = pq.1.2) ∪
      Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.2.1 = pq.2.2) := by
    intro pq hpq
    have hp1 := (Finset.mem_filter.mp hpq).1
    have hp2 := (Finset.mem_filter.mp hpq).2
    apply Finset.mem_union.mpr
    by_cases h1 : pq.1.1 = pq.1.2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp1, h1⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨hp1, ?_⟩)
      by_contra h2; exact hp2 ⟨h1, h2⟩
  have hd1 : (Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.1.1 = pq.1.2)).card ≤ n * (n * n) := by
    calc _ ≤ (X ×ˢ (Y ×ˢ Y)).card := by
          apply Finset.card_le_card_of_injOn (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => (pq.1.1, pq.2))
          · intro pq hpq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).1
            simp only [Finset.mem_product] at h1
            show (pq.1.1, pq.2) ∈ X ×ˢ (Y ×ˢ Y)
            exact Finset.mem_product.mpr ⟨h1.1.1, Finset.mem_product.mpr h1.2⟩
          · intro a ha b hb hab
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
            simp only [Prod.mk.injEq] at hab
            obtain ⟨⟨a1, a2⟩, a3⟩ := a
            obtain ⟨⟨b1, b2⟩, b3⟩ := b
            simp only at ha hb hab
            obtain ⟨h1, h2⟩ := hab
            subst h1; subst h2
            rw [← ha.2, ← hb.2]
      _ = X.card * (Y.card * Y.card) := by rw [Finset.card_product, Finset.card_product]
      _ ≤ n * (n * n) := Nat.mul_le_mul hX (Nat.mul_le_mul hY hY)
  have hd2 : (Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.2.1 = pq.2.2)).card ≤ n * (n * n) := by
    calc _ ≤ ((X ×ˢ X) ×ˢ Y).card := by
          apply Finset.card_le_card_of_injOn (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => (pq.1, pq.2.1))
          · intro pq hpq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).1
            simp only [Finset.mem_product] at h1
            show (pq.1, pq.2.1) ∈ (X ×ˢ X) ×ˢ Y
            exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr h1.1, h1.2.1⟩
          · intro a ha b hb hab
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
            simp only [Prod.mk.injEq] at hab
            obtain ⟨a3, ⟨a1, a2⟩⟩ := a
            obtain ⟨b3, ⟨b1, b2⟩⟩ := b
            simp only at ha hb hab
            obtain ⟨h1, h2⟩ := hab
            subst h1; subst h2
            rw [← ha.2, ← hb.2]
      _ = X.card * X.card * Y.card := by rw [Finset.card_product, Finset.card_product]
      _ ≤ n * (n * n) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hX hX) hY
  have hFuT : Fu.card ≤ T.card + n * (n * n) + n * (n * n) := by
    have := Finset.card_le_card hbad
    have := Finset.card_union_le (Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.1.1 = pq.1.2))
      (Fu.filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) => pq.2.1 = pq.2.2))
    rw [hgood] at hsplit
    omega
  -- Cauchy-Schwarz
  have hCS1 : (∑ x ∈ X, d x) ^ 2 ≤ X.card * ∑ x ∈ X, d x ^ 2 := sq_sum_le_card_mul_sum_sq
  have hCS2 : (∑ yp ∈ Y ×ˢ Y, c yp) ^ 2 ≤ (Y ×ˢ Y).card * ∑ yp ∈ Y ×ˢ Y, c yp ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hE1, ← hS1] at hCS1
  rw [← hFu, Finset.card_product] at hCS2
  set e := E.card
  set S1 := ∑ yp ∈ Y ×ˢ Y, c yp
  set Q := Fu.card
  have hnR : (3 / η ^ 4 : ℝ) < n := by
    have h1 : (3 / η ^ 4 : ℝ) ≤ ⌈3 / η ^ 4⌉₊ := Nat.le_ceil _
    have h2 : ((⌈3 / η ^ 4⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at h2; linarith
  have hη4 : 0 < η ^ 4 := by positivity
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hnR
  have h3 : 3 ≤ η ^ 4 * n := by
    rw [div_lt_iff₀ hη4] at hnR; linarith
  have rCS1 : (e : ℝ) ^ 2 ≤ n * S1 := by
    have : (e : ℝ) ^ 2 ≤ X.card * S1 := by exact_mod_cast hCS1
    have hXn : (X.card : ℝ) ≤ n := by exact_mod_cast hX
    nlinarith [show (0 : ℝ) ≤ S1 from Nat.cast_nonneg _]
  have rCS2 : (S1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Q := by
    have : (S1 : ℝ) ^ 2 ≤ (Y.card * Y.card : ℕ) * Q := by exact_mod_cast hCS2
    have hYn : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
    have hYY : ((Y.card * Y.card : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      push_cast; nlinarith [show (0 : ℝ) ≤ Y.card from Nat.cast_nonneg _]
    nlinarith [show (0 : ℝ) ≤ Q from Nat.cast_nonneg _]
  have hS1low : η ^ 2 * (n : ℝ) ^ 3 ≤ S1 := by
    have h0 : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
    have h1 : (η * (n : ℝ) ^ 2) ^ 2 ≤ (e : ℝ) ^ 2 := pow_le_pow_left₀ h0 hEc 2
    have h2 : (n : ℝ) * (η ^ 2 * (n : ℝ) ^ 3) ≤ n * S1 := by nlinarith
    exact le_of_mul_le_mul_left h2 hnpos
  have hQlow : η ^ 4 * (n : ℝ) ^ 4 ≤ Q := by
    have h0 : 0 ≤ η ^ 2 * (n : ℝ) ^ 3 := by positivity
    have h1 : (η ^ 2 * (n : ℝ) ^ 3) ^ 2 ≤ (S1 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hS1low 2
    have h2 : (n : ℝ) ^ 2 * (η ^ 4 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 2 * Q := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hQT : (Q : ℝ) ≤ T.card + 2 * (n : ℝ) ^ 3 := by
    have : (Q : ℝ) ≤ ((T.card + n * (n * n) + n * (n * n) : ℕ) : ℝ) := by exact_mod_cast hFuT
    push_cast at this; nlinarith
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  have key : 2 * (n : ℝ) ^ 3 ≤ (7 / 8) * (η ^ 4 * (n : ℝ) ^ 4) := by
    have := mul_le_mul_of_nonneg_left h3 hn3
    nlinarith
  nlinarith

end OMAProof77259H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R5.H1 := OMAProof77259H1.main
