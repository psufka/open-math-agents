import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) →
  (∀ q ∈ seen, 140121294 ≤ q ∧ q < 165000000 ∧ OMA.S_oeis_a121571.Rep (240*q+66)) → seen.card ≤ 0

def H2 : Prop := ∀ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) →
  (∀ q ∈ seen, 165000000 ≤ q ∧ q < 190000000 ∧ OMA.S_oeis_a121571.Rep (240*q+66)) → seen.card ≤ 1

def H3 : Prop := ∀ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) →
  (∀ q ∈ seen, 190000000 ≤ q ∧ q < 215000000 ∧ OMA.S_oeis_a121571.Rep (240*q+66)) → seen.card ≤ 64

def H4 : Prop := ∀ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) →
  (∀ q ∈ seen, 215000000 ≤ q ∧ q < 236760139 ∧ OMA.S_oeis_a121571.Rep (240*q+66)) → seen.card ≤ 145

section Proof
private theorem cut (s : Finset ℕ) (b : ℕ) :
    s.card = (s.filter (·<b)).card + (s.filter (fun q => b≤q)).card := by
  have whole : s.filter (·<b) ∪ s.filter (fun q => b≤q) = s := by
    ext q
    by_cases h : q<b
    · simp [h, show ¬ b≤q by omega]
    · simp [h, show b≤q by omega]
  have apart : Disjoint (s.filter (·<b)) (s.filter (fun q => b≤q)) := by
    apply Finset.disjoint_left.mpr
    intro q h h'
    have a := (mem_filter.mp h).2
    have z := (mem_filter.mp h').2
    omega
  exact (congrArg card whole).symm.trans (card_union_of_disjoint apart)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro p0 p1 p2 p3 seen source good
  let s1 := seen.filter (fun q => 165000000≤q)
  let s2 := s1.filter (fun q => 190000000≤q)
  let s3 := s2.filter (fun q => 215000000≤q)
  have sub1 : s1 ⊆ seen := filter_subset _ _
  have sub2 : s2 ⊆ s1 := filter_subset _ _
  have sub3 : s3 ⊆ s2 := filter_subset _ _
  have b0 := p0 (seen.filter (·<165000000)) ((filter_subset _ _).trans source) (by
    intro q h
    have hq := mem_filter.mp h
    exact ⟨(good q hq.1).1, hq.2, (good q hq.1).2⟩)
  have b1 := p1 (s1.filter (·<190000000)) ((filter_subset _ _).trans (sub1.trans source)) (by
    intro q h
    have hq := mem_filter.mp h
    exact ⟨(mem_filter.mp hq.1).2, hq.2, (good q (sub1 hq.1)).2⟩)
  have b2 := p2 (s2.filter (·<215000000)) ((filter_subset _ _).trans (sub2.trans (sub1.trans source))) (by
    intro q h
    have hq := mem_filter.mp h
    exact ⟨(mem_filter.mp hq.1).2, hq.2, (good q (sub1 (sub2 hq.1))).2⟩)
  have b3 := p3 s3 (sub3.trans (sub2.trans (sub1.trans source))) (by
    intro q h
    have pq := source (sub1 (sub2 (sub3 h)))
    have qmax : q<236760139 := (mem_filter.mp pq).2
    exact ⟨(mem_filter.mp h).2, qmax, (good q (sub1 (sub2 (sub3 h)))).2⟩)
  have c0 := cut seen 165000000
  have c1 := cut s1 190000000
  have c2 := cut s2 215000000
  change seen.card = (seen.filter (·<165000000)).card + s1.card at c0
  change s1.card = (s1.filter (·<190000000)).card + s2.card at c1
  change s2.card = (s2.filter (·<215000000)).card + s3.card at c2
  omega
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
