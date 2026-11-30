import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace FourthRep
open Finset

abbrev B : ℕ := 340250525752

def primes (n : ℕ) : Finset ℕ := (range n).filter (fun p => 7 ≤ p ∧ p.Prime)
def offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
def weight (p : ℕ) : ℕ := p^4/240

def BRep (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4

def Reach (k q : ℕ) : Prop :=
  ∃ s ⊆ primes 764, s.card=k ∧ (∑ p ∈ s, weight p) = q

theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
    (left : ∀ a ∈ A, w a ≤ cap) (right : ∀ t ∈ T \ A, cap ≤ w t)
    (card : A.card ≤ T.card) : (∑ a ∈ A, w a) ≤ ∑ t ∈ T, w t := by
  have ac := card_sdiff_add_card_inter A T
  have tc := card_sdiff_add_card_inter T A
  rw [inter_comm T A] at tc
  have diff : (A\T).card ≤ (T\A).card := by omega
  have l : (∑ a ∈ A\T, w a) ≤ (A\T).card * cap := by
    calc
      _ ≤ ∑ _a ∈ A\T, cap := sum_le_sum (fun a ha => left a (mem_sdiff.mp ha).1)
      _ = _ := by simp
  have r : (T\A).card * cap ≤ ∑ t ∈ T\A, w t := by
    calc
      _ = ∑ _t ∈ T\A, cap := by simp
      _ ≤ _ := sum_le_sum right
  have a := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=T))
  have t := sum_sdiff (f:=w) (inter_subset_left (s₁:=T) (s₂:=A))
  rw [sdiff_inter_self_left] at a t
  rw [inter_comm T A] at t
  have dc := Nat.mul_le_mul_right cap diff
  omega

private def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
private def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


private theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

private theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

private theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

private theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

private theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

private theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

private theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

private theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

private theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

private theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

private theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

private theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

private theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

private theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

private theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel

private theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

private theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

private theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

private theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

private theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

private theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

private theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

private theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

private theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

private theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

private theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

private theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

private theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

private theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

private theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

private theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel

private theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

private theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

private theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

private theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

private theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

private theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

private theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

private theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

private theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

private theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

private theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

private theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

private theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

private theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

private theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

private theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel

private theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

private theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

private theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

private theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

private theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide

private theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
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
  unfold weight
  omega

theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  refine ⟨?_,?_,fun p h => large_weight (mem_filter.mp h).2.2 (mem_filter.mp h).2.1,by decide⟩
  · simpa [countVal,primes] using front402.1
  · simpa [powVal,primes,sum_filter] using front402.2


theorem bounded_card {s : Finset ℕ} (hp : s ⊆ primes 764) (bound : (∑ p ∈ s,p^4) ≤ B) :
    s.card ≤ 75 := by
  have bval : B=340250525752 := rfl
  by_contra bad
  have card : (primes 402).card ≤ s.card := by rw [facts.1]; omega
  have small : ∀ p ∈ primes 402, p^4 ≤ 401^4 := by
    intro p h
    have lt := mem_range.mp (mem_filter.mp h).1
    exact Nat.pow_le_pow_left (by omega) 4
  have big : ∀ p ∈ s\primes 402, 401^4 ≤ p^4 := by
    intro p h
    have hm := mem_sdiff.mp h
    have hbig := (mem_filter.mp (hp hm.1)).2
    have lim : ¬ p < 402 := fun lt => hm.2 (mem_filter.mpr ⟨mem_range.mpr lt,hbig⟩)
    exact Nat.pow_le_pow_left (by omega) 4
  have low := minimum_sum (primes 402) s (fun p => p^4) (401^4) small big card
  rw [facts.2.1] at low
  omega

theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp

theorem rep_iff {m : ℕ} (leB : m ≤ B) : BRep m ↔
    ∃ e ∈ offsets, ∃ k ≤ 75, ∃ q ≤ B/240, 240*q+k+e=m ∧ Reach k q := by
  have bval : B=340250525752 := rfl
  constructor
  · rintro ⟨s,hprime,htotal⟩
    let t := s.filter (fun p => 7 ≤ p)
    have ts : t ⊆ s := filter_subset _ _
    have valid : t ⊆ primes 764 := by
      intro p hp
      have h := mem_filter.mp hp
      have powBound : p^4 ≤ ∑ j ∈ s,j^4 := single_le_sum (f:=fun j : ℕ => j^4) (fun j _ => Nat.zero_le _) h.1
      have pBound : p < 764 := by
        by_contra bad
        have high := Nat.pow_le_pow_left (show 764 ≤ p by omega) 4
        omega
      exact mem_filter.mpr ⟨mem_range.mpr pBound,h.2,hprime p h.1⟩
    have minor : s\t ⊆ ({2,3,5}:Finset ℕ) := by
      intro p hp
      have h := mem_sdiff.mp hp
      have hpr := hprime p h.1
      have low : p < 7 := by
        by_contra notLow
        exact h.2 (mem_filter.mpr ⟨h.1,by omega⟩)
      have check : ∀ p ∈ range 7, p.Prime → p ∈ ({2,3,5}:Finset ℕ) := by decide
      exact check p (mem_range.mpr low) hpr
    let e := ∑ p ∈s\t,p^4
    have he : e ∈ offsets := by
      rw [← facts.2.2.2]
      exact mem_image.mpr ⟨s\t,mem_powerset.mpr minor,rfl⟩
    have sep := sum_sdiff (f:=fun p : ℕ => p^4) ts
    have low : (∑ p ∈t,p^4) ≤B := by omega
    have w := sum_weights valid
    refine ⟨e,he,t.card,bounded_card valid low,∑ p ∈ t,weight p,?_,?_,t,valid,rfl,rfl⟩
    · omega
    · dsimp [e]; omega
  · rintro ⟨e,he,k,hk,q,hq,hm,t,sub,n,sw⟩
    rw [← facts.2.2.2] at he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    have minor := mem_powerset.mp hs
    have dis : Disjoint t s := by
      rw [Finset.disjoint_left]
      intro p ht hs
      have high := (mem_filter.mp (sub ht)).2.1
      have low := minor hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at low
      omega
    have issmall : ∀ p ∈ ({2,3,5}:Finset ℕ), p.Prime := by decide
    refine ⟨t∪s, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp (sub h)).2.2
      · exact issmall p (minor h)
    · rw [sum_union dis, sum_weights sub,sw,n]; exact hm.symm

end FourthRep

namespace FourthQuotientCount.DAG.Audit.Data
open Finset

def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

end FourthQuotientCount

namespace FourthExchange
open Finset FourthQuotientCount

private theorem exchange_cost {w : ℕ → ℕ} {v : ℕ} {a b : Finset ℕ}
    (size : a.card = b.card) (low : ∀ p ∈ a, w p ≤ v) (high : ∀ p ∈ b, v ≤ w p) :
    (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) + (∑ p ∈ b, (w p-v)) = ∑ p ∈ b, w p := by
  have left : (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) = a.card*v := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _p ∈ a, v := sum_congr rfl (fun p hp => by have := low p hp; omega)
      _ = _ := by simp
  rw [left,size]
  calc
    b.card*v + (∑ p ∈ b, (w p-v)) = (∑ _p ∈ b, v)+(∑ p ∈ b,(w p-v)) := by simp
    _ = ∑ p ∈ b, (v+(w p-v)) := sum_add_distrib.symm
    _ = _ := sum_congr rfl (fun p hp => by have := high p hp; omega)

private theorem parts {w : ℕ → ℕ} {L H a b : Finset ℕ} (sep : Disjoint L H)
    (left : a ⊆ L) (right : b ⊆ H) :
    ((L\a)∪b).card+a.card=L.card+b.card ∧
    (∑ p ∈ (L\a)∪b, w p) + (∑ p ∈ a, w p) = (∑ p ∈ L, w p) + (∑ p ∈ b, w p) := by
  have dis : Disjoint (L\a) b := sep.mono sdiff_subset right
  have ca := card_sdiff_add_card_eq_card left
  have wt := sum_sdiff (f:=w) left
  rw [card_union_of_disjoint dis, sum_union dis]
  omega

/-- Starting with the whole lower prime set, a set of the same size removes
and adds equal numbers of primes. All costs relative to the pivot are nonnegative. -/
theorem reach_iff_swaps (w : ℕ → ℕ) (v : ℕ) (L H : Finset ℕ) (sep : Disjoint L H)
    (low : ∀ p ∈ L, w p ≤ v) (high : ∀ p ∈ H, v ≤ w p) (q : ℕ) :
    Reach w (L∪H) L.card q ↔
      ∃ a ⊆ L, ∃ b ⊆ H, a.card=b.card ∧
        q = (∑ p ∈ L,w p) + (∑ p ∈ a,(v-w p)) + (∑ p ∈ b,(w p-v)) := by
  constructor
  · rintro ⟨s,sub,card,total⟩
    let a := L\s
    let b := s\L
    have la : a ⊆ L := sdiff_subset
    have hb : b ⊆ H := by
      intro p hp
      exact (mem_union.mp (sub (mem_sdiff.mp hp).1)).resolve_left (mem_sdiff.mp hp).2
    have rebuild : (L\a)∪b=s := by
      ext p
      by_cases pl : p∈L <;> simp [a,b,pl]
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    rw [rebuild,card] at cs
    rw [rebuild,total] at ts
    have eq_count : a.card=b.card := by omega
    have cost := exchange_cost eq_count (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    exact ⟨a,la,b,hb,eq_count,by omega⟩
  · rintro ⟨a,la,b,hb,size,hq⟩
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    have cost := exchange_cost size (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    refine ⟨(L\a)∪b,?_,by omega,by omega⟩
    exact union_subset_union sdiff_subset hb

end FourthExchange

namespace FourthExchange.Limits
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

def low (k : ℕ) := range k
def high (k : ℕ) := range 132 \ low k
def pivot (k : ℕ) := weight (k-1)
def down (k i : ℕ) := pivot k-weight i
def up (k i : ℕ) := weight i-pivot k
def initial (k : ℕ) := ∑ i ∈ low k, weight i

/-- The cheapest `c+1` omissions and additions bound the price of any larger exchange. -/
def cheapLow (k c : ℕ) := low k \ range (k-(c+1))
def cheapHigh (k c : ℕ) := range (k+(c+1)) \ low k

def checkBounds (k c cap : ℕ) : Bool :=
  let l := cheapLow k c
  let h := cheapHigh k c
  let lc := down k (k-(c+1))
  let hc := up k (k+c)
  decide (k ≤ 132 ∧ (∀ i ∈ low k, weight i ≤ pivot k) ∧
    (∀ i ∈ high k, pivot k ≤ weight i) ∧ l.card = c+1 ∧ h.card = c+1 ∧
    (∀ i ∈ l, down k i ≤ lc) ∧ (∀ i ∈ low k \ l, lc ≤ down k i) ∧
    (∀ i ∈ h, up k i ≤ hc) ∧ (∀ i ∈ high k \ h, hc ≤ up k i) ∧
    cap < initial k + (∑ i ∈ l, down k i) + (∑ i ∈ h, up k i))

theorem bounded (k c cap q : ℕ) (checked : checkBounds k c cap=true) (bound : q ≤ cap) :
    Reach weight (range 132) k q ↔
      ∃ a ⊆ low k, ∃ b ⊆ high k, a.card=b.card ∧ b.card ≤ c ∧
        q = initial k + (∑ i ∈ a, down k i) + (∑ i ∈ b, up k i) := by
  unfold checkBounds at checked
  obtain ⟨kr,small,large,cl,ch,ll,lr,hl,hr,limit⟩ := of_decide_eq_true checked
  have whole : low k ∪ high k=range 132 := Finset.union_sdiff_of_subset (range_mono kr)
  have sep : Disjoint (low k) (high k) := by
    exact disjoint_left.mpr fun _ h hm => (mem_sdiff.mp hm).2 h
  have eq := FourthExchange.reach_iff_swaps weight (pivot k) (low k) (high k) sep small large q
  rw [whole,show (low k).card=k by simp [low]] at eq
  constructor
  · intro hit
    obtain ⟨a,al,b,bh,same,tot⟩ := eq.mp hit
    refine ⟨a,al,b,bh,same,?_,tot⟩
    by_contra! tooMany
    have alen : (cheapLow k c).card ≤ a.card := by omega
    have blen : (cheapHigh k c).card ≤ b.card := by omega
    have costA := FourthRep.minimum_sum (cheapLow k c) a (down k) _ ll
      (fun i hi => lr i (mem_sdiff.mpr ⟨al (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) alen
    have costB := FourthRep.minimum_sum (cheapHigh k c) b (up k) _ hl
      (fun i hi => hr i (mem_sdiff.mpr ⟨bh (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) blen
    change q=initial k+(∑ i ∈ a,down k i)+(∑ i ∈ b,up k i) at tot
    omega
  · rintro ⟨a,al,b,bh,same,_,tot⟩
    exact eq.mpr ⟨a,al,b,bh,same,tot⟩

end FourthExchange.Limits

namespace FourthExchange.ThinIndex
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
private def smallPrimeFlag (n : ℕ) : Bool :=
  decide (7 ≤ n) && (List.range 26).all (fun j => decide (n=j+2 ∨ n%(j+2)≠0))

private theorem flag_ok {n : ℕ} (hn : n<764) : smallPrimeFlag n=true ↔ 7≤n ∧ n.Prime := by
  simp only [smallPrimeFlag,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨big,checked⟩
    refine ⟨big,?_⟩
    by_contra composite
    have prime := Nat.minFac_prime (show n≠1 by omega)
    have two := prime.two_le
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) composite
    have bound : n.minFac ≤ 27 := by
      by_contra! high
      have large := Nat.pow_le_pow_left (show 28≤n.minFac by omega) 2
      omega
    have trial := checked (n.minFac-2) (by omega)
    rw [show n.minFac-2+2=n.minFac by omega] at trial
    rcases trial with same | nondiv
    · exact composite (same.symm ▸ prime)
    · exact nondiv (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · rintro ⟨big,prime⟩
    refine ⟨big,?_⟩
    intro j hj
    by_cases hd : n%(j+2)=0
    · exact Or.inl (by have eq := prime.eq_one_or_self_of_dvd (j+2) (Nat.dvd_of_mod_eq_zero hd); omega)
    · exact Or.inr hd


private def keys := (List.range 132).map atPrime
private def checkChunk (b : ℕ) := (List.range 32).all fun j =>
  let q := 32*b+j
  !smallPrimeFlag q || keys.contains q
set_option maxRecDepth 20000 in
private theorem entries : ∀ i∈range 132, atPrime i<764 ∧ smallPrimeFlag (atPrime i)=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem known : (List.range 24).all checkChunk=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem ordered : ∀ i∈range 131, atPrime i < atPrime (i+1) := by decide +kernel

private theorem unique {i j : ℕ} (hi : i<132) (hj : j<132) (same : atPrime i=atPrime j) : i=j := by
  have mono : StrictMono (fun v : Fin 132 => atPrime v.val) := Fin.strictMono_iff_lt_succ.mpr
    (fun v => ordered v.val (mem_range.mpr v.isLt))
  have eq : (⟨i,hi⟩ : Fin 132)=⟨j,hj⟩ := mono.injective same
  exact congrArg Fin.val eq

private theorem cover {a : ℕ} (ha : a∈FourthRep.primes 764) : a∈(range 132).image atPrime := by
  have sig := mem_filter.mp ha
  have small := mem_range.mp sig.1
  have flag := (flag_ok small).2 sig.2
  have ch := List.all_eq_true.mp known (a/32) (List.mem_range.mpr (by omega))
  have flagAt := List.all_eq_true.mp ch (a%32) (List.mem_range.mpr (by omega))
  change (!smallPrimeFlag (32*(a/32)+a%32) || keys.contains (32*(a/32)+a%32))=true at flagAt
  rw [show 32*(a/32)+a%32=a by omega,flag] at flagAt
  have here : a∈keys := by simpa using flagAt
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp here
  exact mem_image.mpr ⟨j,mem_range.mpr (List.mem_range.mp hj),rfl⟩

private theorem to_reach {k q : ℕ} : Reach weight (range 132) k q → FourthRep.Reach k q := by
  rintro ⟨s,sub,card,eq⟩
  have bound (i : ℕ) (hi : i∈s) : i<132 := mem_range.mp (sub hi)
  have inj (i : ℕ) (hi : i∈s) (j : ℕ) (hj : j∈s) (same : atPrime i=atPrime j) := unique (bound i hi) (bound j hj) same
  refine ⟨s.image atPrime,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨lt,ok⟩ := entries i (sub hi)
    exact mem_filter.mpr ⟨mem_range.mpr lt,(flag_ok lt).1 ok⟩
  · rw [card_image_of_injOn (by intro a ha b hb h; exact inj a ha b hb h),card]
  · rw [sum_image inj]
    exact eq

theorem iff_index (k q : ℕ) : FourthRep.Reach k q ↔ Reach weight (range 132) k q := by
  refine ⟨?_,to_reach⟩
  rintro ⟨s,sub,card,wt⟩
  let t := (range 132).filter (fun i => atPrime i∈s)
  have bound {i : ℕ} (hi : i∈t) : i∈range 132 := (mem_filter.mp hi).1
  have both : t.image atPrime=s := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (cover (sub ha))
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩
  have inj : Set.InjOn atPrime ↑t := fun _ ha _ hb same => unique (mem_range.mp (bound ha)) (mem_range.mp (bound hb)) same
  rw [←both,card_image_of_injOn inj] at card
  rw [←both,sum_image (by intro i hi j hj eq;exact inj hi hj eq)] at wt
  exact ⟨t,fun _ hi=>bound hi,card,wt⟩
end FourthExchange.ThinIndex

namespace SparseExchangePoints

open Finset

/-- Search only subsets with the requested cardinality and cost within the remaining cap. -/
def scan (hit : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, _, acc => k == 0 && hit acc
  | x::xs, k, cap, acc =>
      if k = 0 then hit acc
      else if cap < k*x then false
      else scan hit xs k cap acc || scan hit xs (k-1) (cap-x) (acc+x)

/-- Every actual subset is detected. The order assumption justifies the cheap product bound. -/
theorem detects (hit : ℕ → Bool) (xs : List ℕ) (s : Finset ℕ) (k cap acc : ℕ)
    (ordered : xs.Pairwise (· ≤ ·)) (contained : s ⊆ xs.toFinset) (card : s.card = k)
    (fits : (∑ i ∈ s, i) ≤ cap) (found : hit (acc + (∑ i ∈ s, i)) = true) :
    scan hit xs k cap acc = true := by
  induction xs generalizing s k cap acc with
  | nil =>
      have empty : s = ∅ := Finset.subset_empty.mp (by simpa using contained)
      subst s
      simp only [Finset.card_empty] at card
      subst k
      simpa [scan] using found
  | cons x xs ih =>
      by_cases zero : k = 0
      · have empty : s = ∅ := Finset.card_eq_zero.mp (card.trans zero)
        subst s
        subst k
        simpa [scan] using found
      have ord := List.pairwise_cons.mp ordered
      have minEvery (t : ℕ) (ht : t ∈ s) : x ≤ t := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp (contained ht)) with same | tail
        · omega
        · exact ord.1 t tail
      have lb : k*x ≤ ∑ t ∈ s, t := by
        calc
          k*x = ∑ _t ∈ s, x := by simp [card, Nat.mul_comm]
          _ ≤ _ := sum_le_sum minEvery
      have enough : ¬cap < k*x := by omega
      rw [scan,if_neg zero,if_neg enough,Bool.or_eq_true]
      by_cases picked : x ∈ s
      · right
        let t := s.erase x
        have tSub : t ⊆ xs.toFinset := by
          intro v hv
          have er := mem_erase.mp hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained er.2)) with eq | tail
          · exact False.elim (er.1 eq)
          · exact List.mem_toFinset.mpr tail
        have tCard : t.card = k-1 := by
          simp [t,card_erase_of_mem picked,card]
        have tSum : (∑ i ∈ t, i) + x = ∑ i ∈ s, i := sum_erase_add s (fun v => v) picked
        have tFit : (∑ i ∈ t, i) ≤ cap-x := by omega
        have tFound : hit (acc+x + (∑ i ∈ t, i))=true := by
          rw [show acc+x + (∑ i ∈ t, i) = acc + (∑ i ∈ s, i) by omega]
          exact found
        exact ih t (k-1) (cap-x) (acc+x) ord.2 tSub tCard tFit tFound
      · left
        have tail : s ⊆ xs.toFinset := by
          intro v hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained hv)) with eq | inside
          · exact False.elim (picked (eq ▸ hv))
          · exact List.mem_toFinset.mpr inside
        exact ih s k cap acc ord.2 tail card fits found

def bucketHit (t : Array (List ℕ)) (q : ℕ) : Bool :=
  (t[q % 8191]?.getD []).contains q

def rejectedDemand (pts : List ℕ) (base small : ℕ) (table : Array (List ℕ)) (u : ℕ) : Bool :=
  pts.any (fun q => decide (base+u+small ≤ q) && !(bucketHit table (q-base-u)))

private theorem excludes (base cap j smallA smallB : ℕ)
    (down up qs : List ℕ) (bucket : Array (List ℕ))
    (downSorted : down.Pairwise (· ≤ ·)) (upSorted : up.Pairwise (· ≤ ·))
    (upper : ∀ q ∈ qs, q ≤ base+cap)
    (floorA : ∀ a ⊆ down.toFinset, a.card=j → smallA ≤ ∑ i ∈ a,i)
    (floorB : ∀ b ⊆ up.toFinset, b.card=j → smallB ≤ ∑ i ∈ b,i)
    (high : scan (rejectedDemand qs base smallA bucket) up j (cap-smallA) 0 = false)
    (low : scan (bucketHit bucket) down j (cap-smallB) 0 = false)
    (a b : Finset ℕ) (ha : a ⊆ down.toFinset) (hb : b ⊆ up.toFinset)
    (ca : a.card=j) (cb : b.card=j) {q : ℕ} (hq : q∈qs) :
    q ≠ base + (∑ i ∈ a,i) + (∑ i ∈ b,i) := by
  intro equality
  let ca' := ∑ i ∈ a,i
  let cb' := ∑ i ∈ b,i
  have ma : smallA ≤ ca' := floorA a ha ca
  have mb : smallB ≤ cb' := floorB b hb cb
  have qmax := upper q hq
  have eql : q = base+ca'+cb' := equality
  have hbfit : cb' ≤ cap-smallA := by omega
  have hafit : ca' ≤ cap-smallB := by omega
  have valid : bucketHit bucket (q-base-cb')=true := by
    cases bit : bucketHit bucket (q-base-cb') with
    | true => rfl
    | false =>
        have bad : rejectedDemand qs base smallA bucket cb'=true := by
          apply List.any_eq_true.mpr
          exact ⟨q,hq,by simp [bit,show base+cb'+smallA≤q by omega]⟩
        have yes := detects (rejectedDemand qs base smallA bucket) up b j (cap-smallA) 0
          upSorted hb cb hbfit (by simpa only [Nat.zero_add] using bad)
        rw [high] at yes
        contradiction
  have hitA : bucketHit bucket ca'=true := by
    rw [show ca'=q-base-cb' by omega]
    exact valid
  have yes := detects (bucketHit bucket) down a j (cap-smallB) 0
    downSorted ha ca hafit (by simpa only [Nat.zero_add] using hitA)
  rw [low] at yes
  contradiction

end SparseExchangePoints

namespace SparseExchangePoints
open Finset FourthExchange FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

private def downCost : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]

set_option maxRecDepth 30000 in
private theorem downOrder : downCost.Pairwise (·≤·) := by decide +kernel
set_option maxRecDepth 30000 in
private theorem upOrder : upCost.Pairwise (·≤·) := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)

set_option maxRecDepth 30000 in
private theorem downMem : ∀ i ∈ Limits.low 50, Limits.down 50 i ∈ downCost.toFinset := by decide +kernel
set_option maxRecDepth 30000 in
private theorem upMem : ∀ i ∈ Limits.high 50, Limits.up 50 i ∈ upCost.toFinset := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem downUnique : ∀ i ∈ Limits.low 50, ∀ j ∈ Limits.low 50,
    Limits.down 50 i = Limits.down 50 j → i=j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem upUnique : ∀ i ∈ Limits.high 50, ∀ j ∈ Limits.high 50,
    Limits.up 50 i = Limits.up 50 j → i=j := by decide +kernel

/-- Propose a demand table. The two checked scans certify its sufficiency. -/
private def suggest (qs highs : List ℕ) (a : ℕ) : Array (List ℕ) := Id.run do
  let mut buckets : Array (List ℕ) := Array.replicate 8191 []
  for h in highs do
    for q in qs do
      if 140121294+h+a≤q then
        let d := q-140121294-h
        let k := d % 8191
        buckets := buckets.set! k (d :: buckets[k]!)
  return buckets

private def queries : List ℕ := [165059824,165244958,165317004,165435580,165596933,165819259,166018891,166214345,166253042,166254827,166401984,166610609,166623400,166749204,167007957,167036166,167402571,167905194,168147039,168200001,168284333,168310371,168350804,168414959,168732458,168811612,168940442,169345692,169345743,169345801,169346030,169346225,169346848,169348629,169349530,169353491,169357456,169359927,169366014,169378559,169396171,169403373,169429645,169451564,169464008,169507974,169543425,169551857,169607108,169714554,169758288,169779267,169814644,169872185,169891847,169933841,170025046,170310591,170336880,170429618,170498768,170505823,170572765,170777683,170813496,170884573,170901103,170996551,170997771,171293793,171399367,171511872,171537118,171877237,171932204,172286981,172434854,172445688,172586500,172712123,172754025,172932728,172968382,173077953,173193223,173623289,173817695,174068663,174488335,174529471,174690562,174890946,175126882,175621259,175626667,175880012,176062184,176572911,176946976,177005253,177011652,177175735,177229020,177604513,178410071,178438658,179090517,179286349,179649738,180408421,180409173,180734266,180791765,180804259,180908272,181293068,181378260,181481801,181626080,181741282,181741333,181741391,181741620,181741815,181742438,181744219,181745120,181749081,181753046,181755517,181761604,181774149,181791761,181798963,181825235,181847154,181859598,181903564,181939015,182002698,182110144,182164929,182174857,182210234,182287437,182290770,182329431,182420636,182758756,182825208,182940718,182946879,182968355,183209086,183296693,183325370,183401526,183479165,183771144,183794957,183907462,184156150,184272827,184634543,184682571,184982090,185004208,185065451,185446156,185464313,185473543,185805190,185854953,185883707,186018879,186213285,186452125,186458544,187199660,187286536,187522472,187522642,188016849,188188243,188188294,188188352,188188581,188188776,188189399,188191180,188192081,188196042,188200007,188202478,188208565,188221110,188238722,188245924,188272196,188275602,188294115,188306559,188350525,188385976,188391003,188449659,188542353,188557105,188621818,188657195,188734398,188776392,188833302,188867597,189272169,189280476,189415316,189472226,189656047,189743654]
private def permitted : List ℕ := [178650587]

set_option maxRecDepth 30000 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+49622360 := by decide +kernel
set_option maxRecDepth 30000 in
private theorem qAbove : ∀ q ∈ queries, 140121294<q := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table1 : Array (List ℕ) := eval% suggest queries [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671] 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp1 : scan (rejectedDemand queries 140121294 0 table1) upCost 1 49622360 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown1 : scan (bucketHit table1) downCost 1 47140179 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 49622360 1 0 2482181 downCost upCost queries table1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181] : List ℕ).toFinset upCost.toFinset 1 2482181 2482181
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp1
  · exact checkDown1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table2 : Array (List ℕ) := eval% suggest queries [6603297,8361131,10000066,10243480,10899589,11882415,12538524,12956918,13640249,14296358,14404835,14595853,15152370,16043770,16178707,16353687,16791305,17801604,18236036,18549139,18892145,19134882,19683953,20340062,20431488,20773817,21087597,22397391,22531651,23144926,24414000,24592843,25070109,25438312,27077247,27127438,27405303,28417691,28575355,28835081,29044238,29322890,30056626,30501500,30717430,30802072,31373539,31814460,32140435,32684421,33340530,33430868,33696809,33898269,34352918,34878785,35397859,35626320,35780618,36410247,36436727,36845776,37593311,37858164,38441390,38494056,38605699,39608832,39941973,40080325,40689508,41575823,41838159,42167661,42588211,43720508,43806596,44376617,44672020,45564430,46433946,47446779,47879253,47881863,48102888,48629398,48836034,48891641] 460808

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp2 : scan (rejectedDemand queries 140121294 460808 table2) upCost 2 49161552 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown2 : scan (bucketHit table2) downCost 2 43019063 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 49622360 2 460808 6603297 downCost upCost queries table2 downOrder upOrder qBound
  · exact floor ([0,460808] : List ℕ).toFinset downCost.toFinset 2 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116] : List ℕ).toFinset upCost.toFinset 2 4121116 6603297
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp2
  · exact checkDown2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table3 : Array (List ℕ) := eval% suggest queries [12482247,14364596,15020705,16122430,16778539,17078034,17761365,18417474,18525951,18660888,18835868,19273486,20283785,20299823,20474803,20718217,21031320,21374326,21922720,22057657,22166134,22357152,22670255,22822243,22913669,23013261,23255998,23569778,23805069,24114986,24461178,24552604,24771095,24879572,25013832,25208713,25562903,25627107,26219012,26310438,26518507,26652767,26653444,26896181,26966547,27075024,27266042,27552290,28101361,28276341,28535116,28713959,28848896,29023876,29191225,29559428,29609619,30158690,30292950,30471793,30814799,30906225,30949059,31057536,31248554,31317262,31526419,31562334,31805071,32354142,32538807,32696471,32831408,32956197,33006388,33010251,33199611,33284253,33444006,33855720,34296641,34454305,34622616,34838546,34888737,34923188,35067580,35166602,35201840,35494655,35544846,35822711,35913049,35935576,36178990,36336654,36380450,36596380,36805537,36835099,36992763,37084189,37252489,37360966,37461646,37551984,37740298,37817925,37880040,38019385,38108501,38262799,38474034,38563371,38892428,38918908,38999901,39050092,39134838,39219480,39309818,39327957,39518975,39575759,39747436,39797627,39901734,40075492,40231868,40340345,40531363,40557843,40757735,40966892,40976237,41087880,41101829,41192167,41245544,41276809,41505270,41659568,41714427,41848276,41979280,42091013,42114217,42289197,42315677,42424154,42562506,42615172,42640084,42724726,42726815,43159158,43171689,43296193,43387619,43472261,43729948,43737114,43815267,44043728,44058004,44063089,44171546,44198026,44320340,44373006,44484649,44607075,44810624,44827655,45070392,45263184,45353522,45354610,45487782,45619463,45696939,45820923,45959275,46010719,46101057,46202689,46255355,46275572,46288777,46366998,46568458,46709327,46858798,46911464,47023107,47154201,47320513,47370131] 2236254

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp3 : scan (rejectedDemand queries 140121294 2236254 table3) upCost 3 47386106 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown3 : scan (bucketHit table3) downCost 3 37140113 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 49622360 3 2236254 12482247 downCost upCost queries table3 downOrder upOrder qBound
  · exact floor ([0,460808,1775446] : List ℕ).toFinset downCost.toFinset 3 1775446 2236254
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp3
  · exact checkDown3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table4 : Array (List ℕ) := eval% suggest queries [20243546,20899655,22782004,22956984,24404901,24539838,24839333,25152436,25495442,26178773,26287250,26597167,26943359,27034785,27253276,27690894,28045084,28236102,28701193,28792619,28892211,29000688,29134948,29135625,29448728,29684019,29748223,30340128,30431554,30583542,30758522,30774560,31017297,31087663,31196140,31331077,31506057,31673406,32222477,32397457,32532394,32640871,32775131,32953974,32970012,33144992,33296980,33388406,33431240,33730735,33980311,34044515,34279806,34414066,34592909,34727846,34836323,34935915,35027341,35070175,35178652,35313589,35438378,35488569,35492432,35683450,35926187,36037640,36475258,36693749,36785175,36936486,36952524,37127504,37131367,37320727,37370918,37405369,37441284,37549761,37684021,37976836,38027027,38233092,38417757,38575421,38576098,38710358,38818835,38889201,39009853,39078561,39188696,39287718,39322956,39323633,39474944,39566370,39665962,39734670,39943827,40034165,40222479,40300106,40457770,40501566,40717496,40767687,40771550,40946530,40956215,41045552,41113879,41205305,41373605,41423796,41482082,41532273,41617019,41701661,41791999,41861414,42001156,42057940,42215604,42229617,42279808,42383915,42684487,42714049,42828879,42871713,42963139,43013544,43040024,43171208,43239916,43255954,43306145,43340596,43430934,43449073,43484988,43584010,43619248,43674348,43696875,43727725,43758990,43918743,43987451,44141749,44196608,44330457,44352984,44461461,44596398,44754062,44771378] 4833521

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp4 : scan (rejectedDemand queries 140121294 4833521 table4) upCost 4 44788839 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown4 : scan (bucketHit table4) downCost 4 29378814 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 49622360 4 4833521 20243546 downCost upCost queries table4 downOrder upOrder qBound
  · exact floor ([0,460808,1775446,2597267] : List ℕ).toFinset downCost.toFinset 4 2597267 4833521
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp4
  · exact checkDown4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table5 : Array (List ℕ) := eval% suggest queries [28660954,30718283,31374392,32166200,32822309,32913735,33256741,33569844,34704658,34879638,35014575,35452193,35627173,36462492,36653510,36761987,36896247,37075090,37210027,37418096,37509522,37552356,38101427,38165631,38519821,38848962,38957439,39175930,39267356,39434705,39609685,39613548,39923465,40158756,40715273,40814865,40906291,41057602,41058279,41192539,41371382,41492034,41562400,41670877] 7825874

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 140121294 7825874 table5) upCost 5 41796486 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown5 : scan (bucketHit table5) downCost 5 20961406 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 49622360 5 7825874 28660954 downCost upCost queries table5 downOrder upOrder qBound
  · exact floor ([0,460808,1775446,2597267,2992353] : List ℕ).toFinset downCost.toFinset 5 2992353 7825874
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp5
  · exact checkDown5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem notReach (q : ℕ) (hq : q∈queries) : ¬ FourthRep.Reach 50 q := by
  intro yes
  have qo := qBound q hq
  have large := qAbove q hq
  have check : Limits.checkBounds 50 5 (140121294+49622360)=true := by decide +kernel
  have yes' := (ThinIndex.iff_index 50 q).mp yes
  obtain ⟨a,ha,b,hb,size,lim,eq⟩ := (Limits.bounded 50 5 _ q check qo).mp yes'
  let x := a.image (Limits.down 50)
  let y := b.image (Limits.up 50)
  have ia : Set.InjOn (Limits.down 50) ↑a := by
    intro i hi j hj ij
    exact downUnique i (ha hi) j (ha hj) ij
  have ib : Set.InjOn (Limits.up 50) ↑b := by
    intro i hi j hj ij
    exact upUnique i (hb hi) j (hb hj) ij
  have xc : x.card=b.card := (Finset.card_image_of_injOn ia).trans size
  have yc : y.card=b.card := Finset.card_image_of_injOn ib
  have xs : x ⊆ downCost.toFinset := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact downMem j (ha hj)
  have ys : y ⊆ upCost.toFinset := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact upMem j (hb hj)
  have init : Limits.initial 50 = 140121294 := by decide +kernel
  have total : q = 140121294+(∑ i ∈ x,i)+(∑ i ∈ y,i) := by
    simpa only [x,y,Finset.sum_image ia,Finset.sum_image ib,init] using eq
  have cases : b.card=0 ∨ b.card=1 ∨ b.card=2 ∨ b.card=3 ∨ b.card=4 ∨ b.card=5 := by omega
  rcases cases with z | c1 | c2 | c3 | c4 | c5
  · have xz := Finset.card_eq_zero.mp (xc.trans z)
    have yz := Finset.card_eq_zero.mp (yc.trans z)
    simp [xz,yz] at total
    omega
  · exact row1 x y xs ys (xc.trans c1) (yc.trans c1) hq total
  · exact row2 x y xs ys (xc.trans c2) (yc.trans c2) hq total
  · exact row3 x y xs ys (xc.trans c3) (yc.trans c3) hq total
  · exact row4 x y xs ys (xc.trans c4) (yc.trans c4) hq total
  · exact row5 x y xs ys (xc.trans c5) (yc.trans c5) hq total

open FourthRep

private theorem lower_weight {k q t : ℕ} (rep : Reach k q)
    (small_card : (primes t).card ≤ k) :
    (∑ p ∈ primes t, weight p) ≤ q := by
  obtain ⟨s,hs,card,sum⟩ := rep
  have left : ∀ p ∈ primes t, weight p≤weight t := by
    intro p hp
    have range := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 4)
  have right : ∀ p ∈ s \ primes t, weight t≤weight p := by
    intro p hp
    have present := Finset.mem_sdiff.mp hp
    have good := (Finset.mem_filter.mp (hs present.1)).2
    have ge : t≤p := by
      by_contra! h
      exact present.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,good⟩)
    exact Nat.div_le_div_right (Nat.pow_le_pow_left ge 4)
  have compared := minimum_sum (primes t) s weight (weight t) left right (by simpa only [card] using small_card)
  simpa only [sum] using compared

set_option maxRecDepth 10000 in
private theorem first62 : (primes 317).card=62 ∧
    (∑ p ∈ primes 317, weight p)=462987420 := by decide +kernel

private theorem no_large {k q : ℕ} (size : 62≤k) (below : q<236760139) : ¬ Reach k q := by
  intro yes
  have need := lower_weight (t:=317) yes (by rw [first62.1]; exact size)
  rw [first62.2] at need
  omega

private theorem class66 (q : ℕ) (inside : q<236760139) :
    BRep (240*q+66) ↔ FourthRep.Reach 50 q := by
  have bound : 240*q+66≤B := by change 240*q+66≤340250525752; omega
  rw [rep_iff bound]
  constructor
  · rintro ⟨e,he,k,hk,t,ht,eq,hit⟩
    simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at he
    have shape : (k=50 ∧ t=q) ∨ (62≤k ∧ t≤q) := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rcases shape with ⟨rfl,rfl⟩ | ⟨size,below⟩
    · exact hit
    · exact (no_large size (by omega) hit).elim
  · intro hit
    exact ⟨16,by decide,50,by decide,q,(by change q≤1417710523; omega),by omega,hit⟩



private def relevant : Finset ℕ := (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)).filter (fun q => 165000000≤q ∧ q<190000000)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def covers : (relevant.toList.all (fun q => permitted.contains q || queries.contains q)) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private theorem permittedCount : permitted.toFinset.card = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro seen sub good
  have subset : seen ⊆ permitted.toFinset := by
    intro q h
    obtain ⟨lo,hi,rep⟩ := good q h
    have r : q∈relevant := mem_filter.mpr ⟨sub h, lo, hi⟩
    have c := List.all_eq_true.mp covers q (Finset.mem_toList.mpr r)
    rcases Bool.or_eq_true_iff.mp c with yes | no
    · exact List.mem_toFinset.mpr (List.contains_iff_mem.mp yes)
    · have bound : q<236760139 := by omega
      exact False.elim (notReach q (List.contains_iff_mem.mp no) ((class66 q bound).mp rep))
  exact (Finset.card_le_card subset).trans (Nat.le_of_eq permittedCount)

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := SparseExchangePoints.answer
