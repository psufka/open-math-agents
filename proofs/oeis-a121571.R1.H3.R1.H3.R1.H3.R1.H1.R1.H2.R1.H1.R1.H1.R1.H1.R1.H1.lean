import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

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


namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount

namespace FourthQuotientCount.DAG.Audit.Data
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace Index81
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
namespace PrimeImageBlocks
def valid (b len : ℕ) (options : List ℕ) := (List.range len).all (fun x =>
  let p := b+x
  options.any (fun j => decide (j < 132 ∧ atPrime j=p)) || decide (p < 7 ∨ ¬p.Prime))

theorem covers {b len p : ℕ} (options : List ℕ) (checked : valid b len options=true)
    (lo : b ≤ p) (hi : p < b+len) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, atPrime j=p := by
  have flag := List.all_eq_true.mp checked (p-b) (List.mem_range.mpr (by omega))
  rw [show b+(p-b)=p by omega] at flag
  rw [Bool.or_eq_true] at flag
  rcases flag with yes | impossible
  · obtain ⟨j,_,h⟩ := List.any_eq_true.mp yes
    obtain ⟨small,right⟩ := of_decide_eq_true h
    exact ⟨j,small,right⟩
  · rcases of_decide_eq_true impossible with less | composite
    · omega
    · exact (composite prime).elim

theorem b0 {p : ℕ} (lo : 0 ≤ p) (hi : p < 32) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=0) (len:=32) [0,1,2,3,4,5,6,7] (by decide +kernel) lo hi large prime

theorem b32 {p : ℕ} (lo : 32 ≤ p) (hi : p < 64) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=32) (len:=32) [8,9,10,11,12,13,14] (by decide +kernel) lo hi large prime

theorem b64 {p : ℕ} (lo : 64 ≤ p) (hi : p < 96) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=64) (len:=32) [15,16,17,18,19,20] (by decide +kernel) lo hi large prime

theorem b96 {p : ℕ} (lo : 96 ≤ p) (hi : p < 128) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=96) (len:=32) [21,22,23,24,25,26,27] (by decide +kernel) lo hi large prime

theorem b128 {p : ℕ} (lo : 128 ≤ p) (hi : p < 160) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=128) (len:=32) [28,29,30,31,32,33] (by decide +kernel) lo hi large prime

theorem b160 {p : ℕ} (lo : 160 ≤ p) (hi : p < 192) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=160) (len:=32) [34,35,36,37,38,39] (by decide +kernel) lo hi large prime

theorem b192 {p : ℕ} (lo : 192 ≤ p) (hi : p < 224) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=192) (len:=32) [40,41,42,43,44] (by decide +kernel) lo hi large prime

theorem b224 {p : ℕ} (lo : 224 ≤ p) (hi : p < 256) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=224) (len:=32) [45,46,47,48,49,50] (by decide +kernel) lo hi large prime

theorem b256 {p : ℕ} (lo : 256 ≤ p) (hi : p < 288) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=256) (len:=32) [51,52,53,54,55,56,57] (by decide +kernel) lo hi large prime

theorem b288 {p : ℕ} (lo : 288 ≤ p) (hi : p < 320) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=288) (len:=32) [58,59,60,61,62] (by decide +kernel) lo hi large prime

theorem b320 {p : ℕ} (lo : 320 ≤ p) (hi : p < 352) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=320) (len:=32) [63,64,65,66] (by decide +kernel) lo hi large prime

theorem b352 {p : ℕ} (lo : 352 ≤ p) (hi : p < 384) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=352) (len:=32) [67,68,69,70,71,72] (by decide +kernel) lo hi large prime

theorem b384 {p : ℕ} (lo : 384 ≤ p) (hi : p < 416) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=384) (len:=32) [73,74,75,76] (by decide +kernel) lo hi large prime

theorem b416 {p : ℕ} (lo : 416 ≤ p) (hi : p < 448) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=416) (len:=32) [77,78,79,80,81,82] (by decide +kernel) lo hi large prime

theorem b448 {p : ℕ} (lo : 448 ≤ p) (hi : p < 480) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=448) (len:=32) [83,84,85,86,87,88] (by decide +kernel) lo hi large prime

theorem b480 {p : ℕ} (lo : 480 ≤ p) (hi : p < 512) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=480) (len:=32) [89,90,91,92,93] (by decide +kernel) lo hi large prime

theorem b512 {p : ℕ} (lo : 512 ≤ p) (hi : p < 544) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=512) (len:=32) [94,95,96] (by decide +kernel) lo hi large prime

theorem b544 {p : ℕ} (lo : 544 ≤ p) (hi : p < 576) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=544) (len:=32) [97,98,99,100,101] (by decide +kernel) lo hi large prime

theorem b576 {p : ℕ} (lo : 576 ≤ p) (hi : p < 608) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=576) (len:=32) [102,103,104,105,106,107] (by decide +kernel) lo hi large prime

theorem b608 {p : ℕ} (lo : 608 ≤ p) (hi : p < 640) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=608) (len:=32) [108,109,110,111] (by decide +kernel) lo hi large prime

theorem b640 {p : ℕ} (lo : 640 ≤ p) (hi : p < 672) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=640) (len:=32) [112,113,114,115,116,117] (by decide +kernel) lo hi large prime

theorem b672 {p : ℕ} (lo : 672 ≤ p) (hi : p < 704) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=672) (len:=32) [118,119,120,121,122] (by decide +kernel) lo hi large prime

theorem b704 {p : ℕ} (lo : 704 ≤ p) (hi : p < 736) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=704) (len:=32) [123,124,125,126] (by decide +kernel) lo hi large prime

theorem b736 {p : ℕ} (lo : 736 ≤ p) (hi : p < 764) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=736) (len:=28) [127,128,129,130,131] (by decide +kernel) lo hi large prime

private theorem cover : FourthRep.primes 764 ⊆ (range 132).image atPrime := by
  intro p hp
  obtain ⟨bound,large,prime⟩ := mem_filter.mp hp
  have lim := mem_range.mp bound
  suffices existsHere : ∃ j < 132, atPrime j=p by
    obtain ⟨j,hi,eq⟩ := existsHere
    exact mem_image.mpr ⟨j,mem_range.mpr hi,eq⟩
  by_cases h0 : p < 32
  · exact PrimeImageBlocks.b0 (by omega) h0 large prime
  by_cases h32 : p < 64
  · exact PrimeImageBlocks.b32 (by omega) h32 large prime
  by_cases h64 : p < 96
  · exact PrimeImageBlocks.b64 (by omega) h64 large prime
  by_cases h96 : p < 128
  · exact PrimeImageBlocks.b96 (by omega) h96 large prime
  by_cases h128 : p < 160
  · exact PrimeImageBlocks.b128 (by omega) h128 large prime
  by_cases h160 : p < 192
  · exact PrimeImageBlocks.b160 (by omega) h160 large prime
  by_cases h192 : p < 224
  · exact PrimeImageBlocks.b192 (by omega) h192 large prime
  by_cases h224 : p < 256
  · exact PrimeImageBlocks.b224 (by omega) h224 large prime
  by_cases h256 : p < 288
  · exact PrimeImageBlocks.b256 (by omega) h256 large prime
  by_cases h288 : p < 320
  · exact PrimeImageBlocks.b288 (by omega) h288 large prime
  by_cases h320 : p < 352
  · exact PrimeImageBlocks.b320 (by omega) h320 large prime
  by_cases h352 : p < 384
  · exact PrimeImageBlocks.b352 (by omega) h352 large prime
  by_cases h384 : p < 416
  · exact PrimeImageBlocks.b384 (by omega) h384 large prime
  by_cases h416 : p < 448
  · exact PrimeImageBlocks.b416 (by omega) h416 large prime
  by_cases h448 : p < 480
  · exact PrimeImageBlocks.b448 (by omega) h448 large prime
  by_cases h480 : p < 512
  · exact PrimeImageBlocks.b480 (by omega) h480 large prime
  by_cases h512 : p < 544
  · exact PrimeImageBlocks.b512 (by omega) h512 large prime
  by_cases h544 : p < 576
  · exact PrimeImageBlocks.b544 (by omega) h544 large prime
  by_cases h576 : p < 608
  · exact PrimeImageBlocks.b576 (by omega) h576 large prime
  by_cases h608 : p < 640
  · exact PrimeImageBlocks.b608 (by omega) h608 large prime
  by_cases h640 : p < 672
  · exact PrimeImageBlocks.b640 (by omega) h640 large prime
  by_cases h672 : p < 704
  · exact PrimeImageBlocks.b672 (by omega) h672 large prime
  by_cases h704 : p < 736
  · exact PrimeImageBlocks.b704 (by omega) h704 large prime
  exact PrimeImageBlocks.b736 (by omega) lim large prime

end PrimeImageBlocks

private theorem primeImageGood0 :
    ∀ i ∈ range 12,
      atPrime (0+i) < 764 ∧ 7 ≤ atPrime (0+i) ∧ (atPrime (0+i)).Prime := by
  decide +kernel

private theorem primeImageGood12 :
    ∀ i ∈ range 12,
      atPrime (12+i) < 764 ∧ 7 ≤ atPrime (12+i) ∧ (atPrime (12+i)).Prime := by
  decide +kernel

private theorem primeImageGood24 :
    ∀ i ∈ range 12,
      atPrime (24+i) < 764 ∧ 7 ≤ atPrime (24+i) ∧ (atPrime (24+i)).Prime := by
  decide +kernel

private theorem primeImageGood36 :
    ∀ i ∈ range 12,
      atPrime (36+i) < 764 ∧ 7 ≤ atPrime (36+i) ∧ (atPrime (36+i)).Prime := by
  decide +kernel

private theorem primeImageGood48 :
    ∀ i ∈ range 12,
      atPrime (48+i) < 764 ∧ 7 ≤ atPrime (48+i) ∧ (atPrime (48+i)).Prime := by
  decide +kernel

private theorem primeImageGood60 :
    ∀ i ∈ range 12,
      atPrime (60+i) < 764 ∧ 7 ≤ atPrime (60+i) ∧ (atPrime (60+i)).Prime := by
  decide +kernel

private theorem primeImageGood72 :
    ∀ i ∈ range 12,
      atPrime (72+i) < 764 ∧ 7 ≤ atPrime (72+i) ∧ (atPrime (72+i)).Prime := by
  decide +kernel

private theorem primeImageGood84 :
    ∀ i ∈ range 12,
      atPrime (84+i) < 764 ∧ 7 ≤ atPrime (84+i) ∧ (atPrime (84+i)).Prime := by
  decide +kernel

private theorem primeImageGood96 :
    ∀ i ∈ range 12,
      atPrime (96+i) < 764 ∧ 7 ≤ atPrime (96+i) ∧ (atPrime (96+i)).Prime := by
  decide +kernel

private theorem primeImageGood108 :
    ∀ i ∈ range 12,
      atPrime (108+i) < 764 ∧ 7 ≤ atPrime (108+i) ∧ (atPrime (108+i)).Prime := by
  decide +kernel

private theorem primeImageGood120 :
    ∀ i ∈ range 12,
      atPrime (120+i) < 764 ∧ 7 ≤ atPrime (120+i) ∧ (atPrime (120+i)).Prime := by
  decide +kernel

private theorem primeImageGood (i : ℕ) (hi : i < 132) :
    atPrime i < 764 ∧ 7 ≤ atPrime i ∧ (atPrime i).Prime := by
  by_cases next0 : i < 12
  · have h := primeImageGood0 (i-0) (mem_range.mpr (by omega))
    rwa [show 0+(i-0)=i by omega] at h
  by_cases next12 : i < 24
  · have h := primeImageGood12 (i-12) (mem_range.mpr (by omega))
    rwa [show 12+(i-12)=i by omega] at h
  by_cases next24 : i < 36
  · have h := primeImageGood24 (i-24) (mem_range.mpr (by omega))
    rwa [show 24+(i-24)=i by omega] at h
  by_cases next36 : i < 48
  · have h := primeImageGood36 (i-36) (mem_range.mpr (by omega))
    rwa [show 36+(i-36)=i by omega] at h
  by_cases next48 : i < 60
  · have h := primeImageGood48 (i-48) (mem_range.mpr (by omega))
    rwa [show 48+(i-48)=i by omega] at h
  by_cases next60 : i < 72
  · have h := primeImageGood60 (i-60) (mem_range.mpr (by omega))
    rwa [show 60+(i-60)=i by omega] at h
  by_cases next72 : i < 84
  · have h := primeImageGood72 (i-72) (mem_range.mpr (by omega))
    rwa [show 72+(i-72)=i by omega] at h
  by_cases next84 : i < 96
  · have h := primeImageGood84 (i-84) (mem_range.mpr (by omega))
    rwa [show 84+(i-84)=i by omega] at h
  by_cases next96 : i < 108
  · have h := primeImageGood96 (i-96) (mem_range.mpr (by omega))
    rwa [show 96+(i-96)=i by omega] at h
  by_cases next108 : i < 120
  · have h := primeImageGood108 (i-108) (mem_range.mpr (by omega))
    rwa [show 108+(i-108)=i by omega] at h
  have h := primeImageGood120 (i-120) (mem_range.mpr (by omega))
  rwa [show 120+(i-120)=i by omega] at h

private theorem prime_image :
    (range 132).image atPrime = FourthRep.primes 764 := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨bound, large, prime⟩ := primeImageGood i (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr bound, large, prime⟩
  · intro hp
    exact PrimeImageBlocks.cover hp

private theorem prime_index_injective : Set.InjOn atPrime (↑(range 132) : Set ℕ) := by
  have checked : (List.range 131).all (fun j => decide (atPrime j < atPrime (j+1))) = true := by
    decide +kernel
  have increasing : StrictMono (fun j : Fin 132 => atPrime j.val) :=
    Fin.strictMono_iff_lt_succ.mpr fun j =>
      of_decide_eq_true (List.all_eq_true.mp checked j.val (List.mem_range.mpr j.isLt))
  intro i hi j hj same
  have eq : (⟨i,mem_range.mp hi⟩ : Fin 132) = ⟨j,mem_range.mp hj⟩ := increasing.injective same
  exact congrArg Fin.val eq

set_option maxRecDepth 20000 in
theorem index_iff (k q : ℕ) :
    FourthRep.Reach k q ↔ Reach weight (range 132) k q := by
  constructor
  · rintro ⟨s,sub,count,total⟩
    let t := (range 132).filter (fun i => atPrime i ∈ s)
    have within : t ⊆ range 132 := filter_subset _ _
    have image : t.image atPrime = s := by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        have inImage : p ∈ (range 132).image atPrime := by rw [prime_image]; exact sub hp
        obtain ⟨idx, idxRange, idxEq⟩ := Finset.mem_image.mp inImage
        have inS : atPrime idx ∈ s := idxEq.symm ▸ hp
        have idxT : idx ∈ t := Finset.mem_filter.mpr
          (show idx ∈ range 132 ∧ atPrime idx ∈ s from ⟨idxRange,inS⟩)
        exact Finset.mem_image.mpr ⟨idx,idxT,idxEq⟩
    have inj : Set.InjOn atPrime ↑t :=
      fun _ hi _ hj eq => prime_index_injective (within hi) (within hj) eq
    rw [← image,card_image_of_injOn inj] at count
    rw [← image,sum_image (by intro i hi j hj eq; exact inj hi hj eq)] at total
    exact ⟨t,within,count,total⟩
  · rintro ⟨s,sub,count,total⟩
    have inj : Set.InjOn atPrime ↑s :=
      fun _ hi _ hj eq => prime_index_injective (sub hi) (sub hj) eq
    refine ⟨s.image atPrime, ?_, ?_, ?_⟩
    · rw [← prime_image]
      exact image_subset_image sub
    · rwa [card_image_of_injOn inj]
    · rw [sum_image (by intro i hi j hj eq; exact inj hi hj eq)]
      exact total

end Index81

namespace Sparse85
open Finset
open scoped Classical
open FourthQuotientCount.DAG.Audit.Data

open FourthRep in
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


private theorem narrow_index (w : ℕ → ℕ) (n cap q : ℕ)
    (le : n≤132) (bounded : q≤cap)
    (wide : ∀ i ∈ range 132 \ range n, cap<w i) :
    FourthQuotientCount.Reach w (range n) 4 q ↔ FourthQuotientCount.Reach w (range 132) 4 q := by
  constructor
  · rintro ⟨s,inside,card,exactSum⟩
    exact ⟨s,inside.trans (Finset.range_mono le),card,exactSum⟩
  · rintro ⟨s,inside,card,exactSum⟩
    refine ⟨s,?_,card,exactSum⟩
    intro i hi
    by_contra' outside
    have large := wide i (mem_sdiff.mpr ⟨inside hi,outside⟩)
    have small : w i ≤ ∑ j ∈ s, w j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    omega

private def emit (w : ℕ → ℕ) (a b : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | _, 0, s => if a ≤ s ∧ s < b then [s] else []
  | [], _+1, _ => []
  | x::xs, k+1, s =>
    (if s+w x < b then emit w a b xs k (s+w x) else []) ++ emit w a b xs (k+1) s

private theorem emit_zero (w : ℕ → ℕ) (a b q : ℕ) (xs : List ℕ) (s : ℕ) :
    q∈emit w a b xs 0 s ↔
      ∃ ys, List.Sublist ys xs ∧ ys.length=0 ∧ q=s+(ys.map w).sum ∧ a≤q ∧ q<b := by
  have rule : emit w a b xs 0 s = (if a≤s ∧ s<b then [s] else []) := by
    cases xs <;> rfl
  rw [rule]
  constructor
  · intro mem
    split at mem
    next h =>
      have same : q=s := by simpa using mem
      exact ⟨[],List.nil_sublist _,rfl,by simpa using same,same.symm ▸ h.1,same.symm ▸ h.2⟩
    next h => simp at mem
  · rintro ⟨ys,sub,len,total,lo,hi⟩
    have empty : ys=[] := List.eq_nil_of_length_eq_zero len
    subst ys
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at total
    subst q
    simp [lo,hi]

private theorem emit_mem (w : ℕ → ℕ) (a b q : ℕ) (xs : List ℕ) (k s : ℕ) :
    q ∈ emit w a b xs k s ↔
      ∃ ys, List.Sublist ys xs ∧ ys.length=k ∧ q=s+(ys.map w).sum ∧ a≤q ∧ q<b := by
  induction xs generalizing k s with
  | nil =>
    cases k with
    | zero => exact emit_zero w a b q [] s
    | succ k => simp [emit]
  | cons x xs ih =>
    cases k with
    | zero => exact emit_zero w a b q (x::xs) s
    | succ k =>
      rw [emit,List.mem_append]
      constructor
      · rintro (take | skip)
        · split at take
          · obtain ⟨ys,sub,len,total,lo,hi⟩ := (ih k (s+w x)).mp take
            exact ⟨x::ys,sub.cons_cons _,by simp [len],by simpa [Nat.add_assoc] using total,lo,hi⟩
          · simp at take
        · obtain ⟨ys,sub,len,total,lo,hi⟩ := (ih (k+1) s).mp skip
          exact ⟨ys,sub.cons _,len,total,lo,hi⟩
      · rintro ⟨ys,sub,len,total,lo,hi⟩
        rcases List.sublist_cons_iff.mp sub with skip | ⟨zs,rfl,take⟩
        · exact Or.inr ((ih (k+1) s).mpr ⟨ys,skip,len,total,lo,hi⟩)
        · simp only [List.length_cons,Nat.succ.injEq,List.map_cons,List.sum_cons] at len total
          have within : s+w x < b := by omega
          exact Or.inl (by
            simp only [if_pos within]
            exact (ih k (s+w x)).mpr ⟨zs,take,len,by omega,lo,hi⟩)

private def firstPiece (w : ℕ → ℕ) (a b : ℕ) (i n : ℕ) :=
  if w i < b then emit w a b (List.range' (i+1) n) 3 (w i) else []

private theorem pieces (w : ℕ → ℕ) (a b i n : ℕ) :
    emit w a b (List.range' i n) 4 0 =
      ((List.range n).map (fun j => firstPiece w a b (i+j) (n-(j+1)))).flatten := by
  induction n generalizing i with
  | zero => simp [emit]
  | succ n ih =>
    rw [List.range'_succ,emit]
    rw [List.range_succ_eq_map,List.map_cons,List.flatten_cons,ih]
    simp only [firstPiece,Nat.add_zero,Nat.succ_sub_succ_eq_sub,List.map_map,Function.comp_def]
    simp [Nat.succ_eq_add_one,Nat.add_comm,Nat.add_left_comm]

private theorem reaches_list (w : ℕ → ℕ) (n q : ℕ) :
    (∃ ys, List.Sublist ys (List.range n) ∧ ys.length=4 ∧ q=(ys.map w).sum) ↔
      FourthQuotientCount.Reach w (range n) 4 q := by
  constructor
  · rintro ⟨ys,sub,len,total⟩
    have noDup := List.nodup_range.sublist sub
    refine ⟨ys.toFinset,?_,by rw [List.toFinset_card_of_nodup noDup,len],?_⟩
    · intro i h
      exact Finset.mem_range.mpr (List.mem_range.mp (sub.subset (List.mem_toFinset.mp h)))
    · rw [List.sum_toFinset _ noDup,←total]
  · rintro ⟨s,inRange,card,total⟩
    let ys := (List.range n).filter fun i => decide (i∈s)
    have sub : List.Sublist ys (List.range n) := List.filter_sublist
    have noDup := List.nodup_range.sublist sub
    have exact : ys.toFinset=s := by
      ext i
      simp only [ys,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨Finset.mem_range.mp (inRange h),h⟩⟩
    have len := List.toFinset_card_of_nodup noDup
    have sum := List.sum_toFinset w noDup
    rw [exact,card] at len
    rw [exact,total] at sum
    exact ⟨ys,sub,len.symm,sum⟩
private def smallCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ∈ xs then smallCount xs else smallCount xs + 1

private theorem smallCount_eq (xs : List ℕ) : smallCount xs = xs.toFinset.card := by
  induction xs with
  | nil => simp [smallCount]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have mem : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      simp [smallCount, h, ih, Finset.insert_eq_of_mem mem]
    · have absent : x ∉ xs.toFinset := fun m => h (List.mem_toFinset.mp m)
      simp [smallCount, h, ih, Finset.card_insert_of_notMem absent]

private def half (k : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => x.testBit k == b

private theorem half_mem (k : ℕ) (b : Bool) (xs : List ℕ) (x : ℕ) :
    x ∈ (half k b xs).toFinset ↔ x ∈ xs ∧ x.testBit k = b := by
  simp [half]

private def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

private theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
  induction k generalizing xs with
  | zero => exact smallCount_eq xs
  | succ k ih =>
    have disj : Disjoint (half k false xs).toFinset (half k true xs).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have l := ((half_mem k false xs x).mp hl).2
      have r := ((half_mem k true xs x).mp hr).2
      simp [l] at r
    have cover : (half k false xs).toFinset ∪ (half k true xs).toFinset = xs.toFinset := by
      ext x
      rw [Finset.mem_union, half_mem, half_mem, List.mem_toFinset]
      cases x.testBit k <;> simp
    change tally k (half k false xs) + tally k (half k true xs) = _
    rw [ih, ih, ← Finset.card_union_of_disjoint disj, cover]
private theorem complement_count (U S T : Finset ℕ) (P : ℕ → Prop)
    (hS : ∀ q, q ∈ S ↔ q ∈ U ∧ P q)
    (hT : ∀ q, q ∈ T ↔ q ∈ U ∧ ¬ P q)
    (size missing : ℕ) (total : U.card = size+missing) (known : S.card = size) :
    T.card = missing := by
  have subset : S ⊆ U := fun q h => ((hS q).mp h).1
  have diff : T = U \ S := by
    ext q
    rw [hT,Finset.mem_sdiff,hS]
    by_cases member : q ∈ U <;> simp [member]
  rw [diff]
  have cards := Finset.card_sdiff_add_card_eq_card subset
  omega

private def chunk000 : List ℕ := [864065911,864081901,864046443,864047041,864085039,864074669,864073486,864046718,864035106]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk000Fits :
    firstPiece weight 864026624 864092160 0 118 = chunk000 := by decide +kernel
private def chunk001 : List ℕ := [864065962,864081952,864046494,864047092,864085090,864074720,864073537,864046769,864035157]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk001Fits :
    firstPiece weight 864026624 864092160 1 117 = chunk001 := by decide +kernel
private def chunk002 : List ℕ := [864066020,864082010,864046552,864047150,864085148,864074778,864073595,864046827,864035215]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk002Fits :
    firstPiece weight 864026624 864092160 2 116 = chunk002 := by decide +kernel
private def chunk003 : List ℕ := [864066249,864082239,864046781,864047379,864085377,864075007,864073824,864047056,864035444]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk003Fits :
    firstPiece weight 864026624 864092160 3 115 = chunk003 := by decide +kernel
private def chunk004 : List ℕ := [864066444,864082434,864046976,864047574,864085572,864075202,864074019,864047251,864035639]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk004Fits :
    firstPiece weight 864026624 864092160 4 114 = chunk004 := by decide +kernel
private def chunk005 : List ℕ := [864067067,864083057,864047599,864048197,864086195,864075825,864074642,864047874,864036262]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk005Fits :
    firstPiece weight 864026624 864092160 5 113 = chunk005 := by decide +kernel
private def chunk006 : List ℕ := [864068848,864084838,864049380,864049978,864087976,864077606,864076423,864049655,864038043]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk006Fits :
    firstPiece weight 864026624 864092160 6 112 = chunk006 := by decide +kernel
private def chunk007 : List ℕ := [864069749,864085739,864050281,864050879,864088877,864078507,864077324,864050556,864038944]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk007Fits :
    firstPiece weight 864026624 864092160 7 111 = chunk007 := by decide +kernel
private def chunk008 : List ℕ := [864029744,864073710,864089700,864054242,864054840,864082468,864081285,864054517,864042905]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk008Fits :
    firstPiece weight 864026624 864092160 8 110 = chunk008 := by decide +kernel
private def chunk009 : List ℕ := [864033709,864077675,864058207,864058805,864086433,864085250,864058482,864046870]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk009Fits :
    firstPiece weight 864026624 864092160 9 109 = chunk009 := by decide +kernel
private def chunk010 : List ℕ := [864036180,864080146,864060678,864061276,864088904,864087721,864060953,864049341]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk010Fits :
    firstPiece weight 864026624 864092160 10 108 = chunk010 := by decide +kernel
private def chunk011 : List ℕ := [864029823,864042267,864086233,864066765,864067363,864067040,864055428]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk011Fits :
    firstPiece weight 864026624 864092160 11 107 = chunk011 := by decide +kernel
private def chunk012 : List ℕ := [864042368,864054812,864079310,864079908,864079585,864067973]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk012Fits :
    firstPiece weight 864026624 864092160 12 106 = chunk012 := by decide +kernel
private def chunk013 : List ℕ := [864038061,864059980,864072424,864035096,864036861,864042185,864085585,864031753]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk013Fits :
    firstPiece weight 864026624 864092160 13 105 = chunk013 := by decide +kernel
private def chunk014 : List ℕ := [864045263,864067182,864079626,864042298,864044063,864031769,864049387,864033060,864038955]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk014Fits :
    firstPiece weight 864026624 864092160 14 104 = chunk014 := by decide +kernel
private def chunk015 : List ℕ := [864068570,864036825,864070335,864058041,864050913,864036979,864075659,864059332,864042162,864034104,864065227,864043822,864035668]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk015Fits :
    firstPiece weight 864026624 864092160 15 103 = chunk015 := by decide +kernel
private def chunk016 : List ℕ := [864090489,864058744,864079960,864072832,864058898,864028908,864081251,864064081,864056023,864087146,864065741,864057587]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk016Fits :
    firstPiece weight 864026624 864092160 16 102 = chunk016 := by decide +kernel
private def chunk017 : List ℕ := [864071188,864085276,864071342,864041352,864076525,864068467,864078185,864070031]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk017Fits :
    firstPiece weight 864026624 864092160 17 101 = chunk017 := by decide +kernel
private def chunk018 : List ℕ := [864067538,864085318,864061512,864061728]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk018Fits :
    firstPiece weight 864026624 864092160 18 100 = chunk018 := by decide +kernel
private def chunk019 : List ℕ := [864033124,864044027,864053143,864041119]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk019Fits :
    firstPiece weight 864026624 864092160 19 99 = chunk019 := by decide +kernel
private def chunk020 : List ℕ := [864052940,864026772,864059026,864055037,864085682]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk020Fits :
    firstPiece weight 864026624 864092160 20 98 = chunk020 := by decide +kernel
private def chunk021 : List ℕ := [864076563,864026739,864085398,864090630,864065491]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk021Fits :
    firstPiece weight 864026624 864092160 21 97 = chunk021 := by decide +kernel
private def chunk022 : List ℕ := [864050071,864091452,864037606,864070274,864043567,864069633,864042099,864071425,864036699]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk022Fits :
    firstPiece weight 864026624 864092160 22 96 = chunk022 := by decide +kernel
private def chunk023 : List ℕ := [864043454,864085448,864048997,864072983,864056459,864045590,864033296,864078944,864077476,864072076]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk023Fits :
    firstPiece weight 864026624 864092160 23 95 = chunk023 := by decide +kernel
private def chunk024 : List ℕ := [864034995,864038160,864065281,864052758,864030784,864038373,864046584,864053343,864067534,864087994,864060731,864082182,864039047,864054062]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk024Fits :
    firstPiece weight 864026624 864092160 24 94 = chunk024 := by decide +kernel
private def chunk025 : List ℕ := [864063151,864058175,864080154,864072778,864080367,864088578,864058321,864081041]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk025Fits :
    firstPiece weight 864026624 864092160 25 93 = chunk025 := by decide +kernel
private def chunk026 : List ℕ := [864036875,864034195]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk026Fits :
    firstPiece weight 864026624 864092160 26 92 = chunk026 := by decide +kernel
private def chunk027 : List ℕ := [864060664,864057716,864079046,864090684,864046917,864091671]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk027Fits :
    firstPiece weight 864026624 864092160 27 91 = chunk027 := by decide +kernel
private def chunk028 : List ℕ := [864086330,864073398,864067855,864038272,864063691,864080169,864043926]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk028Fits :
    firstPiece weight 864026624 864092160 28 90 = chunk028 := by decide +kernel
private def chunk029 : List ℕ := [864068308,864056014,864072195,864032247,864042179,864029946,864027872,864082197,864069430,864041410]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk029Fits :
    firstPiece weight 864026624 864092160 29 89 = chunk029 := by decide +kernel
private def chunk030 : List ℕ := [864036371,864037748,864046482,864056478,864035885]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk030Fits :
    firstPiece weight 864026624 864092160 30 88 = chunk030 := by decide +kernel
private def chunk031 : List ℕ := [864042087,864043053,864075930]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk031Fits :
    firstPiece weight 864026624 864092160 31 87 = chunk031 := by decide +kernel
private def chunk032 : List ℕ := [864084211,864051671,864077737,864027674,864037843,864048610]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk032Fits :
    firstPiece weight 864026624 864092160 32 86 = chunk032 := by decide +kernel
private def chunk033 : List ℕ := [864036019,864040178,864084188,864049270]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk033Fits :
    firstPiece weight 864026624 864092160 33 85 = chunk033 := by decide +kernel
private def chunk034 : List ℕ := [864073650,864062799]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk034Fits :
    firstPiece weight 864026624 864092160 34 84 = chunk034 := by decide +kernel
private def chunk035 : List ℕ := [864064931,864088249,864075665,864045626,864031778,864084919,864082176,864049094,864084841]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk035Fits :
    firstPiece weight 864026624 864092160 35 83 = chunk035 := by decide +kernel
private def chunk036 : List ℕ := [864039981,864030482,864062423,864031091,864082425,864033970,864032275,864079476,864048332,864080176,864083665]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk036Fits :
    firstPiece weight 864026624 864092160 36 82 = chunk036 := by decide +kernel
private def chunk037 : List ℕ := [864080087,864065451,864072705,864036500]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk037Fits :
    firstPiece weight 864026624 864092160 37 81 = chunk037 := by decide +kernel
private def chunk038 : List ℕ := [864081721,864084396,864086124]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk038Fits :
    firstPiece weight 864026624 864092160 38 80 = chunk038 := by decide +kernel
private def chunk039 : List ℕ := [864068638,864043590]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk039Fits :
    firstPiece weight 864026624 864092160 39 79 = chunk039 := by decide +kernel
private def chunk040 : List ℕ := [864082819,864054463,864078945]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk040Fits :
    firstPiece weight 864026624 864092160 40 78 = chunk040 := by decide +kernel
private def chunk041 : List ℕ := [864074184,864027140,864087273,864066295,864060001,864075550]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk041Fits :
    firstPiece weight 864026624 864092160 41 77 = chunk041 := by decide +kernel
private def chunk042 : List ℕ := [864048158,864082434,864055156,864083080,864028476]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk042Fits :
    firstPiece weight 864026624 864092160 42 76 = chunk042 := by decide +kernel
private def chunk043 : List ℕ := [864041957,864037001,864029016]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk043Fits :
    firstPiece weight 864026624 864092160 43 75 = chunk043 := by decide +kernel
private def chunk044 : List ℕ := [864054661,864061214,864077939,864053949]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk044Fits :
    firstPiece weight 864026624 864092160 44 74 = chunk044 := by decide +kernel
private def chunk045 : List ℕ := [864046701,864072195,864028630,864084315]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk045Fits :
    firstPiece weight 864026624 864092160 45 73 = chunk045 := by decide +kernel
private def chunk046 : List ℕ := [864031004,864038406,864071067]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk046Fits :
    firstPiece weight 864026624 864092160 46 72 = chunk046 := by decide +kernel
private def chunk047 : List ℕ := [864068779,864083529]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk047Fits :
    firstPiece weight 864026624 864092160 47 71 = chunk047 := by decide +kernel
private def chunk048 : List ℕ := [864039788,864068427,864087688,864069589,864057876]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk048Fits :
    firstPiece weight 864026624 864092160 48 70 = chunk048 := by decide +kernel
private def chunk049 : List ℕ := [864086391,864069906,864086731,864078826]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk049Fits :
    firstPiece weight 864026624 864092160 49 69 = chunk049 := by decide +kernel
private def chunk050 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk050Fits :
    firstPiece weight 864026624 864092160 50 68 = chunk050 := by decide +kernel
private def chunk051 : List ℕ := [864088397,864075120]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk051Fits :
    firstPiece weight 864026624 864092160 51 67 = chunk051 := by decide +kernel
private def chunk052 : List ℕ := [864052096,864038818,864089852]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk052Fits :
    firstPiece weight 864026624 864092160 52 66 = chunk052 := by decide +kernel
private def chunk053 : List ℕ := [864086885,864035878]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk053Fits :
    firstPiece weight 864026624 864092160 53 65 = chunk053 := by decide +kernel
private def chunk054 : List ℕ := [864052919,864034953]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk054Fits :
    firstPiece weight 864026624 864092160 54 64 = chunk054 := by decide +kernel
private def chunk055 : List ℕ := [864047784,864065162,864053595]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk055Fits :
    firstPiece weight 864026624 864092160 55 63 = chunk055 := by decide +kernel
private def chunk056 : List ℕ := [864048502,864029530,864036608,864068358,864065117,864080258,864053300,864068093]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk056Fits :
    firstPiece weight 864026624 864092160 56 62 = chunk056 := by decide +kernel
private def chunk057 : List ℕ := [864083557,864088526,864063163]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk057Fits :
    firstPiece weight 864026624 864092160 57 61 = chunk057 := by decide +kernel
private def chunk058 : List ℕ := [864063992,864069066,864070791]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk058Fits :
    firstPiece weight 864026624 864092160 58 60 = chunk058 := by decide +kernel
private def chunk059 : List ℕ := [864078130]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk059Fits :
    firstPiece weight 864026624 864092160 59 59 = chunk059 := by decide +kernel
private def chunk060 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk060Fits :
    firstPiece weight 864026624 864092160 60 58 = chunk060 := by decide +kernel
private def chunk061 : List ℕ := [864027239,864071237,864091689,864076461]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk061Fits :
    firstPiece weight 864026624 864092160 61 57 = chunk061 := by decide +kernel
private def chunk062 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk062Fits :
    firstPiece weight 864026624 864092160 62 56 = chunk062 := by decide +kernel
private def chunk063 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk063Fits :
    firstPiece weight 864026624 864092160 63 55 = chunk063 := by decide +kernel
private def chunk064 : List ℕ := [864079980,864052918,864073047]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk064Fits :
    firstPiece weight 864026624 864092160 64 54 = chunk064 := by decide +kernel
private def chunk065 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk065Fits :
    firstPiece weight 864026624 864092160 65 53 = chunk065 := by decide +kernel
private def chunk066 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk066Fits :
    firstPiece weight 864026624 864092160 66 52 = chunk066 := by decide +kernel
private def chunk067 : List ℕ := [864083212]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk067Fits :
    firstPiece weight 864026624 864092160 67 51 = chunk067 := by decide +kernel
private def chunk068 : List ℕ := [864033968,864029452,864086600]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk068Fits :
    firstPiece weight 864026624 864092160 68 50 = chunk068 := by decide +kernel
private def chunk069 : List ℕ := [864064562,864030510]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk069Fits :
    firstPiece weight 864026624 864092160 69 49 = chunk069 := by decide +kernel
private def chunk070 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk070Fits :
    firstPiece weight 864026624 864092160 70 48 = chunk070 := by decide +kernel
private def chunk071 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk071Fits :
    firstPiece weight 864026624 864092160 71 47 = chunk071 := by decide +kernel
private def chunk072 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk072Fits :
    firstPiece weight 864026624 864092160 72 46 = chunk072 := by decide +kernel
private def chunk073 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk073Fits :
    firstPiece weight 864026624 864092160 73 45 = chunk073 := by decide +kernel
private def chunk074 : List ℕ := [864082937]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk074Fits :
    firstPiece weight 864026624 864092160 74 44 = chunk074 := by decide +kernel
private def chunk075 : List ℕ := [864081143]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk075Fits :
    firstPiece weight 864026624 864092160 75 43 = chunk075 := by decide +kernel
private def chunk076 : List ℕ := [864085033]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk076Fits :
    firstPiece weight 864026624 864092160 76 42 = chunk076 := by decide +kernel
private def chunk077 : List ℕ := [864073883]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk077Fits :
    firstPiece weight 864026624 864092160 77 41 = chunk077 := by decide +kernel
private def chunk078 : List ℕ := [864068250,864040326]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk078Fits :
    firstPiece weight 864026624 864092160 78 40 = chunk078 := by decide +kernel
private def chunk079 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk079Fits :
    firstPiece weight 864026624 864092160 79 39 = chunk079 := by decide +kernel
private def chunk080 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk080Fits :
    firstPiece weight 864026624 864092160 80 38 = chunk080 := by decide +kernel
private def chunk081 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk081Fits :
    firstPiece weight 864026624 864092160 81 37 = chunk081 := by decide +kernel
private def chunk082 : List ℕ := [864060783]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk082Fits :
    firstPiece weight 864026624 864092160 82 36 = chunk082 := by decide +kernel
private def chunk083 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk083Fits :
    firstPiece weight 864026624 864092160 83 35 = chunk083 := by decide +kernel
private def chunk084 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk084Fits :
    firstPiece weight 864026624 864092160 84 34 = chunk084 := by decide +kernel
private def chunk085 : List ℕ := [864052741]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk085Fits :
    firstPiece weight 864026624 864092160 85 33 = chunk085 := by decide +kernel
private def chunk086 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk086Fits :
    firstPiece weight 864026624 864092160 86 32 = chunk086 := by decide +kernel
private def chunk087 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk087Fits :
    firstPiece weight 864026624 864092160 87 31 = chunk087 := by decide +kernel
private def chunk088 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk088Fits :
    firstPiece weight 864026624 864092160 88 30 = chunk088 := by decide +kernel
private def chunk089 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk089Fits :
    firstPiece weight 864026624 864092160 89 29 = chunk089 := by decide +kernel
private def chunk090 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk090Fits :
    firstPiece weight 864026624 864092160 90 28 = chunk090 := by decide +kernel
private def chunk091 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk091Fits :
    firstPiece weight 864026624 864092160 91 27 = chunk091 := by decide +kernel
private def chunk092 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk092Fits :
    firstPiece weight 864026624 864092160 92 26 = chunk092 := by decide +kernel
private def chunk093 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk093Fits :
    firstPiece weight 864026624 864092160 93 25 = chunk093 := by decide +kernel
private def chunk094 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk094Fits :
    firstPiece weight 864026624 864092160 94 24 = chunk094 := by decide +kernel
private def chunk095 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk095Fits :
    firstPiece weight 864026624 864092160 95 23 = chunk095 := by decide +kernel
private def chunk096 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk096Fits :
    firstPiece weight 864026624 864092160 96 22 = chunk096 := by decide +kernel
private def chunk097 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk097Fits :
    firstPiece weight 864026624 864092160 97 21 = chunk097 := by decide +kernel
private def chunk098 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk098Fits :
    firstPiece weight 864026624 864092160 98 20 = chunk098 := by decide +kernel
private def chunk099 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk099Fits :
    firstPiece weight 864026624 864092160 99 19 = chunk099 := by decide +kernel
private def chunk100 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk100Fits :
    firstPiece weight 864026624 864092160 100 18 = chunk100 := by decide +kernel
private def chunk101 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk101Fits :
    firstPiece weight 864026624 864092160 101 17 = chunk101 := by decide +kernel
private def chunk102 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk102Fits :
    firstPiece weight 864026624 864092160 102 16 = chunk102 := by decide +kernel
private def chunk103 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk103Fits :
    firstPiece weight 864026624 864092160 103 15 = chunk103 := by decide +kernel
private def chunk104 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk104Fits :
    firstPiece weight 864026624 864092160 104 14 = chunk104 := by decide +kernel
private def chunk105 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk105Fits :
    firstPiece weight 864026624 864092160 105 13 = chunk105 := by decide +kernel
private def chunk106 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk106Fits :
    firstPiece weight 864026624 864092160 106 12 = chunk106 := by decide +kernel
private def chunk107 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk107Fits :
    firstPiece weight 864026624 864092160 107 11 = chunk107 := by decide +kernel
private def chunk108 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk108Fits :
    firstPiece weight 864026624 864092160 108 10 = chunk108 := by decide +kernel
private def chunk109 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk109Fits :
    firstPiece weight 864026624 864092160 109 9 = chunk109 := by decide +kernel
private def chunk110 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk110Fits :
    firstPiece weight 864026624 864092160 110 8 = chunk110 := by decide +kernel
private def chunk111 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk111Fits :
    firstPiece weight 864026624 864092160 111 7 = chunk111 := by decide +kernel
private def chunk112 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk112Fits :
    firstPiece weight 864026624 864092160 112 6 = chunk112 := by decide +kernel
private def chunk113 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk113Fits :
    firstPiece weight 864026624 864092160 113 5 = chunk113 := by decide +kernel
private def chunk114 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk114Fits :
    firstPiece weight 864026624 864092160 114 4 = chunk114 := by decide +kernel
private def chunk115 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk115Fits :
    firstPiece weight 864026624 864092160 115 3 = chunk115 := by decide +kernel
private def chunk116 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk116Fits :
    firstPiece weight 864026624 864092160 116 2 = chunk116 := by decide +kernel
private def chunk117 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk117Fits :
    firstPiece weight 864026624 864092160 117 1 = chunk117 := by decide +kernel
private def chunk118 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk118Fits :
    firstPiece weight 864026624 864092160 118 0 = chunk118 := by decide +kernel
private def group00 : List ℕ := chunk000 ++ chunk001 ++ chunk002 ++ chunk003 ++ chunk004 ++ chunk005 ++ chunk006 ++ chunk007
private theorem group00Fits :
    (([0,1,2,3,4,5,6,7] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group00 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk000Fits,chunk001Fits,chunk002Fits,chunk003Fits,chunk004Fits,chunk005Fits,chunk006Fits,chunk007Fits,group00] <;> rfl

private def group01 : List ℕ := chunk008 ++ chunk009 ++ chunk010 ++ chunk011 ++ chunk012 ++ chunk013 ++ chunk014 ++ chunk015
private theorem group01Fits :
    (([8,9,10,11,12,13,14,15] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group01 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk008Fits,chunk009Fits,chunk010Fits,chunk011Fits,chunk012Fits,chunk013Fits,chunk014Fits,chunk015Fits,group01] <;> rfl

private def group02 : List ℕ := chunk016 ++ chunk017 ++ chunk018 ++ chunk019 ++ chunk020 ++ chunk021 ++ chunk022 ++ chunk023
private theorem group02Fits :
    (([16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group02 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk016Fits,chunk017Fits,chunk018Fits,chunk019Fits,chunk020Fits,chunk021Fits,chunk022Fits,chunk023Fits,group02] <;> rfl

private def group03 : List ℕ := chunk024 ++ chunk025 ++ chunk026 ++ chunk027 ++ chunk028 ++ chunk029 ++ chunk030 ++ chunk031
private theorem group03Fits :
    (([24,25,26,27,28,29,30,31] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group03 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk024Fits,chunk025Fits,chunk026Fits,chunk027Fits,chunk028Fits,chunk029Fits,chunk030Fits,chunk031Fits,group03] <;> rfl

private def group04 : List ℕ := chunk032 ++ chunk033 ++ chunk034 ++ chunk035 ++ chunk036 ++ chunk037 ++ chunk038 ++ chunk039
private theorem group04Fits :
    (([32,33,34,35,36,37,38,39] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group04 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk032Fits,chunk033Fits,chunk034Fits,chunk035Fits,chunk036Fits,chunk037Fits,chunk038Fits,chunk039Fits,group04] <;> rfl

private def group05 : List ℕ := chunk040 ++ chunk041 ++ chunk042 ++ chunk043 ++ chunk044 ++ chunk045 ++ chunk046 ++ chunk047
private theorem group05Fits :
    (([40,41,42,43,44,45,46,47] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group05 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk040Fits,chunk041Fits,chunk042Fits,chunk043Fits,chunk044Fits,chunk045Fits,chunk046Fits,chunk047Fits,group05] <;> rfl

private def group06 : List ℕ := chunk048 ++ chunk049 ++ chunk050 ++ chunk051 ++ chunk052 ++ chunk053 ++ chunk054 ++ chunk055
private theorem group06Fits :
    (([48,49,50,51,52,53,54,55] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group06 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk048Fits,chunk049Fits,chunk050Fits,chunk051Fits,chunk052Fits,chunk053Fits,chunk054Fits,chunk055Fits,group06] <;> rfl

private def group07 : List ℕ := chunk056 ++ chunk057 ++ chunk058 ++ chunk059 ++ chunk060 ++ chunk061 ++ chunk062 ++ chunk063
private theorem group07Fits :
    (([56,57,58,59,60,61,62,63] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group07 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk056Fits,chunk057Fits,chunk058Fits,chunk059Fits,chunk060Fits,chunk061Fits,chunk062Fits,chunk063Fits,group07] <;> rfl

private def group08 : List ℕ := chunk064 ++ chunk065 ++ chunk066 ++ chunk067 ++ chunk068 ++ chunk069 ++ chunk070 ++ chunk071
private theorem group08Fits :
    (([64,65,66,67,68,69,70,71] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group08 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk064Fits,chunk065Fits,chunk066Fits,chunk067Fits,chunk068Fits,chunk069Fits,chunk070Fits,chunk071Fits,group08] <;> rfl

private def group09 : List ℕ := chunk072 ++ chunk073 ++ chunk074 ++ chunk075 ++ chunk076 ++ chunk077 ++ chunk078 ++ chunk079
private theorem group09Fits :
    (([72,73,74,75,76,77,78,79] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group09 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk072Fits,chunk073Fits,chunk074Fits,chunk075Fits,chunk076Fits,chunk077Fits,chunk078Fits,chunk079Fits,group09] <;> rfl

private def group10 : List ℕ := chunk080 ++ chunk081 ++ chunk082 ++ chunk083 ++ chunk084 ++ chunk085 ++ chunk086 ++ chunk087
private theorem group10Fits :
    (([80,81,82,83,84,85,86,87] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group10 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk080Fits,chunk081Fits,chunk082Fits,chunk083Fits,chunk084Fits,chunk085Fits,chunk086Fits,chunk087Fits,group10] <;> rfl

private def group11 : List ℕ := chunk088 ++ chunk089 ++ chunk090 ++ chunk091 ++ chunk092 ++ chunk093 ++ chunk094 ++ chunk095
private theorem group11Fits :
    (([88,89,90,91,92,93,94,95] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group11 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk088Fits,chunk089Fits,chunk090Fits,chunk091Fits,chunk092Fits,chunk093Fits,chunk094Fits,chunk095Fits,group11] <;> rfl

private def group12 : List ℕ := chunk096 ++ chunk097 ++ chunk098 ++ chunk099 ++ chunk100 ++ chunk101 ++ chunk102 ++ chunk103
private theorem group12Fits :
    (([96,97,98,99,100,101,102,103] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group12 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk096Fits,chunk097Fits,chunk098Fits,chunk099Fits,chunk100Fits,chunk101Fits,chunk102Fits,chunk103Fits,group12] <;> rfl

private def group13 : List ℕ := chunk104 ++ chunk105 ++ chunk106 ++ chunk107 ++ chunk108 ++ chunk109 ++ chunk110 ++ chunk111
private theorem group13Fits :
    (([104,105,106,107,108,109,110,111] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group13 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk104Fits,chunk105Fits,chunk106Fits,chunk107Fits,chunk108Fits,chunk109Fits,chunk110Fits,chunk111Fits,group13] <;> rfl

private def group14 : List ℕ := chunk112 ++ chunk113 ++ chunk114 ++ chunk115 ++ chunk116 ++ chunk117 ++ chunk118
private theorem group14Fits :
    (([112,113,114,115,116,117,118] : List ℕ).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) = group14 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk112Fits,chunk113Fits,chunk114Fits,chunk115Fits,chunk116Fits,chunk117Fits,chunk118Fits,group14] <;> rfl

private def raw : List ℕ := group00 ++ group01 ++ group02 ++ group03 ++ group04 ++ group05 ++ group06 ++ group07 ++ group08 ++ group09 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14

private def index_table : List.range 119 = [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++ [16,17,18,19,20,21,22,23] ++ [24,25,26,27,28,29,30,31] ++ [32,33,34,35,36,37,38,39] ++ [40,41,42,43,44,45,46,47] ++ [48,49,50,51,52,53,54,55] ++ [56,57,58,59,60,61,62,63] ++ [64,65,66,67,68,69,70,71] ++ [72,73,74,75,76,77,78,79] ++ [80,81,82,83,84,85,86,87] ++ [88,89,90,91,92,93,94,95] ++ [96,97,98,99,100,101,102,103] ++ [104,105,106,107,108,109,110,111] ++ [112,113,114,115,116,117,118] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exact_raw : emit weight 864026624 864092160 (List.range 119) 4 0 = raw := by
  calc
    _ = ((List.range 119).flatMap (fun j => firstPiece weight 864026624 864092160 j (119-(j+1)))) := by
      simpa only [List.range_eq_range', Nat.zero_add, List.flatMap_def] using (pieces weight 864026624 864092160 0 119)
    _ = raw := by
      rw [index_table]
      simp only [List.flatMap_append,group00Fits,group01Fits,group02Fits,group03Fits,group04Fits,group05Fits,group06Fits,group07Fits,group08Fits,group09Fits,group10Fits,group11Fits,group12Fits,group13Fits,group14Fits,raw]

private def points : List ℕ := raw.map (fun q => q-864026624)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def exact_size : tally 16 points = 378 := by decide +kernel

private def excluded : ∀ i ∈ range 132 \ range 119, 864092159<weight i := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def first69 : (FourthRep.primes 367).card=69 ∧
    (∑ p ∈ FourthRep.primes 367, FourthRep.weight p)=864950318 := by decide +kernel

private theorem low_iff (q : ℕ) (lower : 864026624≤q) (upper : q<864092160) :
    FourthRep.Reach 4 q ↔ q∈raw := by
  rw [← exact_raw, emit_mem, Index81.index_iff, ← narrow_index weight 119 864092159 q (by decide) (by omega) excluded,
    ← reaches_list]
  simp only [Nat.zero_add]
  exact ⟨fun ⟨xs,sub,card,total⟩ => ⟨xs,sub,card,total,lower,upper⟩,
    fun ⟨xs,sub,card,total,_,_⟩ => ⟨xs,sub,card,total⟩⟩

private theorem represented (q : ℕ) (lo : 864026624≤q) (hi : q<864092160) :
    OMA.S_oeis_a121571.Rep (240*q+85) ↔ q∈raw := by
  change FourthRep.BRep (240*q+85) ↔ _
  rw [FourthRep.rep_iff (by change 240*q+85≤340250525752; omega)]
  constructor
  · rintro ⟨e,he,k,hk,t,ht,sum,hit⟩
    simp only [FourthRep.offsets,Finset.mem_insert,Finset.mem_singleton] at he
    have choices : (k=4 ∧ t=q) ∨ (69≤k ∧ t≤q) := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rcases choices with ⟨hK,hT⟩ | ⟨hK,hT⟩
    · rw [hK,hT] at hit
      exact (low_iff q lo hi).mp hit
    · have tooLarge := lower_weight (t:=367) hit (by rw [first69.1]; exact hK)
      rw [first69.2] at tooLarge
      omega
  · intro mem
    have cap : q≤FourthRep.B/240 := by change q≤1417710523; omega
    exact ⟨81,by decide,4,by decide,q,cap,by omega,(low_iff q lo hi).mpr mem⟩

private theorem raw_bounds (q : ℕ) (seen : q ∈ raw) : 864026624≤q ∧ q<864092160 := by
  rw [← exact_raw,emit_mem] at seen
  obtain ⟨xs,sub,card,total,lo,hi⟩ := seen
  exact ⟨lo,hi⟩

private theorem support (i : ℕ) :
    i∈points.toFinset ↔ i∈range 65536 ∧ OMA.S_oeis_a121571.Rep (240*(864026624+i)+85) := by
  rw [List.mem_toFinset]
  constructor
  · intro hit
    obtain ⟨q,seen,same⟩ := List.mem_map.mp hit
    have bound := raw_bounds q seen
    change q-864026624=i at same
    have index : 864026624+i=q := by omega
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    rw [index]
    exact (represented q bound.1 bound.2).mpr seen
  · rintro ⟨small,hit⟩
    have small := Finset.mem_range.mp small
    exact List.mem_map.mpr ⟨864026624+i,(represented _ (by omega) (by omega)).mp hit,by omega⟩

set_option maxRecDepth 10000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  refine complement_count (range 65536) points.toFinset _ (fun i => OMA.S_oeis_a121571.Rep (240*(864026624+i)+85))
    support ?_ 378 65158 ?_ ((tally_eq 16 points).symm.trans exact_size)
  · intro i
    exact Finset.mem_filter
  · rw [Finset.card_range]
end Sparse85

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := Sparse85.answer
