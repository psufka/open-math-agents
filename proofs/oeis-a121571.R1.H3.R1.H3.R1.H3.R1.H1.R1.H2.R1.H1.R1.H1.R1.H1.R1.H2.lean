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

private def chunk000 : List ℕ := [864626206,864626264,864626493,864626688,864627311,864629092,864629993,864633954,864637919,864640390,864646477,864659022,864676634,864683836,864710108,864732027,864744471,864788437,864823888,864101362,864887571,864165045,864272491,864337204,864372581,864449784,864491778,864582983,864112273,864255420,864127764,864496151,864368495,864583758,864456102,864243748,864356253,864721618,864245135,864362616,864491645,864285901,864544654,864662135,864345962,864273607,864791164,864282977,864777354,864837415,864765060,864592377,864828313,864391630,864786783,864586036,864108439,864262777,864274415,864344375,864498713,864510351,864838752,864461337,864720090,864288944,864189068,864948503,864469755,864306450,864125837,864204958,864586645,864665766,864185829,864689166,864419946,864912086,864266497,864194317,864859634,864109181,864765290,864105194,864234816,864200380,864217707,864602945,864947915,864541156,864350604,864920427,864803609,864527059,864375332,864789656,864313655,864534557,864908658,864740253,864946657,864603886,864713356,864551278,864535406,864126243,864562399,864545606,864249929,864924788,864857074,864225830,864180004,864617458,864406975,864481000,864440203,864628660]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk000Fits :
    firstPiece weight 864092160 864950318 0 118 = chunk000 := by decide +kernel
private def chunk001 : List ℕ := [864626315,864626544,864626739,864627362,864629143,864630044,864634005,864637970,864640441,864646528,864659073,864676685,864683887,864710159,864732078,864744522,864788488,864823939,864101413,864887622,864165096,864272542,864337255,864372632,864449835,864491829,864583034,864112324,864255471,864127815,864496202,864368546,864583809,864456153,864243799,864356304,864721669,864245186,864362667,864491696,864285952,864544705,864662186,864346013,864273658,864791215,864283028,864777405,864837466,864765111,864592428,864828364,864391681,864786834,864586087,864108490,864262828,864274466,864344426,864498764,864510402,864838803,864461388,864720141,864288995,864189119,864948554,864469806,864306501,864125888,864205009,864586696,864665817,864185880,864689217,864419997,864912137,864266548,864194368,864859685,864109232,864765341,864105245,864234867,864200431,864217758,864602996,864947966,864541207,864350655,864920478,864803660,864527110,864375383,864789707,864313706,864534608,864908709,864740304,864946708,864603937,864713407,864551329,864535457,864126294,864562450,864545657,864249980,864924839,864857125,864225881,864180055,864617509,864407026,864481051,864440254,864628711]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk001Fits :
    firstPiece weight 864092160 864950318 1 117 = chunk001 := by decide +kernel
private def chunk002 : List ℕ := [864626602,864626797,864627420,864629201,864630102,864634063,864638028,864640499,864646586,864659131,864676743,864683945,864710217,864732136,864744580,864788546,864823997,864101471,864887680,864165154,864272600,864337313,864372690,864449893,864491887,864583092,864112382,864255529,864127873,864496260,864368604,864583867,864456211,864243857,864356362,864721727,864245244,864362725,864491754,864286010,864544763,864662244,864346071,864273716,864791273,864283086,864777463,864837524,864765169,864592486,864828422,864391739,864786892,864586145,864108548,864262886,864274524,864344484,864498822,864510460,864838861,864461446,864720199,864289053,864189177,864948612,864469864,864306559,864125946,864205067,864586754,864665875,864185938,864689275,864420055,864912195,864266606,864194426,864859743,864109290,864765399,864105303,864234925,864200489,864217816,864603054,864948024,864541265,864350713,864920536,864803718,864527168,864375441,864789765,864313764,864534666,864908767,864740362,864946766,864603995,864713465,864551387,864535515,864126352,864562508,864545715,864250038,864924897,864857183,864225939,864180113,864617567,864407084,864481109,864440312,864628769]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk002Fits :
    firstPiece weight 864092160 864950318 2 116 = chunk002 := by decide +kernel
private def chunk003 : List ℕ := [864627026,864627649,864629430,864630331,864634292,864638257,864640728,864646815,864659360,864676972,864684174,864710446,864732365,864744809,864788775,864824226,864101700,864887909,864165383,864272829,864337542,864372919,864450122,864492116,864583321,864112611,864255758,864128102,864496489,864368833,864584096,864456440,864244086,864356591,864721956,864245473,864362954,864491983,864286239,864544992,864662473,864346300,864273945,864791502,864283315,864777692,864837753,864765398,864592715,864828651,864391968,864787121,864586374,864108777,864263115,864274753,864344713,864499051,864510689,864839090,864461675,864720428,864289282,864189406,864948841,864470093,864306788,864126175,864205296,864586983,864666104,864186167,864689504,864420284,864912424,864266835,864194655,864859972,864109519,864765628,864105532,864235154,864200718,864218045,864603283,864948253,864541494,864350942,864920765,864803947,864527397,864375670,864789994,864313993,864534895,864908996,864740591,864946995,864604224,864713694,864551616,864535744,864126581,864562737,864545944,864250267,864925126,864857412,864226168,864180342,864617796,864407313,864481338,864440541,864628998]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk003Fits :
    firstPiece weight 864092160 864950318 3 115 = chunk003 := by decide +kernel
private def chunk004 : List ℕ := [864627844,864629625,864630526,864634487,864638452,864640923,864647010,864659555,864677167,864684369,864710641,864732560,864745004,864788970,864824421,864101895,864888104,864165578,864273024,864337737,864373114,864450317,864492311,864583516,864112806,864255953,864128297,864496684,864369028,864584291,864456635,864244281,864356786,864722151,864245668,864363149,864492178,864286434,864545187,864662668,864346495,864274140,864791697,864283510,864777887,864837948,864765593,864592910,864828846,864392163,864787316,864586569,864108972,864263310,864274948,864344908,864499246,864510884,864839285,864461870,864720623,864289477,864189601,864949036,864470288,864306983,864126370,864205491,864587178,864666299,864186362,864689699,864420479,864912619,864267030,864194850,864860167,864109714,864765823,864105727,864235349,864200913,864218240,864603478,864948448,864541689,864351137,864920960,864804142,864527592,864375865,864790189,864314188,864535090,864909191,864740786,864947190,864604419,864713889,864551811,864535939,864126776,864562932,864546139,864250462,864925321,864857607,864226363,864180537,864617991,864407508,864481533,864440736,864629193]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk004Fits :
    firstPiece weight 864092160 864950318 4 114 = chunk004 := by decide +kernel
private def chunk005 : List ℕ := [864630248,864631149,864635110,864639075,864641546,864647633,864660178,864677790,864684992,864711264,864733183,864745627,864789593,864825044,864102518,864888727,864166201,864273647,864338360,864373737,864450940,864492934,864584139,864113429,864256576,864128920,864497307,864369651,864584914,864457258,864244904,864357409,864722774,864246291,864363772,864492801,864287057,864545810,864663291,864347118,864274763,864792320,864284133,864778510,864838571,864766216,864593533,864829469,864392786,864787939,864587192,864109595,864263933,864275571,864345531,864499869,864511507,864839908,864462493,864721246,864290100,864190224,864949659,864470911,864307606,864126993,864206114,864587801,864666922,864186985,864690322,864421102,864913242,864267653,864195473,864860790,864110337,864766446,864106350,864235972,864201536,864218863,864604101,864949071,864542312,864351760,864921583,864804765,864528215,864376488,864790812,864314811,864535713,864909814,864741409,864947813,864605042,864714512,864552434,864536562,864127399,864563555,864546762,864251085,864925944,864858230,864226986,864181160,864618614,864408131,864482156,864441359,864629816]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk005Fits :
    firstPiece weight 864092160 864950318 5 113 = chunk005 := by decide +kernel
private def chunk006 : List ℕ := [864632930,864636891,864640856,864643327,864649414,864661959,864679571,864686773,864713045,864734964,864747408,864791374,864826825,864104299,864890508,864167982,864275428,864340141,864375518,864452721,864494715,864585920,864115210,864258357,864130701,864499088,864371432,864586695,864459039,864246685,864359190,864724555,864248072,864365553,864494582,864288838,864547591,864665072,864348899,864276544,864794101,864285914,864780291,864840352,864767997,864595314,864831250,864394567,864789720,864588973,864111376,864265714,864277352,864347312,864501650,864513288,864841689,864464274,864723027,864291881,864192005,864472692,864309387,864128774,864207895,864589582,864668703,864188766,864692103,864422883,864915023,864269434,864197254,864862571,864112118,864768227,864108131,864237753,864203317,864220644,864605882,864544093,864353541,864923364,864806546,864529996,864378269,864792593,864316592,864537494,864911595,864743190,864949594,864606823,864716293,864554215,864538343,864129180,864565336,864548543,864252866,864927725,864860011,864228767,864182941,864620395,864409912,864483937,864443140,864631597]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk006Fits :
    firstPiece weight 864092160 864950318 6 112 = chunk006 := by decide +kernel
private def chunk007 : List ℕ := [864637792,864641757,864644228,864650315,864662860,864680472,864687674,864713946,864735865,864748309,864792275,864827726,864105200,864891409,864168883,864276329,864341042,864376419,864453622,864495616,864586821,864116111,864259258,864131602,864499989,864372333,864587596,864459940,864247586,864360091,864725456,864248973,864366454,864495483,864289739,864548492,864665973,864349800,864277445,864795002,864286815,864781192,864841253,864768898,864596215,864832151,864395468,864790621,864589874,864112277,864266615,864278253,864348213,864502551,864514189,864842590,864465175,864723928,864292782,864192906,864473593,864310288,864129675,864208796,864590483,864669604,864189667,864693004,864423784,864915924,864270335,864198155,864863472,864113019,864769128,864109032,864238654,864204218,864221545,864606783,864544994,864354442,864924265,864807447,864530897,864379170,864793494,864317493,864538395,864912496,864744091,864607724,864717194,864555116,864539244,864130081,864566237,864549444,864253767,864928626,864860912,864229668,864183842,864621296,864410813,864484838,864444041,864632498]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk007Fits :
    firstPiece weight 864092160 864950318 7 111 = chunk007 := by decide +kernel
private def chunk008 : List ℕ := [864645718,864648189,864654276,864666821,864684433,864691635,864717907,864739826,864752270,864796236,864831687,864109161,864895370,864172844,864280290,864345003,864380380,864457583,864499577,864590782,864120072,864263219,864135563,864503950,864376294,864591557,864463901,864251547,864364052,864729417,864252934,864370415,864499444,864293700,864552453,864669934,864353761,864281406,864798963,864290776,864785153,864845214,864772859,864600176,864836112,864399429,864794582,864593835,864116238,864270576,864282214,864352174,864506512,864518150,864846551,864469136,864727889,864092838,864296743,864196867,864477554,864314249,864133636,864212757,864594444,864673565,864193628,864696965,864427745,864919885,864274296,864202116,864867433,864116980,864773089,864112993,864242615,864208179,864225506,864610744,864548955,864358403,864928226,864811408,864534858,864383131,864797455,864321454,864542356,864916457,864748052,864611685,864721155,864559077,864543205,864134042,864570198,864553405,864257728,864932587,864864873,864233629,864187803,864625257,864414774,864488799,864448002,864636459]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk008Fits :
    firstPiece weight 864092160 864950318 8 110 = chunk008 := by decide +kernel
private def chunk009 : List ℕ := [864652154,864658241,864670786,864688398,864695600,864721872,864743791,864756235,864800201,864835652,864113126,864899335,864176809,864284255,864348968,864384345,864461548,864503542,864594747,864124037,864267184,864139528,864507915,864380259,864595522,864467866,864255512,864368017,864733382,864093665,864256899,864374380,864503409,864297665,864556418,864673899,864357726,864285371,864802928,864294741,864789118,864849179,864776824,864604141,864840077,864403394,864798547,864597800,864120203,864274541,864286179,864356139,864510477,864522115,864850516,864473101,864731854,864096803,864300708,864200832,864481519,864318214,864137601,864216722,864598409,864677530,864197593,864700930,864431710,864923850,864278261,864206081,864871398,864120945,864777054,864116958,864246580,864212144,864229471,864614709,864552920,864362368,864932191,864815373,864538823,864387096,864801420,864325419,864546321,864920422,864752017,864615650,864725120,864563042,864547170,864138007,864574163,864557370,864261693,864936552,864868838,864237594,864191768,864629222,864418739,864492764,864451967,864640424]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk009Fits :
    firstPiece weight 864092160 864950318 9 109 = chunk009 := by decide +kernel
private def chunk010 : List ℕ := [864660712,864673257,864690869,864698071,864724343,864746262,864758706,864802672,864838123,864115597,864901806,864179280,864286726,864351439,864386816,864464019,864506013,864597218,864126508,864269655,864141999,864510386,864382730,864597993,864470337,864257983,864370488,864735853,864096136,864259370,864376851,864505880,864300136,864558889,864676370,864360197,864287842,864805399,864297212,864791589,864851650,864779295,864606612,864842548,864405865,864801018,864600271,864122674,864277012,864288650,864358610,864512948,864524586,864852987,864475572,864734325,864099274,864303179,864203303,864483990,864320685,864140072,864219193,864600880,864680001,864200064,864703401,864434181,864926321,864280732,864208552,864873869,864123416,864779525,864119429,864249051,864214615,864231942,864617180,864555391,864364839,864934662,864817844,864541294,864389567,864803891,864327890,864548792,864922893,864754488,864618121,864727591,864565513,864549641,864140478,864576634,864559841,864264164,864939023,864871309,864240065,864194239,864631693,864421210,864495235,864454438,864642895]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk010Fits :
    firstPiece weight 864092160 864950318 10 108 = chunk010 := by decide +kernel
private def chunk011 : List ℕ := [864679344,864696956,864704158,864730430,864752349,864764793,864808759,864844210,864121684,864907893,864185367,864292813,864357526,864392903,864470106,864512100,864603305,864132595,864275742,864148086,864516473,864388817,864604080,864476424,864264070,864376575,864741940,864102223,864265457,864382938,864511967,864306223,864564976,864682457,864366284,864293929,864811486,864303299,864797676,864857737,864785382,864612699,864848635,864411952,864807105,864606358,864128761,864283099,864294737,864364697,864519035,864530673,864859074,864481659,864740412,864105361,864309266,864209390,864094991,864490077,864326772,864146159,864225280,864606967,864686088,864206151,864709488,864440268,864932408,864286819,864214639,864879956,864129503,864785612,864125516,864255138,864220702,864238029,864623267,864561478,864370926,864940749,864823931,864547381,864395654,864809978,864333977,864554879,864928980,864093808,864760575,864624208,864733678,864571600,864555728,864146565,864582721,864565928,864270251,864945110,864877396,864246152,864200326,864637780,864427297,864501322,864460525,864648982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk011Fits :
    firstPiece weight 864092160 864950318 11 107 = chunk011 := by decide +kernel
private def chunk012 : List ℕ := [864709501,864716703,864742975,864764894,864777338,864821304,864098778,864856755,864134229,864920438,864197912,864305358,864370071,864405448,864482651,864524645,864615850,864145140,864288287,864160631,864529018,864401362,864616625,864488969,864276615,864389120,864754485,864114768,864278002,864395483,864524512,864318768,864577521,864695002,864378829,864306474,864824031,864315844,864810221,864870282,864797927,864625244,864861180,864424497,864819650,864618903,864141306,864295644,864307282,864377242,864531580,864543218,864871619,864494204,864752957,864117906,864321811,864221935,864107536,864502622,864339317,864158704,864237825,864619512,864698633,864218696,864722033,864452813,864944953,864299364,864227184,864892501,864142048,864798157,864138061,864267683,864233247,864250574,864635812,864574023,864383471,864836476,864559926,864408199,864822523,864346522,864567424,864941525,864106353,864773120,864636753,864746223,864584145,864568273,864159110,864595266,864578473,864282796,864889941,864258697,864212871,864650325,864439842,864513867,864473070,864661527]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk012Fits :
    firstPiece weight 864092160 864950318 12 106 = chunk012 := by decide +kernel
private def chunk013 : List ℕ := [864734315,864760587,864782506,864794950,864838916,864116390,864874367,864151841,864938050,864215524,864322970,864387683,864423060,864500263,864542257,864633462,864162752,864305899,864178243,864546630,864418974,864634237,864506581,864294227,864406732,864772097,864132380,864295614,864413095,864096922,864542124,864336380,864595133,864712614,864396441,864324086,864841643,864097520,864333456,864827833,864887894,864815539,864642856,864878792,864442109,864837262,864636515,864158918,864313256,864324894,864394854,864549192,864560830,864889231,864511816,864770569,864135518,864339423,864239547,864125148,864520234,864356929,864176316,864255437,864637124,864716245,864236308,864739645,864470425,864316976,864244796,864910113,864159660,864815769,864155673,864285295,864250859,864268186,864653424,864591635,864401083,864854088,864577538,864425811,864840135,864364134,864585036,864123965,864790732,864097197,864654365,864763835,864601757,864585885,864176722,864612878,864596085,864300408,864907553,864276309,864230483,864667937,864457454,864531479,864490682,864679139]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk013Fits :
    firstPiece weight 864092160 864950318 13 105 = chunk013 := by decide +kernel
private def chunk014 : List ℕ := [864767789,864789708,864802152,864846118,864123592,864881569,864159043,864945252,864222726,864330172,864394885,864430262,864507465,864549459,864640664,864169954,864313101,864185445,864553832,864426176,864641439,864513783,864301429,864413934,864779299,864139582,864302816,864420297,864104124,864549326,864343582,864602335,864719816,864403643,864331288,864848845,864104722,864340658,864835035,864895096,864822741,864650058,864885994,864449311,864844464,864643717,864166120,864320458,864332096,864402056,864556394,864568032,864896433,864519018,864777771,864142720,864346625,864246749,864132350,864527436,864364131,864183518,864262639,864644326,864723447,864243510,864746847,864477627,864324178,864251998,864917315,864166862,864822971,864162875,864292497,864258061,864275388,864660626,864598837,864408285,864861290,864584740,864433013,864847337,864371336,864592238,864131167,864797934,864104399,864661567,864771037,864608959,864593087,864183924,864620080,864603287,864092787,864307610,864914755,864283511,864237685,864675139,864464656,864538681,864497884,864686341]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk014Fits :
    firstPiece weight 864092160 864950318 14 104 = chunk014 := by decide +kernel
private def chunk015 : List ℕ := [864815980,864093454,864828424,864105898,864872390,864149864,864907841,864185315,864248998,864356444,864421157,864456534,864533737,864575731,864666936,864196226,864339373,864211717,864580104,864452448,864667711,864540055,864327701,864440206,864805571,864165854,864329088,864446569,864130396,864575598,864369854,864628607,864746088,864429915,864357560,864875117,864130994,864366930,864861307,864921368,864849013,864676330,864912266,864475583,864870736,864669989,864192392,864346730,864358368,864428328,864582666,864594304,864922705,864545290,864804043,864168992,864372897,864273021,864158622,864553708,864390403,864209790,864288911,864670598,864749719,864269782,864773119,864503899,864350450,864278270,864943587,864193134,864849243,864189147,864318769,864284333,864301660,864686898,864625109,864434557,864887562,864611012,864459285,864873609,864397608,864618510,864157439,864824206,864130671,864687839,864797309,864635231,864619359,864210196,864646352,864629559,864119059,864333882,864941027,864309783,864263957,864701411,864490928,864564953,864524156,864712613]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk015Fits :
    firstPiece weight 864092160 864950318 15 103 = chunk015 := by decide +kernel
private def chunk016 : List ℕ := [864850343,864127817,864894309,864171783,864929760,864207234,864270917,864378363,864443076,864478453,864555656,864597650,864688855,864218145,864361292,864233636,864602023,864474367,864689630,864561974,864349620,864462125,864827490,864187773,864092254,864351007,864468488,864152315,864597517,864391773,864650526,864768007,864451834,864379479,864897036,864152913,864388849,864883226,864943287,864870932,864698249,864934185,864497502,864892655,864691908,864214311,864368649,864380287,864450247,864604585,864616223,864944624,864567209,864825962,864190911,864394816,864294940,864180541,864575627,864412322,864231709,864310830,864692517,864771638,864291701,864795038,864525818,864372369,864300189,864215053,864871162,864211066,864340688,864306252,864323579,864708817,864647028,864456476,864097578,864909481,864632931,864481204,864895528,864419527,864640429,864179358,864846125,864152590,864709758,864819228,864657150,864641278,864232115,864668271,864651478,864140978,864355801,864331702,864285876,864723330,864512847,864586872,864546075,864734532]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk016Fits :
    firstPiece weight 864092160 864950318 16 102 = chunk016 := by decide +kernel
private def chunk017 : List ℕ := [864906753,864184227,864942204,864219678,864283361,864390807,864455520,864490897,864568100,864610094,864701299,864230589,864102933,864373736,864246080,864614467,864486811,864702074,864574418,864362064,864474569,864839934,864200217,864104698,864363451,864480932,864164759,864092404,864609961,864404217,864662970,864780451,864464278,864391923,864909480,864165357,864401293,864895670,864883376,864710693,864946629,864509946,864905099,864704352,864226755,864381093,864392731,864462691,864617029,864628667,864579653,864838406,864203355,864407260,864307384,864192985,864588071,864424766,864244153,864323274,864704961,864784082,864304145,864807482,864538262,864384813,864312633,864227497,864883606,864223510,864353132,864318696,864336023,864721261,864659472,864468920,864110022,864921925,864645375,864093695,864493648,864907972,864431971,864652873,864191802,864858569,864165034,864722202,864831672,864669594,864653722,864244559,864680715,864663922,864153422,864368245,864344146,864099590,864298320,864735774,864525291,864599316,864558519,864746976]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk017Fits :
    firstPiece weight 864092160 864950318 17 101 = chunk017 := by decide +kernel
private def chunk018 : List ℕ := [864263644,864327327,864434773,864499486,864534863,864612066,864654060,864745265,864274555,864146899,864417702,864290046,864658433,864530777,864746040,864618384,864406030,864518535,864115154,864883900,864244183,864148664,864407417,864524898,864208725,864136370,864653927,864448183,864706936,864824417,864508244,864435889,864209323,864445259,864939636,864927342,864754659,864553912,864949065,864748318,864270721,864425059,864436697,864506657,864660995,864129242,864672633,864623619,864882372,864247321,864451226,864351350,864236951,864632037,864468732,864288119,864367240,864748927,864115308,864828048,864348111,864851448,864582228,864428779,864356599,864271463,864927572,864267476,864397098,864362662,864379989,864765227,864703438,864512886,864153988,864689341,864137661,864537614,864475937,864696839,864235768,864902535,864209000,864766168,864875638,864713560,864697688,864120491,864288525,864724681,864112433,864707888,864197388,864412211,864388112,864143556,864342286,864122151,864779740,864569257,864643282,864113997,864602485,864790942]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk018Fits :
    firstPiece weight 864092160 864950318 18 100 = chunk018 := by decide +kernel
private def chunk019 : List ℕ := [864362778,864470224,864534937,864570314,864647517,864689511,864780716,864310006,864182350,864453153,864325497,864693884,864566228,864781491,864653835,864441481,864553986,864150605,864919351,864279634,864184115,864442868,864560349,864244176,864171821,864689378,864483634,864742387,864859868,864543695,864471340,864244774,864480710,864790110,864589363,864783769,864306172,864460510,864472148,864542108,864696446,864164693,864708084,864659070,864917823,864282772,864486677,864386801,864272402,864667488,864504183,864102989,864323570,864402691,864784378,864150759,864863499,864383562,864886899,864617679,864464230,864392050,864120769,864306914,864302927,864432549,864398113,864415440,864800678,864738889,864096963,864548337,864189439,864724792,864173112,864573065,864511388,864732290,864271219,864937986,864244451,864801619,864911089,864749011,864733139,864155942,864323976,864760132,864147884,864743339,864232839,864447662,864423563,864179007,864377737,864157602,864815191,864604708,864097179,864678733,864149448,864637936,864826393]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk019Fits :
    firstPiece weight 864092160 864950318 19 99 = chunk019 := by decide +kernel
private def chunk020 : List ℕ := [864533907,864598620,864633997,864711200,864753194,864844399,864373689,864246033,864516836,864389180,864757567,864629911,864845174,864717518,864505164,864617669,864096807,864214288,864343317,864247798,864506551,864624032,864307859,864235504,864753061,864547317,864806070,864923551,864607378,864535023,864308457,864544393,864107710,864853793,864653046,864847452,864369855,864524193,864535831,864605791,864760129,864228376,864771767,864722753,864346455,864550360,864450484,864336085,864731171,864567866,864166672,864387253,864466374,864848061,864214442,864927182,864447245,864681362,864527913,864455733,864184452,864370597,864366610,864496232,864116826,864461796,864479123,864864361,864802572,864160646,864612020,864253122,864788475,864236795,864636748,864575071,864795973,864334902,864104802,864308134,864865302,864812694,864796822,864219625,864387659,864823815,864211567,864807022,864296522,864511345,864487246,864242690,864441420,864221285,864878874,864668391,864160862,864742416,864213131,864701619,864890076]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk020Fits :
    firstPiece weight 864092160 864950318 20 98 = chunk020 := by decide +kernel
private def chunk021 : List ℕ := [864706066,864741443,864818646,864860640,864481135,864353479,864624282,864496626,864865013,864737357,864114346,864824964,864612610,864725115,864204253,864321734,864450763,864355244,864613997,864731478,864415305,864342950,864860507,864160386,864654763,864913516,864714824,864642469,864415903,864651839,864215156,864760492,864477301,864631639,864099886,864643277,864713237,864867575,864335822,864879213,864830199,864134218,864453901,864657806,864557930,864443531,864838617,864675312,864274118,864494699,864573820,864321888,864554691,864166472,864116669,864788808,864635359,864563179,864291898,864478043,864474056,864603678,864224272,864569242,864162483,864586569,864910018,864268092,864719466,864193128,864360568,864895921,864344241,864744194,864682517,864903419,864442348,864212248,864131972,864415580,864920140,864904268,864327071,864495105,864931261,864319013,864914468,864403968,864111082,864618791,864594692,864350136,864548866,864328731,864775837,864268308,864849862,864320577,864809065]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk021Fits :
    firstPiece weight 864092160 864950318 21 97 = chunk021 := by decide +kernel
private def chunk022 : List ℕ := [864806156,864883359,864925353,864141276,864545848,864418192,864688995,864561339,864929726,864802070,864179059,864889677,864677323,864789828,864150111,864268966,864386447,864515476,864419957,864678710,864796191,864480018,864407663,864925220,864225099,864719476,864779537,864707182,864480616,864716552,864279869,864825205,864542014,864696352,864164599,864707990,864777950,864932288,864400535,864943926,864894912,864198931,864518614,864722519,864622643,864508244,864903330,864740025,864338831,864559412,864638533,864386601,864619404,864231185,864181382,864853521,864700072,864627892,864356611,864542756,864538769,864668391,864288985,864633955,864227196,864651282,864332805,864784179,864257841,864425281,864408954,864808907,864747230,864507061,864155343,864276961,864196685,864480293,864391784,864559818,864383726,864468681,864175795,864130204,864683504,864659405,864414849,864613579,864393444,864840550,864333021,864914575,864385290,864873778]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk022Fits :
    firstPiece weight 864092160 864950318 22 96 = chunk022 := by decide +kernel
private def chunk023 : List ℕ := [864918736,864176653,864581225,864453569,864724372,864596716,864126829,864837447,864214436,864925054,864712700,864825205,864185488,864304343,864421824,864105651,864550853,864455334,864714087,864831568,864515395,864443040,864260476,864754853,864814914,864742559,864515993,864751929,864315246,864860582,864577391,864731729,864199976,864743367,864813327,864435912,864930289,864234308,864553991,864757896,864105010,864658020,864543621,864938707,864775402,864374208,864594789,864673910,864421978,864654781,864266562,864216759,864888898,864735449,864663269,864391988,864578133,864574146,864703768,864324362,864669332,864262573,864686659,864368182,864819556,864293218,864460658,864444331,864844284,864782607,864106802,864542438,864190720,864312338,864232062,864515670,864427161,864595195,864419103,864504058,864211172,864165581,864718881,864694782,864450226,864648956,864428821,864875927,864368398,864949952,864420667,864909155]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk023Fits :
    firstPiece weight 864092160 864950318 23 95 = chunk023 := by decide +kernel
private def chunk024 : List ℕ := [864162651,864253856,864126200,864658428,864530772,864801575,864673919,864204032,864914650,864291639,864789903,864150186,864133662,864902408,864262691,864122793,864381546,864499027,864182854,864110499,864628056,864532537,864791290,864908771,864592598,864520243,864101743,864337679,864832056,864892117,864819762,864593196,864829132,864392449,864937785,864654594,864808932,864277179,864820570,864890530,864513115,864311511,864631194,864835099,864156147,864182213,864735223,864620824,864852605,864451411,864671992,864751113,864499181,864731984,864343765,864293962,864154679,864812652,864740472,864469191,864655336,864651349,864780971,864401565,864746535,864339776,864763862,864445385,864896759,864370421,864537861,864521534,864921487,864859810,864184005,864619641,864149279,864267923,864389541,864309265,864592873,864504364,864672398,864496306,864581261,864288375,864242784,864796084,864771985,864527429,864726159,864506024,864445601,864497870]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk024Fits :
    firstPiece weight 864092160 864950318 24 94 = chunk024 := by decide +kernel
private def chunk025 : List ℕ := [864295850,864168194,864700422,864572766,864843569,864715913,864246026,864333633,864831897,864192180,864175656,864944402,864304685,864164787,864423540,864541021,864224848,864152493,864670050,864574531,864833284,864634592,864562237,864143737,864379673,864874050,864934111,864861756,864635190,864871126,864434443,864107275,864696588,864850926,864319173,864862564,864932524,864555109,864094752,864353505,864673188,864877093,864198141,864224207,864777217,864662818,864894599,864493405,864713986,864793107,864541175,864773978,864385759,864335956,864196673,864854646,864782466,864095337,864511185,864697330,864693343,864822965,864443559,864788529,864381770,864805856,864487379,864938753,864412415,864579855,864563528,864901804,864225999,864661635,864109528,864191273,864129988,864309917,864431535,864351259,864102725,864634867,864124176,864546358,864714392,864538300,864623255,864330369,864284778,864838078,864813979,864569423,864096056,864768153,864548018,864487595,864539864]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk025Fits :
    firstPiece weight 864092160 864950318 25 93 = chunk025 := by decide +kernel
private def chunk026 : List ℕ := [864791627,864663971,864934774,864096500,864807118,864337231,864424838,864154356,864923102,864283385,864149380,864266861,864395890,864255992,864514745,864632226,864316053,864243698,864761255,864171359,864665736,864924489,864725797,864653442,864234942,864470878,864726395,864525648,864198480,864787793,864942131,864410378,864646314,864185957,864444710,864764393,864289346,864315412,864868422,864754023,864163983,864584610,864805191,864171572,864884312,864632380,864865183,864476964,864427161,864287878,864945851,864873671,864179783,864186542,864602390,864788535,864784548,864149526,864914170,864534764,864879734,864472975,864897061,864578584,864503620,864671060,864654733,864317204,864752840,864200733,864282478,864221193,864401122,864522740,864442464,864193930,864726072,864215381,864637563,864805597,864629505,864714460,864421574,864375983,864929283,864172246,864905184,864660628,864093087,864187261,864859358,864639223,864578800,864631069]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk026Fits :
    firstPiece weight 864092160 864950318 26 92 = chunk026 := by decide +kernel
private def chunk027 : List ℕ := [864501072,864741803,864102086,864829410,864189693,864182694,864441447,864558928,864242755,864170400,864687957,864295199,864553952,864671433,864355260,864282905,864800462,864166187,864660564,864919317,864720625,864648270,864339995,864575931,864139248,864639514,864875450,864438767,864930220,864603052,864119114,864273452,864285090,864814950,864096152,864590529,864849282,864385680,864408998,864693918,864719984,864399160,864173469,864568555,864167361,864576144,864297605,864881536,864357077,864831733,864304625,864692450,864584355,864591114,864162262,864428622,864231106,864554098,864939336,864877547,864220957,864160063,864908192,864272320,864363319,864183482,864721776,864605305,864687050,864625765,864805694,864927312,864847036,864598502,864619953,864199985,864318019,864323501,864826146,864780555,864319197,864576818,864251234,864317816,864497659,864591833,864094912,864100030]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk027Fits :
    firstPiece weight 864092160 864950318 27 91 = chunk027 := by decide +kernel
private def chunk028 : List ℕ := [864116204,864884950,864245233,864203811,864332840,864325841,864584594,864702075,864385902,864313547,864831104,864438346,864697099,864814580,864498407,864426052,864943609,864309334,864803711,864863772,864791417,864483142,864719078,864282395,864782661,864581914,864200863,864746199,864222193,864233831,864262261,864416599,864428237,864239299,864733676,864528827,864552145,864837065,864863131,864542307,864316616,864711702,864310508,864117393,864719291,864440752,864500224,864447772,864835597,864727502,864734261,864305409,864571769,864374253,864697245,864364104,864303210,864190064,864415467,864506466,864326629,864864923,864748452,864830197,864768912,864948841,864741649,864144647,864763100,864117354,864343132,864461166,864466648,864923702,864462344,864719965,864394381,864460963,864640806,864734980,864238059,864234818,864243177,864128228,864155401]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk028Fits :
    firstPiece weight 864092160 864950318 28 90 = chunk028 := by decide +kernel
private def chunk029 : List ℕ := [864327061,864444542,864128369,864573571,864566572,864825325,864942806,864626633,864554278,864184700,864679077,864937830,864739138,864666783,864314129,864550065,864113382,864723873,864523126,864822645,864247188,864441594,864308586,864462924,864474562,864502992,864657330,864125577,864668968,864244094,864480030,864769558,864792876,864783038,864557347,864156153,864551239,864279003,864358124,864220675,864681483,864262647,864248815,864740955,864095366,864688503,864546140,864812500,864614984,864254703,864220267,864937976,864604835,864543941,864304422,864430795,864656198,864173651,864747197,864567360,864385378,864136851,864358085,864583863,864320900,864701897,864707379,864703075,864635112,864701694,864881537,864478790,864475549,864483908,864158272,864368959,864284657,864396132]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk029Fits :
    firstPiece weight 864092160 864950318 29 89 = chunk029 := by decide +kernel
private def chunk030 : List ℕ := [864159802,864654179,864912932,864714240,864641885,864272307,864766684,864826745,864754390,864401736,864637672,864200989,864811480,864610733,864910252,864334795,864529201,864396193,864550531,864562169,864590599,864744937,864213184,864756575,864331701,864567637,864119854,864857165,864880483,864870645,864644954,864243760,864638846,864366610,864445731,864308282,864769090,864350254,864336422,864828562,864182973,864110793,864776110,864633747,864900107,864702591,864342310,864307874,864129786,864692442,864117553,864631548,864392029,864115479,864518402,864743805,864261258,864834804,864654967,864472985,864224458,864445692,864169804,864671470,864408507,864789504,864794986,864790682,864722719,864789301,864566397,864563156,864571515,864245879,864456566,864372264,864483739,864157037,864129017]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk030Fits :
    firstPiece weight 864092160 864950318 30 88 = chunk030 := by decide +kernel
private def chunk031 : List ℕ := [864534635,864770571,864333888,864900000,864699253,864236493,864341606,864536012,864833059,864349121,864503459,864515097,864894457,864517042,864711448,864829965,864155460,864359365,864414213,864618118,864197518,864383783,864742024,864122174,864864874,864231255,864943995,864806546,864387710,864848518,864260660,864834686,864681237,864609057,864218877,864280507,864544746,864101540,864840574,864461168,864806138,864399379,864187573,864628050,864615817,864890293,864613743,864229681,864320680,864345198,864759522,864283521,864116503,864154386,864370625,864492243,864411967,864163433,864167295,864350231,864722722,864943956,864163185,864668068,864554742,864906771,864162416,864461223,864744143,864870528,864276897,864534149,864655301,864158669,864627281]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk031Fits :
    firstPiece weight 864092160 864950318 31 87 = chunk031 := by decide +kernel
private def chunk032 : List ℕ := [864811758,864154592,864348998,864454111,864648517,864124511,864136149,864945564,864461626,864615964,864627602,864629547,864823953,864942470,864267965,864471870,864526718,864730623,864310023,864496288,864095094,864854529,864155558,864234679,864343760,864919051,864500215,864373165,864135769,864947191,864793742,864721562,864331382,864393012,864657251,864214045,864188435,864573673,864918643,864511884,864300078,864740555,864728322,864726248,864342186,864433185,864457703,864872027,864396026,864229008,864266891,864483130,864604748,864524472,864275938,864279800,864462736,864835227,864275690,864780573,864667247,864274921,864573728,864856648,864096238,864389402,864646654,864767806,864271174,864739786]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk032Fits :
    firstPiece weight 864092160 864950318 32 86 = chunk032 := by decide +kernel
private def chunk033 : List ℕ := [864519957,864714363,864190357,864201995,864274140,864819476,864335538,864489876,864501514,864826991,864449576,864234584,864106922,864138953,864342858,864633330,864837235,864158283,864184349,864892083,864108798,864132116,864417036,864443102,864675388,864861653,864460459,864125837,864204958,864520923,864600044,864709125,864865580,864277722,864235193,864738530,864501134,864393039,864280899,864118407,864696747,864758377,864579410,864553800,864939038,864877249,864358385,864665443,864123191,864304785,864355775,864707551,864225004,864798550,864823068,864761391,864403208,864594373,864632256,864289172,864848495,864889837,864641303,864252434,864361904,864199826,864645165,864828101,864641055,864249029,864380241,864413975,864219363,864640286,864101566,864939093,864461603,864272812,864754767,864298834,864636539]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk033Fits :
    firstPiece weight 864092160 864950318 33 85 = chunk033 := by decide +kernel
private def chunk034 : List ℕ := [864683884,864745282,864899620,864367867,864911258,864859320,864449922,864644328,864312761,864516666,864548697,864752602,864099716,864259789,864283107,864568027,864594093,864518542,864541860,864826780,864852846,864211298,864870203,864535581,864614702,864930667,864297048,864379522,864184129,864687466,864644937,864256718,864206915,864910878,864802783,864690643,864261791,864528151,864333045,864327652,864768129,864532935,864714529,864159802,864765519,864220424,864634748,864158747,864433624,864812952,864698916,864300323,864123676,864341459,864372264,864493932,864105010,864662178,864771648,864609570,864189642,864121075,864305206,864658773,864459014,864789985,864823719,864629107,864132555,864429660,864511310,864198936,864871347,864409929,864682556,864708578]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk034Fits :
    firstPiece weight 864092160 864950318 34 84 = chunk034 := by decide +kernel
private def chunk035 : List ℕ := [864204105,864749441,864943847,864612280,864816185,864137233,864163299,864848216,864373169,864399235,864559308,864582626,864867546,864893612,864818061,864841379,864510817,864154786,864835100,864201481,864914221,864596567,864679041,864260205,864483648,864095429,864944456,864556237,864506434,864561310,864827670,864632564,864627171,864362318,864290052,864832454,864459321,864236808,864519943,864934267,864458266,864256555,864733143,864599842,864423195,864640978,864671783,864793451,864404529,864909089,864489161,864097838,864420594,864604725,864758533,864928626,864432074,864147754,864729179,864810829,864498455,864709448,864150730]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk035Fits :
    firstPiece weight 864092160 864950318 35 83 = chunk035 := by decide +kernel
private def chunk036 : List ℕ := [864234387,864320448,864343766,864628686,864654752,864556384,864579702,864864622,864890688,864151603,864567118,864646239,864692934,864348673,864751658,864163800,864586882,864537079,864523231,864470779,864258528,864201259,864340983,864461831,864427395,864111184,864106236,864576372,864853771,864100353,864781505,864337254,864728261,864949719,864748008,864573629,864540547,864914648,864406066,864491541,864157802,864895982,864385291,864385880,864589291,864912047,864311291,864204305,864169583,864923527,864354482,864639207,864508335,864278751,864576294,864245160,864242707,864395348,864185263,864642183]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk036Fits :
    firstPiece weight 864092160 864950318 36 82 = chunk036 := by decide +kernel
private def chunk037 : List ℕ := [864575818,864779723,864100771,864126837,864865784,864889102,864438186,864696939,864562480,864161286,864478835,864498923,864894009,864475173,864205799,864709136,864115619,864607759,864555307,864576427,864422978,864350798,864388016,864225524,864803864,864746595,864886319,864351058,864316622,864242523,864627761,864565972,864216043,864656520,864651572,864579306,864194315,864645689,864882590,864486612,864577611,864280956,864256616,864294499,864365114,864189176,864624812,864460221,864593668,864703138,864541060,864312174,864930627,864300881,864931216,864856627,864749641,864625512,864332626,864714919,864899818,864629001,864824087,864498451,864241367,864491352,864160758,864790496,864788043,864940684,864420731,864730599]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk037Fits :
    firstPiece weight 864092160 864950318 37 81 = chunk037 := by decide +kernel
private def chunk038 : List ℕ := [864138215,864632592,864891345,864756886,864355692,864673241,864693329,864274493,864669579,864400205,864903542,864310025,864802165,864156576,864749713,864770833,864617384,864545204,864582422,864153570,864419930,864941001,864545464,864166058,864511028,864104269,864436929,864822167,864760378,864410449,864850926,864845978,864092560,864773712,864388721,864840095,864681018,864198471,864772017,864475362,864259857,864451022,864488905,864145821,864559520,864383582,864819218,864267111,864654627,864230906,864788074,864897544,864735466,864506580,864495287,864143686,864944047,864819918,864527032,864213300,864909325,864204637,864166422,864823407,864692857,864435773,864685758,864355164,864615137,864925005]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk038Fits :
    firstPiece weight 864092160 864950318 38 80 = chunk038 := by decide +kernel
private def chunk039 : List ℕ := [864337632,864832009,864105636,864334886,864414007,864588309,864256549,864759886,864651635,864263416,864213613,864560778,864508326,864571854,864463759,864924567,864375317,864396142,864854071,864471312,864399046,864941448,864714437,864699773,864124884,864638879,864162251,864857398,864795721,864320720,864511885,864549768,864206684,864302813,864175013,864793466,864154619,864179329,864774784,864711159,864776608,864545672,864803293,864752168,864333287,864322755,864814768,864383665,864308395,864320187,864585985,864248388,864859827,864803865,864512795,864640065]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk039Fits :
    firstPiece weight 864092160 864950318 39 79 = chunk039 := by decide +kernel
private def chunk040 : List ℕ := [864341572,864570822,864649943,864824245,864236387,864492485,864104266,864887571,864499352,864449549,864304574,864796714,864151125,864744262,864807790,864699695,864611253,864632078,864102784,864707248,864634982,864188174,864127280,864935709,864360820,864874815,864398187,864177328,864556656,864747821,864785704,864442620,864538749,864410949,864159349,864390555,864415265,864947095,864279526,864145283,864781608,864164147,864569223,864155609,864558691,864619601,864544331,864556123,864821921,864484324,864748731,864876001]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk040Fits :
    firstPiece weight 864092160 864950318 40 78 = chunk040 := by decide +kernel
private def chunk041 : List ℕ := [864835949,864434755,864431580,864227427,864730764,864598643,864548840,864469270,864943926,864416818,864798951,864645502,864573322,864319653,864466679,864432243,864156684,864597161,864448207,864682551,864107662,864621657,864855197,864892564,864311935,864671705,864936997,864279275,864460039,864103542,864438749,864303904,864101939,864347447,864905326,864432492,864653726,864884932,864459572,864909642,864437072,864220603,864773903,864639660,864448262,864330583,864658524,864390646,864649986,864101066,864457154,864509423,864295812,864419879]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk041Fits :
    firstPiece weight 864092160 864950318 41 77 = chunk041 := by decide +kernel
private def chunk042 : List ℕ := [864690333,864486180,864097961,864857396,864332937,864807593,864280485,864235883,864728023,864675571,864246282,864904255,864832075,864138187,864117598,864162558,864578406,864285893,864725432,864346026,864690996,864284237,864199805,864415437,864855914,864255586,864706960,864941304,864366415,864880410,864325048,864222596,864570688,864930458,864279491,864538028,864718792,864362295,864697502,864562657,864208219,864239024,864360692,864606200,864135818,864318754,864691245,864912479,864718325,864334303,864695825,864479356,864898413,864707015,864589336,864200629,864917277,864649399,864908739,864359819,864715907,864768176,864112463,864554565,864678632]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk042Fits :
    firstPiece weight 864092160 864950318 42 76 = chunk042 := by decide +kernel
private def chunk043 : List ℕ := [864805863,864652414,864580234,864753876,864645781,864111613,864527461,864145895,864606703,864371459,864692099,864312693,864657663,864250904,864471441,864399175,864941577,864374132,864642999,864133767,864747287,864881302,864792009,864515459,864687968,864359484,864338194,864203349,864715174,864910420,864821911,864400318,864603729,864910672,864460470,864312927,864389658,864800042,864812885,864493250,864566708,864502328,864775229,864150247,864840935,864377218,864282229,864944346,864230379,864210101]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk043Fits :
    firstPiece weight 864092160 864950318 43 75 = chunk043 := by decide +kernel
private def chunk044 : List ℕ := [864939931,864511079,864777439,864906165,864876482,864573010,864333745,864718983,864657194,864329348,864634317,864562051,864549675,864488781,864630895,864731075,864190996,864938531,864209631,864300630,864589546,864649655,864173156,864394390,864157280,864401289,864504682,864467943,864153875,864534872,864540354,864561891,864285087,864318821,864124209,864845724,864350840,864832321,864744662,864416984,864583929]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk044Fits :
    firstPiece weight 864092160 864950318 44 74 = chunk044 := by decide +kernel
private def chunk045 : List ℕ := [864814096,864233130,864693938,864648306,864106054,864188960,864640334,864734221,864601428,864439941,864601805,864769245,864617290,864486519,864184765,864163475,864482625,864305978,864271961,864210676,864154011,864711179,864820649,864658571,864377164,864560100,864932591,864321981,864916715,864525392,864735364,864356770,864631923,864913310,864773664,864543242,864657333,864160781,864457886,864883644,864174952,864494937,864525063,864837374,864563784,864494478,864243543,864120555,864414648,864813384,864177928,864466554]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk045Fits :
    firstPiece weight 864092160 864950318 45 73 = chunk045 := by decide +kernel
private def chunk046 : List ℕ := [864412893,864628216,864501140,864584046,864340405,864441787,864835027,864249356,864416796,864309656,864467281,864881605,864405604,864579851,864223354,864558561,864423716,864877711,864326963,864701064,864667047,864605762,864549097,864772250,864717067,864920478,864751856,864192917,864303996,864938328,864555867,864271547,864852972,864570038,864890023,864920149,864479401,864889564,864638629,864515641,864809734,864326179,864573014,864861640]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk046Fits :
    firstPiece weight 864092160 864950318 46 72 = chunk046 := by decide +kernel
private def chunk047 : List ℕ := [864131742,864097306,864592550,864213144,864558114,864151355,864226278,864666755,864852825,864099407,864780559,864643668,864582774,864607499,864650088,864719421,864383942,864831064,864554514,864598897,864252077,864687713,864135606,864202694,864324312,864244036,864241774,864860227,864644172,864134070,864728804,864337481,864816253,864399746,864724034,864892888,864808643,864599599,864279964,864121263,864502256,864513458,864395230,864544830]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk047Fits :
    firstPiece weight 864092160 864950318 47 71 = chunk047 := by decide +kernel
private def chunk048 : List ℕ := [864528528,864456262,864200472,864139578,864594515,864258048,864914157,864250663,864937898,864385779,864305084,864100071,864291236,864329119,864930361,864379613,864753714,864809272,864383912,864814020,864765392,864731042,864333056,864674255,864501478,864759099,864727789,864483233,864431231,864934285,864777963,864774722,864625715,864888459,864668324,864144859,864562692,864127764,864470070,864767092,864477545,864306270]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk048Fits :
    firstPiece weight 864092160 864950318 48 70 = chunk048 := by decide +kernel
private def chunk049 : List ℕ := [864235918,864917070,864661280,864600386,864500596,864718856,864437538,864711471,864411058,864134508,864846587,864765892,864181551,864560879,864752044,864789927,864446843,864378781,864202134,864840421,864379350,864844720,864345104,864529235,864329291,864793864,864349684,864134563,864944041,864404534,864892039,864548496,864605667,864530397,864588572,864140718,864464954,864518684,864930878,864938353,864767078]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk049Fits :
    firstPiece weight 864092160 864950318 49 69 = chunk049 := by decide +kernel
private def chunk050 : List ℕ := [864611423,864381261,864480214,864179801,864835910,864559360,864265636,864356635,864659057,864816682,864755005,864288441,864893971,864343223,864717324,864147079,864188215,864219020,864340688,864340778,864773130,864786065,864874012,864128419,864765671,864323518,864317811,864380274,864801197,864180827,864417101,864930820,864197934,864400448,864325178,864272845,864171323,864805512,864745135,864126006,864114799]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk050Fits :
    firstPiece weight 864092160 864950318 50 68 = chunk050 := by decide +kernel
private def chunk051 : List ℕ := [864236800,864924035,864806348,864634227,864102540,864850075,864946023,864143113,864180996,864320155,864699483,864890648,864928531,864585447,864638307,864192029,864838669,864773626,864814762,864173872,864845567,864609604,864582669,864822260,864178405,864362536,864334421,864835194,864532906,864545372,864290797,864778302,864723320,864750823,864825018,864822091,864484494]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk051Fits :
    firstPiece weight 864092160 864950318 51 67 = chunk051 := by decide +kernel
private def chunk052 : List ℕ := [864597191,864948967,864466420,864550580,864708205,864646528,864261865,864453030,864490913,864147829,864679487,864673171,864564469,864605605,864636410,864758078,864641350,864256694,864786921,864698412,864866446,864225377,864428136,864450679,864692406,864364220,864641700,864912558,864411278,864510775,864261920,864160029,864538152,864414622,864792354,864243974,864873712,864766758,864703280,864224515,864403751,864114204]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk052Fits :
    firstPiece weight 864092160 864950318 52 66 = chunk052 := by decide +kernel
private def chunk053 : List ℕ := [864237477,864278050,864315933,864360068,864337465,864652475,864295978,864631185,864496340,864556708,864940629,864736172,864919108,864532828,864187562,864695471,864495059,864222935,864603932,864609414,864906604,864512795,864855930,864611374,864298178,864364760,864544603,864638777,864141856,864138615,864530762,864286447,864821988,864496221,864347561,864812536]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk053Fits :
    firstPiece weight 864092160 864950318 53 65 = chunk053 := by decide +kernel
private def chunk054 : List ℕ := [864561049,864204552,864539759,864404914,864505809,864525768,864349121,864645635,864584350,864371849,864493467,864413191,864164657,864454779,864564249,864402171,864442382,864527014,864135691,864342898,864843671,864106140,864317076,864879044,864535179,864549204,864402268,864198531,864797965,864794724,864419086,864691987,864312818,864942556,864617816,864554338,864133925,864233401]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk054Fits :
    firstPiece weight 864092160 864950318 54 64 = chunk054 := by decide +kernel
private def chunk055 : List ℕ := [864735973,864674688,864199745,864428299,864537769,864375691,864825796,864793377,864758651,864325500,864920955,864776071,864520599,864171854,864442712,864332989,864505175,864116468,864899086,864542002,864390798,864848026,864522259,864381273,864631768]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk055Fits :
    firstPiece weight 864092160 864950318 55 63 = chunk055 := by decide +kernel
private def chunk056 : List ℕ := [864304743,864345879,864376684,864498352,864897716,864939058,864690524,864635274,864306660,864863828,864811220,864189904,864808357,864710814,864368599,864740840,864939325,864324333,864253165,864258647,864761292,864522088,864817480,864320928,864618033,864452140,864132505,864485874,864224680,864291262,864471105,864565279,864932792,864852799]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk056Fits :
    firstPiece weight 864092160 864950318 56 62 = chunk056 := by decide +kernel
private def chunk057 : List ℕ := [864367049,864452524,864543504,864937439,864126958,864579429,864551002,864282042,864619703,864223765,864777065,864499418,864784143,864880040,864745904,864815893,864812652,864827793,864414179,864573864,864800835,864332114,864357977,864369179,864499109,864161512,864739553,864568793,864652665,864815628]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk057Fits :
    firstPiece weight 864092160 864950318 57 61 = chunk057 := by decide +kernel
private def chunk058 : List ℕ := [864302133,864524585,864436076,864604110,864159302,864380536,864737785,864227683,864822417,864431094,864604484,864807243,864268242,864314400,864695397,864700879,864714818,864247455,864242282,864481894,864902817,864282447,864400930,864308548,864121313,864575452,864161838,864563950,864886818,864564531,864386118,864318497,864172507,864296574]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk058Fits :
    firstPiece weight 864092160 864950318 58 60 = chunk058 := by decide +kernel
private def chunk059 : List ℕ := [864841672,864678886,864863017,864173340,864818129,864330454,864335936,864838581,864665049,864406930,864827853,864207483,864186131,864769105,864501227,864694577,864543373,864217737,864929386,864787807,864884042,864117082,864666211,864218357,864948455]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk059Fits :
    firstPiece weight 864092160 864950318 59 59 = chunk059 := by decide +kernel
private def chunk060 : List ℕ := [864562068,864746199,864935015,864541997,864912048,864633162,864846726,864616304,864147879,864774680,864884660,864175968,864495953,864751907,864338293,864866566,864285184,864381419,864367961,864861064,864426136,864771520]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk060Fits :
    firstPiece weight 864092160 864950318 60 58 = chunk060 := by decide +kernel
private def chunk061 : List ℕ := [864384575,864513062,864454296,864725154,864223874,864761431,864698909,864396096,864400855,864391977,864458559,864638402,864732576,864235655,864232414,864470418,864495386,864162651,864647985,864626847,864510336,864509808,864391580,864784303]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk061Fits :
    firstPiece weight 864092160 864950318 61 57 = chunk061 := by decide +kernel
private def chunk062 : List ℕ := [864750228,864729834,864281974,864104585,864657885,864461444,864177124,864758549,864323521,864183686,864516217,864248339,864910918,864813956,864425387,864133136,864776758,864253556,864614246,864823397,864736623,864414516,864124969,864922873,864666735,864915129]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk062Fits :
    firstPiece weight 864092160 864950318 62 56 = chunk062 := by decide +kernel
private def chunk063 : List ℕ := [864257421,864868292,864920251,864321539,864641524,864298477,864548428,864269202,864879047,864659880,864465257,864911905,864613089,864921173,864265558,864789698,864170569]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk063Fits :
    firstPiece weight 864092160 864950318 63 55 = chunk063 := by decide +kernel
private def chunk064 : List ℕ := [864358707,864468687,864372553,864155377,864738351,864470473,864139629,864319472,864413646,864759405,864345791,864308282,864370465,864904475,864404921,864823319,864660550,864253341,864135113,864598580,864243676,864193444,864384969,864509036]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk064Fits :
    firstPiece weight 864092160 864950318 64 54 = chunk064 := by decide +kernel
private def chunk065 : List ℕ := [864835562,864363026,864429608,864609451,864703625,864206704,864203463,864311412,864561363,864529694,864112326,864684694,864358927,864394049,864544505,864208364,864465088,864110366,864158718,864688698,864862807]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk065Fits :
    firstPiece weight 864092160 864950318 65 53 = chunk065 := by decide +kernel
private def chunk066 : List ℕ := [864550944,864218209,864426133,864887406,864273759,864576001,864646368,864584502,864740345,864383193]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk066Fits :
    firstPiece weight 864092160 864950318 66 52 = chunk066 := by decide +kernel
private def chunk067 : List ℕ := [864271566,864882761,864806646,864587479,864712950,864188668,864113398,864280428,864737656,864411889,864169244,864180446,864247447,864258569,864578790,864480480,864158373,864919386,864409383]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk067Fits :
    firstPiece weight 864092160 864950318 67 51 = chunk067 := by decide +kernel
private def chunk068 : List ℕ := [864253135,864603599,864830570,864621232,864335772,864726995,864935444,864147680,864616580,864794366]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk068Fits :
    firstPiece weight 864092160 864950318 68 50 = chunk068 := by decide +kernel
private def chunk069 : List ℕ := [864302766,864503955,864185441,864435936,864512416,864216195,864800779,864747135,864291875,864139808,864725799,864157058]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk069Fits :
    firstPiece weight 864092160 864950318 69 49 = chunk069 := by decide +kernel
private def chunk070 : List ℕ := [864924696,864378632,864344926,864895342,864182157,864102206,864831420,864551422,864250038,864862658,864540551,864251004,864181698,864776127,864500604,864192826]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk070Fits :
    firstPiece weight 864092160 864950318 70 48 = chunk070 := by decide +kernel
private def chunk071 : List ℕ := [864254436,864265638,864833409,864270059,864839900,864422067,864152866,864682846,864374344,864939570,864124942]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk071Fits :
    firstPiece weight 864092160 864950318 71 47 = chunk071 := by decide +kernel
private def chunk072 : List ℕ := [864285747,864696475,864211328,864131911,864622892,864553004,864801398,864354338,864819421,864525080,864107562]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk072Fits :
    firstPiece weight 864092160 864950318 72 46 = chunk072 := by decide +kernel
private def chunk073 : List ℕ := [864850629,864708201,864938564,864780675,864270569,864131478,864189830]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk073Fits :
    firstPiece weight 864092160 864950318 73 45 = chunk073 := by decide +kernel
private def chunk074 : List ℕ := [864244371,864555607,864233500,864358871,864339661,864145260,864269327,864221335]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk074Fits :
    firstPiece weight 864092160 864950318 74 44 = chunk074 := by decide +kernel
private def chunk075 : List ℕ := [864391165,864302091,864553101]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk075Fits :
    firstPiece weight 864092160 864950318 75 43 = chunk075 := by decide +kernel
private def chunk076 : List ℕ := [864289433,864406517]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk076Fits :
    firstPiece weight 864092160 864950318 76 42 = chunk076 := by decide +kernel
private def chunk077 : List ℕ := [864937104,864738850,864575050,864139197,864620580]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk077Fits :
    firstPiece weight 864092160 864950318 77 41 = chunk077 := by decide +kernel
private def chunk078 : List ℕ := [864744887,864114266,864739288,864290182]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk078Fits :
    firstPiece weight 864092160 864950318 78 40 = chunk078 := by decide +kernel
private def chunk079 : List ℕ := [864220876]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk079Fits :
    firstPiece weight 864092160 864950318 79 39 = chunk079 := by decide +kernel
private def chunk080 : List ℕ := [864213851,864289926]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk080Fits :
    firstPiece weight 864092160 864950318 80 38 = chunk080 := by decide +kernel
private def chunk081 : List ℕ := [864397162,864789885]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk081Fits :
    firstPiece weight 864092160 864950318 81 37 = chunk081 := by decide +kernel
private def chunk082 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk082Fits :
    firstPiece weight 864092160 864950318 82 36 = chunk082 := by decide +kernel
private def chunk083 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk083Fits :
    firstPiece weight 864092160 864950318 83 35 = chunk083 := by decide +kernel
private def chunk084 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk084Fits :
    firstPiece weight 864092160 864950318 84 34 = chunk084 := by decide +kernel
private def chunk085 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk085Fits :
    firstPiece weight 864092160 864950318 85 33 = chunk085 := by decide +kernel
private def chunk086 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk086Fits :
    firstPiece weight 864092160 864950318 86 32 = chunk086 := by decide +kernel
private def chunk087 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk087Fits :
    firstPiece weight 864092160 864950318 87 31 = chunk087 := by decide +kernel
private def chunk088 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk088Fits :
    firstPiece weight 864092160 864950318 88 30 = chunk088 := by decide +kernel
private def chunk089 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk089Fits :
    firstPiece weight 864092160 864950318 89 29 = chunk089 := by decide +kernel
private def chunk090 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk090Fits :
    firstPiece weight 864092160 864950318 90 28 = chunk090 := by decide +kernel
private def chunk091 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk091Fits :
    firstPiece weight 864092160 864950318 91 27 = chunk091 := by decide +kernel
private def chunk092 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk092Fits :
    firstPiece weight 864092160 864950318 92 26 = chunk092 := by decide +kernel
private def chunk093 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk093Fits :
    firstPiece weight 864092160 864950318 93 25 = chunk093 := by decide +kernel
private def chunk094 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk094Fits :
    firstPiece weight 864092160 864950318 94 24 = chunk094 := by decide +kernel
private def chunk095 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk095Fits :
    firstPiece weight 864092160 864950318 95 23 = chunk095 := by decide +kernel
private def chunk096 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk096Fits :
    firstPiece weight 864092160 864950318 96 22 = chunk096 := by decide +kernel
private def chunk097 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk097Fits :
    firstPiece weight 864092160 864950318 97 21 = chunk097 := by decide +kernel
private def chunk098 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk098Fits :
    firstPiece weight 864092160 864950318 98 20 = chunk098 := by decide +kernel
private def chunk099 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk099Fits :
    firstPiece weight 864092160 864950318 99 19 = chunk099 := by decide +kernel
private def chunk100 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk100Fits :
    firstPiece weight 864092160 864950318 100 18 = chunk100 := by decide +kernel
private def chunk101 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk101Fits :
    firstPiece weight 864092160 864950318 101 17 = chunk101 := by decide +kernel
private def chunk102 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk102Fits :
    firstPiece weight 864092160 864950318 102 16 = chunk102 := by decide +kernel
private def chunk103 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk103Fits :
    firstPiece weight 864092160 864950318 103 15 = chunk103 := by decide +kernel
private def chunk104 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk104Fits :
    firstPiece weight 864092160 864950318 104 14 = chunk104 := by decide +kernel
private def chunk105 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk105Fits :
    firstPiece weight 864092160 864950318 105 13 = chunk105 := by decide +kernel
private def chunk106 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk106Fits :
    firstPiece weight 864092160 864950318 106 12 = chunk106 := by decide +kernel
private def chunk107 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk107Fits :
    firstPiece weight 864092160 864950318 107 11 = chunk107 := by decide +kernel
private def chunk108 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk108Fits :
    firstPiece weight 864092160 864950318 108 10 = chunk108 := by decide +kernel
private def chunk109 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk109Fits :
    firstPiece weight 864092160 864950318 109 9 = chunk109 := by decide +kernel
private def chunk110 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk110Fits :
    firstPiece weight 864092160 864950318 110 8 = chunk110 := by decide +kernel
private def chunk111 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk111Fits :
    firstPiece weight 864092160 864950318 111 7 = chunk111 := by decide +kernel
private def chunk112 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk112Fits :
    firstPiece weight 864092160 864950318 112 6 = chunk112 := by decide +kernel
private def chunk113 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk113Fits :
    firstPiece weight 864092160 864950318 113 5 = chunk113 := by decide +kernel
private def chunk114 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk114Fits :
    firstPiece weight 864092160 864950318 114 4 = chunk114 := by decide +kernel
private def chunk115 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk115Fits :
    firstPiece weight 864092160 864950318 115 3 = chunk115 := by decide +kernel
private def chunk116 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk116Fits :
    firstPiece weight 864092160 864950318 116 2 = chunk116 := by decide +kernel
private def chunk117 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk117Fits :
    firstPiece weight 864092160 864950318 117 1 = chunk117 := by decide +kernel
private def chunk118 : List ℕ := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk118Fits :
    firstPiece weight 864092160 864950318 118 0 = chunk118 := by decide +kernel
private def group00 : List ℕ := chunk000 ++ chunk001 ++ chunk002 ++ chunk003 ++ chunk004 ++ chunk005 ++ chunk006 ++ chunk007
private theorem group00Fits :
    (([0,1,2,3,4,5,6,7] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group00 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk000Fits,chunk001Fits,chunk002Fits,chunk003Fits,chunk004Fits,chunk005Fits,chunk006Fits,chunk007Fits,group00] <;> rfl

private def group01 : List ℕ := chunk008 ++ chunk009 ++ chunk010 ++ chunk011 ++ chunk012 ++ chunk013 ++ chunk014 ++ chunk015
private theorem group01Fits :
    (([8,9,10,11,12,13,14,15] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group01 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk008Fits,chunk009Fits,chunk010Fits,chunk011Fits,chunk012Fits,chunk013Fits,chunk014Fits,chunk015Fits,group01] <;> rfl

private def group02 : List ℕ := chunk016 ++ chunk017 ++ chunk018 ++ chunk019 ++ chunk020 ++ chunk021 ++ chunk022 ++ chunk023
private theorem group02Fits :
    (([16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group02 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk016Fits,chunk017Fits,chunk018Fits,chunk019Fits,chunk020Fits,chunk021Fits,chunk022Fits,chunk023Fits,group02] <;> rfl

private def group03 : List ℕ := chunk024 ++ chunk025 ++ chunk026 ++ chunk027 ++ chunk028 ++ chunk029 ++ chunk030 ++ chunk031
private theorem group03Fits :
    (([24,25,26,27,28,29,30,31] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group03 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk024Fits,chunk025Fits,chunk026Fits,chunk027Fits,chunk028Fits,chunk029Fits,chunk030Fits,chunk031Fits,group03] <;> rfl

private def group04 : List ℕ := chunk032 ++ chunk033 ++ chunk034 ++ chunk035 ++ chunk036 ++ chunk037 ++ chunk038 ++ chunk039
private theorem group04Fits :
    (([32,33,34,35,36,37,38,39] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group04 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk032Fits,chunk033Fits,chunk034Fits,chunk035Fits,chunk036Fits,chunk037Fits,chunk038Fits,chunk039Fits,group04] <;> rfl

private def group05 : List ℕ := chunk040 ++ chunk041 ++ chunk042 ++ chunk043 ++ chunk044 ++ chunk045 ++ chunk046 ++ chunk047
private theorem group05Fits :
    (([40,41,42,43,44,45,46,47] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group05 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk040Fits,chunk041Fits,chunk042Fits,chunk043Fits,chunk044Fits,chunk045Fits,chunk046Fits,chunk047Fits,group05] <;> rfl

private def group06 : List ℕ := chunk048 ++ chunk049 ++ chunk050 ++ chunk051 ++ chunk052 ++ chunk053 ++ chunk054 ++ chunk055
private theorem group06Fits :
    (([48,49,50,51,52,53,54,55] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group06 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk048Fits,chunk049Fits,chunk050Fits,chunk051Fits,chunk052Fits,chunk053Fits,chunk054Fits,chunk055Fits,group06] <;> rfl

private def group07 : List ℕ := chunk056 ++ chunk057 ++ chunk058 ++ chunk059 ++ chunk060 ++ chunk061 ++ chunk062 ++ chunk063
private theorem group07Fits :
    (([56,57,58,59,60,61,62,63] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group07 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk056Fits,chunk057Fits,chunk058Fits,chunk059Fits,chunk060Fits,chunk061Fits,chunk062Fits,chunk063Fits,group07] <;> rfl

private def group08 : List ℕ := chunk064 ++ chunk065 ++ chunk066 ++ chunk067 ++ chunk068 ++ chunk069 ++ chunk070 ++ chunk071
private theorem group08Fits :
    (([64,65,66,67,68,69,70,71] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group08 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk064Fits,chunk065Fits,chunk066Fits,chunk067Fits,chunk068Fits,chunk069Fits,chunk070Fits,chunk071Fits,group08] <;> rfl

private def group09 : List ℕ := chunk072 ++ chunk073 ++ chunk074 ++ chunk075 ++ chunk076 ++ chunk077 ++ chunk078 ++ chunk079
private theorem group09Fits :
    (([72,73,74,75,76,77,78,79] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group09 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk072Fits,chunk073Fits,chunk074Fits,chunk075Fits,chunk076Fits,chunk077Fits,chunk078Fits,chunk079Fits,group09] <;> rfl

private def group10 : List ℕ := chunk080 ++ chunk081 ++ chunk082 ++ chunk083 ++ chunk084 ++ chunk085 ++ chunk086 ++ chunk087
private theorem group10Fits :
    (([80,81,82,83,84,85,86,87] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group10 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk080Fits,chunk081Fits,chunk082Fits,chunk083Fits,chunk084Fits,chunk085Fits,chunk086Fits,chunk087Fits,group10] <;> rfl

private def group11 : List ℕ := chunk088 ++ chunk089 ++ chunk090 ++ chunk091 ++ chunk092 ++ chunk093 ++ chunk094 ++ chunk095
private theorem group11Fits :
    (([88,89,90,91,92,93,94,95] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group11 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk088Fits,chunk089Fits,chunk090Fits,chunk091Fits,chunk092Fits,chunk093Fits,chunk094Fits,chunk095Fits,group11] <;> rfl

private def group12 : List ℕ := chunk096 ++ chunk097 ++ chunk098 ++ chunk099 ++ chunk100 ++ chunk101 ++ chunk102 ++ chunk103
private theorem group12Fits :
    (([96,97,98,99,100,101,102,103] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group12 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk096Fits,chunk097Fits,chunk098Fits,chunk099Fits,chunk100Fits,chunk101Fits,chunk102Fits,chunk103Fits,group12] <;> rfl

private def group13 : List ℕ := chunk104 ++ chunk105 ++ chunk106 ++ chunk107 ++ chunk108 ++ chunk109 ++ chunk110 ++ chunk111
private theorem group13Fits :
    (([104,105,106,107,108,109,110,111] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group13 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk104Fits,chunk105Fits,chunk106Fits,chunk107Fits,chunk108Fits,chunk109Fits,chunk110Fits,chunk111Fits,group13] <;> rfl

private def group14 : List ℕ := chunk112 ++ chunk113 ++ chunk114 ++ chunk115 ++ chunk116 ++ chunk117 ++ chunk118
private theorem group14Fits :
    (([112,113,114,115,116,117,118] : List ℕ).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) = group14 := by
  simp only [List.flatMap_cons,List.flatMap_nil,chunk112Fits,chunk113Fits,chunk114Fits,chunk115Fits,chunk116Fits,chunk117Fits,chunk118Fits,group14] <;> rfl

private def raw : List ℕ := group00 ++ group01 ++ group02 ++ group03 ++ group04 ++ group05 ++ group06 ++ group07 ++ group08 ++ group09 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14

private def index_table : List.range 119 = [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++ [16,17,18,19,20,21,22,23] ++ [24,25,26,27,28,29,30,31] ++ [32,33,34,35,36,37,38,39] ++ [40,41,42,43,44,45,46,47] ++ [48,49,50,51,52,53,54,55] ++ [56,57,58,59,60,61,62,63] ++ [64,65,66,67,68,69,70,71] ++ [72,73,74,75,76,77,78,79] ++ [80,81,82,83,84,85,86,87] ++ [88,89,90,91,92,93,94,95] ++ [96,97,98,99,100,101,102,103] ++ [104,105,106,107,108,109,110,111] ++ [112,113,114,115,116,117,118] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exact_raw : emit weight 864092160 864950318 (List.range 119) 4 0 = raw := by
  calc
    _ = ((List.range 119).flatMap (fun j => firstPiece weight 864092160 864950318 j (119-(j+1)))) := by
      simpa only [List.range_eq_range', Nat.zero_add, List.flatMap_def] using (pieces weight 864092160 864950318 0 119)
    _ = raw := by
      rw [index_table]
      simp only [List.flatMap_append,group00Fits,group01Fits,group02Fits,group03Fits,group04Fits,group05Fits,group06Fits,group07Fits,group08Fits,group09Fits,group10Fits,group11Fits,group12Fits,group13Fits,group14Fits,raw]

private def points : List ℕ := raw.map (fun q => q-864092160)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def exact_size : tally 20 points = 4860 := by decide +kernel

private def excluded : ∀ i ∈ range 132 \ range 119, 864950317<weight i := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def first69 : (FourthRep.primes 367).card=69 ∧
    (∑ p ∈ FourthRep.primes 367, FourthRep.weight p)=864950318 := by decide +kernel

private theorem low_iff (q : ℕ) (lower : 864092160≤q) (upper : q<864950318) :
    FourthRep.Reach 4 q ↔ q∈raw := by
  rw [← exact_raw, emit_mem, Index81.index_iff, ← narrow_index weight 119 864950317 q (by decide) (by omega) excluded,
    ← reaches_list]
  simp only [Nat.zero_add]
  exact ⟨fun ⟨xs,sub,card,total⟩ => ⟨xs,sub,card,total,lower,upper⟩,
    fun ⟨xs,sub,card,total,_,_⟩ => ⟨xs,sub,card,total⟩⟩

private theorem represented (q : ℕ) (lo : 864092160≤q) (hi : q<864950318) :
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

private theorem raw_bounds (q : ℕ) (seen : q ∈ raw) : 864092160≤q ∧ q<864950318 := by
  rw [← exact_raw,emit_mem] at seen
  obtain ⟨xs,sub,card,total,lo,hi⟩ := seen
  exact ⟨lo,hi⟩

private theorem support (i : ℕ) :
    i∈points.toFinset ↔ i∈range 858158 ∧ OMA.S_oeis_a121571.Rep (240*(864092160+i)+85) := by
  rw [List.mem_toFinset]
  constructor
  · intro hit
    obtain ⟨q,seen,same⟩ := List.mem_map.mp hit
    have bound := raw_bounds q seen
    change q-864092160=i at same
    have index : 864092160+i=q := by omega
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    rw [index]
    exact (represented q bound.1 bound.2).mpr seen
  · rintro ⟨small,hit⟩
    have small := Finset.mem_range.mp small
    exact List.mem_map.mpr ⟨864092160+i,(represented _ (by omega) (by omega)).mp hit,by omega⟩

set_option maxRecDepth 10000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
  refine complement_count (range 858158) points.toFinset _ (fun i => OMA.S_oeis_a121571.Rep (240*(864092160+i)+85))
    support ?_ 4860 853298 ?_ ((tally_eq 20 points).symm.trans exact_size)
  · intro i
    exact Finset.mem_filter
  · rw [Finset.card_range]
end Sparse85

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := Sparse85.answer
