import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt0 : ∀ i ∈ range 12, atPrime (0+i) < 764 ∧ smallPrimeFlag (atPrime (0+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt12 : ∀ i ∈ range 12, atPrime (12+i) < 764 ∧ smallPrimeFlag (atPrime (12+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt24 : ∀ i ∈ range 12, atPrime (24+i) < 764 ∧ smallPrimeFlag (atPrime (24+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt36 : ∀ i ∈ range 12, atPrime (36+i) < 764 ∧ smallPrimeFlag (atPrime (36+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt48 : ∀ i ∈ range 12, atPrime (48+i) < 764 ∧ smallPrimeFlag (atPrime (48+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt60 : ∀ i ∈ range 12, atPrime (60+i) < 764 ∧ smallPrimeFlag (atPrime (60+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt72 : ∀ i ∈ range 12, atPrime (72+i) < 764 ∧ smallPrimeFlag (atPrime (72+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt84 : ∀ i ∈ range 12, atPrime (84+i) < 764 ∧ smallPrimeFlag (atPrime (84+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt96 : ∀ i ∈ range 12, atPrime (96+i) < 764 ∧ smallPrimeFlag (atPrime (96+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt108 : ∀ i ∈ range 12, atPrime (108+i) < 764 ∧ smallPrimeFlag (atPrime (108+i)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def entriesAt120 : ∀ i ∈ range 12, atPrime (120+i) < 764 ∧ smallPrimeFlag (atPrime (120+i)) = true := by decide +kernel

private theorem entriesAt (i : ℕ) (hi : i < 132) : atPrime i < 764 ∧ smallPrimeFlag (atPrime i) = true := by
  by_cases h0 : i < 12
  · have checked := entriesAt0 (i-0) (mem_range.mpr (by omega))
    rwa [show 0+(i-0)=i by omega] at checked
  by_cases h12 : i < 24
  · have checked := entriesAt12 (i-12) (mem_range.mpr (by omega))
    rwa [show 12+(i-12)=i by omega] at checked
  by_cases h24 : i < 36
  · have checked := entriesAt24 (i-24) (mem_range.mpr (by omega))
    rwa [show 24+(i-24)=i by omega] at checked
  by_cases h36 : i < 48
  · have checked := entriesAt36 (i-36) (mem_range.mpr (by omega))
    rwa [show 36+(i-36)=i by omega] at checked
  by_cases h48 : i < 60
  · have checked := entriesAt48 (i-48) (mem_range.mpr (by omega))
    rwa [show 48+(i-48)=i by omega] at checked
  by_cases h60 : i < 72
  · have checked := entriesAt60 (i-60) (mem_range.mpr (by omega))
    rwa [show 60+(i-60)=i by omega] at checked
  by_cases h72 : i < 84
  · have checked := entriesAt72 (i-72) (mem_range.mpr (by omega))
    rwa [show 72+(i-72)=i by omega] at checked
  by_cases h84 : i < 96
  · have checked := entriesAt84 (i-84) (mem_range.mpr (by omega))
    rwa [show 84+(i-84)=i by omega] at checked
  by_cases h96 : i < 108
  · have checked := entriesAt96 (i-96) (mem_range.mpr (by omega))
    rwa [show 96+(i-96)=i by omega] at checked
  by_cases h108 : i < 120
  · have checked := entriesAt108 (i-108) (mem_range.mpr (by omega))
    rwa [show 108+(i-108)=i by omega] at checked
  have checked := entriesAt120 (i-120) (mem_range.mpr (by omega))
  rwa [show 120+(i-120)=i by omega] at checked

private theorem entries : ∀ i ∈ range 132, atPrime i<764 ∧ smallPrimeFlag (atPrime i)=true :=
  fun i hi => entriesAt i (mem_range.mp hi)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt0 : ∀ i ∈ range 1, checkChunk (0+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt1 : ∀ i ∈ range 1, checkChunk (1+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt2 : ∀ i ∈ range 1, checkChunk (2+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt3 : ∀ i ∈ range 1, checkChunk (3+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt4 : ∀ i ∈ range 1, checkChunk (4+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt5 : ∀ i ∈ range 1, checkChunk (5+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt6 : ∀ i ∈ range 1, checkChunk (6+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt7 : ∀ i ∈ range 1, checkChunk (7+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt8 : ∀ i ∈ range 1, checkChunk (8+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt9 : ∀ i ∈ range 1, checkChunk (9+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt10 : ∀ i ∈ range 1, checkChunk (10+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt11 : ∀ i ∈ range 1, checkChunk (11+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt12 : ∀ i ∈ range 1, checkChunk (12+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt13 : ∀ i ∈ range 1, checkChunk (13+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt14 : ∀ i ∈ range 1, checkChunk (14+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt15 : ∀ i ∈ range 1, checkChunk (15+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt16 : ∀ i ∈ range 1, checkChunk (16+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt17 : ∀ i ∈ range 1, checkChunk (17+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt18 : ∀ i ∈ range 1, checkChunk (18+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt19 : ∀ i ∈ range 1, checkChunk (19+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt20 : ∀ i ∈ range 1, checkChunk (20+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt21 : ∀ i ∈ range 1, checkChunk (21+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt22 : ∀ i ∈ range 1, checkChunk (22+i) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def knownAt23 : ∀ i ∈ range 1, checkChunk (23+i) = true := by decide +kernel

private theorem knownAt (i : ℕ) (hi : i < 24) : checkChunk i = true := by
  by_cases h0 : i < 1
  · have checked := knownAt0 (i-0) (mem_range.mpr (by omega))
    rwa [show 0+(i-0)=i by omega] at checked
  by_cases h1 : i < 2
  · have checked := knownAt1 (i-1) (mem_range.mpr (by omega))
    rwa [show 1+(i-1)=i by omega] at checked
  by_cases h2 : i < 3
  · have checked := knownAt2 (i-2) (mem_range.mpr (by omega))
    rwa [show 2+(i-2)=i by omega] at checked
  by_cases h3 : i < 4
  · have checked := knownAt3 (i-3) (mem_range.mpr (by omega))
    rwa [show 3+(i-3)=i by omega] at checked
  by_cases h4 : i < 5
  · have checked := knownAt4 (i-4) (mem_range.mpr (by omega))
    rwa [show 4+(i-4)=i by omega] at checked
  by_cases h5 : i < 6
  · have checked := knownAt5 (i-5) (mem_range.mpr (by omega))
    rwa [show 5+(i-5)=i by omega] at checked
  by_cases h6 : i < 7
  · have checked := knownAt6 (i-6) (mem_range.mpr (by omega))
    rwa [show 6+(i-6)=i by omega] at checked
  by_cases h7 : i < 8
  · have checked := knownAt7 (i-7) (mem_range.mpr (by omega))
    rwa [show 7+(i-7)=i by omega] at checked
  by_cases h8 : i < 9
  · have checked := knownAt8 (i-8) (mem_range.mpr (by omega))
    rwa [show 8+(i-8)=i by omega] at checked
  by_cases h9 : i < 10
  · have checked := knownAt9 (i-9) (mem_range.mpr (by omega))
    rwa [show 9+(i-9)=i by omega] at checked
  by_cases h10 : i < 11
  · have checked := knownAt10 (i-10) (mem_range.mpr (by omega))
    rwa [show 10+(i-10)=i by omega] at checked
  by_cases h11 : i < 12
  · have checked := knownAt11 (i-11) (mem_range.mpr (by omega))
    rwa [show 11+(i-11)=i by omega] at checked
  by_cases h12 : i < 13
  · have checked := knownAt12 (i-12) (mem_range.mpr (by omega))
    rwa [show 12+(i-12)=i by omega] at checked
  by_cases h13 : i < 14
  · have checked := knownAt13 (i-13) (mem_range.mpr (by omega))
    rwa [show 13+(i-13)=i by omega] at checked
  by_cases h14 : i < 15
  · have checked := knownAt14 (i-14) (mem_range.mpr (by omega))
    rwa [show 14+(i-14)=i by omega] at checked
  by_cases h15 : i < 16
  · have checked := knownAt15 (i-15) (mem_range.mpr (by omega))
    rwa [show 15+(i-15)=i by omega] at checked
  by_cases h16 : i < 17
  · have checked := knownAt16 (i-16) (mem_range.mpr (by omega))
    rwa [show 16+(i-16)=i by omega] at checked
  by_cases h17 : i < 18
  · have checked := knownAt17 (i-17) (mem_range.mpr (by omega))
    rwa [show 17+(i-17)=i by omega] at checked
  by_cases h18 : i < 19
  · have checked := knownAt18 (i-18) (mem_range.mpr (by omega))
    rwa [show 18+(i-18)=i by omega] at checked
  by_cases h19 : i < 20
  · have checked := knownAt19 (i-19) (mem_range.mpr (by omega))
    rwa [show 19+(i-19)=i by omega] at checked
  by_cases h20 : i < 21
  · have checked := knownAt20 (i-20) (mem_range.mpr (by omega))
    rwa [show 20+(i-20)=i by omega] at checked
  by_cases h21 : i < 22
  · have checked := knownAt21 (i-21) (mem_range.mpr (by omega))
    rwa [show 21+(i-21)=i by omega] at checked
  by_cases h22 : i < 23
  · have checked := knownAt22 (i-22) (mem_range.mpr (by omega))
    rwa [show 22+(i-22)=i by omega] at checked
  have checked := knownAt23 (i-23) (mem_range.mpr (by omega))
  rwa [show 23+(i-23)=i by omega] at checked

private theorem known : (List.range 24).all checkChunk=true :=
  List.all_eq_true.mpr (fun i hi => knownAt i (List.mem_range.mp hi))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt0 : ∀ i ∈ range 12, atPrime (0+i) < atPrime ((0+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt12 : ∀ i ∈ range 12, atPrime (12+i) < atPrime ((12+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt24 : ∀ i ∈ range 12, atPrime (24+i) < atPrime ((24+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt36 : ∀ i ∈ range 12, atPrime (36+i) < atPrime ((36+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt48 : ∀ i ∈ range 12, atPrime (48+i) < atPrime ((48+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt60 : ∀ i ∈ range 12, atPrime (60+i) < atPrime ((60+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt72 : ∀ i ∈ range 12, atPrime (72+i) < atPrime ((72+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt84 : ∀ i ∈ range 12, atPrime (84+i) < atPrime ((84+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt96 : ∀ i ∈ range 12, atPrime (96+i) < atPrime ((96+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt108 : ∀ i ∈ range 12, atPrime (108+i) < atPrime ((108+i)+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def orderedAt120 : ∀ i ∈ range 11, atPrime (120+i) < atPrime ((120+i)+1) := by decide +kernel

private theorem orderedAt (i : ℕ) (hi : i < 131) : atPrime i < atPrime (i+1) := by
  by_cases h0 : i < 12
  · have checked := orderedAt0 (i-0) (mem_range.mpr (by omega))
    rwa [show 0+(i-0)=i by omega] at checked
  by_cases h12 : i < 24
  · have checked := orderedAt12 (i-12) (mem_range.mpr (by omega))
    rwa [show 12+(i-12)=i by omega] at checked
  by_cases h24 : i < 36
  · have checked := orderedAt24 (i-24) (mem_range.mpr (by omega))
    rwa [show 24+(i-24)=i by omega] at checked
  by_cases h36 : i < 48
  · have checked := orderedAt36 (i-36) (mem_range.mpr (by omega))
    rwa [show 36+(i-36)=i by omega] at checked
  by_cases h48 : i < 60
  · have checked := orderedAt48 (i-48) (mem_range.mpr (by omega))
    rwa [show 48+(i-48)=i by omega] at checked
  by_cases h60 : i < 72
  · have checked := orderedAt60 (i-60) (mem_range.mpr (by omega))
    rwa [show 60+(i-60)=i by omega] at checked
  by_cases h72 : i < 84
  · have checked := orderedAt72 (i-72) (mem_range.mpr (by omega))
    rwa [show 72+(i-72)=i by omega] at checked
  by_cases h84 : i < 96
  · have checked := orderedAt84 (i-84) (mem_range.mpr (by omega))
    rwa [show 84+(i-84)=i by omega] at checked
  by_cases h96 : i < 108
  · have checked := orderedAt96 (i-96) (mem_range.mpr (by omega))
    rwa [show 96+(i-96)=i by omega] at checked
  by_cases h108 : i < 120
  · have checked := orderedAt108 (i-108) (mem_range.mpr (by omega))
    rwa [show 108+(i-108)=i by omega] at checked
  have checked := orderedAt120 (i-120) (mem_range.mpr (by omega))
  rwa [show 120+(i-120)=i by omega] at checked

private theorem ordered : ∀ i ∈ range 131, atPrime i < atPrime (i+1) :=
  fun i hi => orderedAt i (mem_range.mp hi)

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




end SparseExchangePoints

namespace SparseExchangePoints

open Finset FourthExchange

private theorem one_swap
    {q : ℕ} (lo : 140121294 ≤ q) (hi : q < 146468356) (rep : FourthRep.Reach 50 q) :
    q = 140121294 ∨ ∃ i < 50, ∃ j < 82,
      q = 140121294 + Limits.down 50 i + Limits.up 50 (50+j) := by
  have check : Limits.checkBounds 50 1 (146468356-1) = true := by decide +kernel
  have bound : q ≤ 146468356-1 := by omega
  have yes := (ThinIndex.iff_index 50 q).mp rep
  obtain ⟨a, ha, b, hb, same, size, total⟩ :=
    (Limits.bounded 50 1 (146468356-1) q check bound).mp yes
  have init : Limits.initial 50 = 140121294 := by decide +kernel
  rw [init] at total
  by_cases empty : b.card = 0
  · have bz := Finset.card_eq_zero.mp empty
    have az := Finset.card_eq_zero.mp (same.trans empty)
    exact Or.inl (by simpa [az,bz] using total)
  · have cb : b.card = 1 := by omega
    obtain ⟨i,ia⟩ := Finset.card_eq_one.mp (same.trans cb)
    obtain ⟨j,jb⟩ := Finset.card_eq_one.mp cb
    have il : i ∈ Limits.low 50 := ha (ia.symm ▸ Finset.mem_singleton_self i)
    have jh : j ∈ Limits.high 50 := hb (jb.symm ▸ Finset.mem_singleton_self j)
    have ilt : i < 50 := Finset.mem_range.mp il
    have js := Finset.mem_sdiff.mp jh
    have jl : j < 132 := Finset.mem_range.mp js.1
    have jge : 50 ≤ j := Nat.le_of_not_gt (fun h => js.2 (Finset.mem_range.mpr h))
    refine Or.inr ⟨i, ilt, j-50, by omega, ?_⟩
    rw [show 50+(j-50) = j by omega]
    simpa [ia,jb] using total

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values0 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (0+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (0+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values5 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (5+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (5+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values10 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (10+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (10+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values15 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (15+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (15+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values20 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (20+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (20+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values25 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (25+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (25+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values30 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (30+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (30+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values35 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (35+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (35+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values40 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (40+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (40+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private def values45 : ∀ i ∈ range 5, ∀ j ∈ range 82,
    140121294 + Limits.down 50 (45+i) + Limits.up 50 (50+j) < 146468356 → 140121294 + Limits.down 50 (45+i) + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by decide +kernel

private theorem checked (i : ℕ) (hi : i < 50) (j : ℕ) (hj : j < 82)
    (inside : 140121294 + Limits.down 50 i + Limits.up 50 (50+j) < 146468356) :
    140121294 + Limits.down 50 i + Limits.up 50 (50+j) ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ) := by
  by_cases h0 : i < 5
  ·
    have h := values0 (i-0) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 0+(i-0)=i by omega] at h
    exact h inside
  by_cases h5 : i < 10
  ·
    have h := values5 (i-5) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 5+(i-5)=i by omega] at h
    exact h inside
  by_cases h10 : i < 15
  ·
    have h := values10 (i-10) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 10+(i-10)=i by omega] at h
    exact h inside
  by_cases h15 : i < 20
  ·
    have h := values15 (i-15) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 15+(i-15)=i by omega] at h
    exact h inside
  by_cases h20 : i < 25
  ·
    have h := values20 (i-20) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 20+(i-20)=i by omega] at h
    exact h inside
  by_cases h25 : i < 30
  ·
    have h := values25 (i-25) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 25+(i-25)=i by omega] at h
    exact h inside
  by_cases h30 : i < 35
  ·
    have h := values30 (i-30) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 30+(i-30)=i by omega] at h
    exact h inside
  by_cases h35 : i < 40
  ·
    have h := values35 (i-35) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 35+(i-35)=i by omega] at h
    exact h inside
  by_cases h40 : i < 45
  ·
    have h := values40 (i-40) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
    rw [show 40+(i-40)=i by omega] at h
    exact h inside
 
  have h := values45 (i-45) (mem_range.mpr (by omega)) j (mem_range.mpr hj)
  rw [show 45+(i-45)=i by omega] at h
  exact h inside

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro q lo hi rep
  have hit := (class66 q (by omega)).mp rep
  rcases one_swap lo hi hit with eq | ⟨i,il,j,jl,eq⟩
  · rw [eq]
    decide
  · have inBand : 140121294 + Limits.down 50 i + Limits.up 50 (50+j) < 146468356 := eq ▸ hi
    rw [eq]
    exact checked i il j jl inBand

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
