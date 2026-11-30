import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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

private theorem excludesSmall (base cap j smallA smallB : ℕ)
    (down up qs lowSums highSums : List ℕ)
    (downSorted : down.Pairwise (· ≤ ·)) (upSorted : up.Pairwise (· ≤ ·))
    (upper : ∀ q ∈ qs, q ≤ base+cap)
    (floorA : ∀ a ⊆ down.toFinset, a.card=j → smallA ≤ ∑ i ∈ a,i)
    (floorB : ∀ b ⊆ up.toFinset, b.card=j → smallB ≤ ∑ i ∈ b,i)
    (low : scan (fun n => !(lowSums.contains n)) down j (cap-smallB) 0 = false)
    (high : scan (fun n => !(highSums.contains n)) up j (cap-smallA) 0 = false)
    (disjoint : ∀ h ∈ highSums, ∀ q ∈ qs, base+h≤q → q-base-h ∉ lowSums)
    (a b : Finset ℕ) (ha : a ⊆ down.toFinset) (hb : b ⊆ up.toFinset)
    (ca : a.card=j) (cb : b.card=j) {q : ℕ} (hq : q∈qs) :
    q ≠ base + (∑ i ∈ a,i) + (∑ i ∈ b,i) := by
  intro equality
  let x := ∑ i ∈ a,i
  let y := ∑ i ∈ b,i
  have ma : smallA≤x := floorA a ha ca
  have mb : smallB≤y := floorB b hb cb
  have qmax := upper q hq
  have eql : q=base+x+y := equality
  have hx : x∈lowSums := by
    by_contra no
    have flag : (!(lowSums.contains x)) = true := by simp [no]
    have contrad := detects (fun n => !(lowSums.contains n)) down a j (cap-smallB) 0
      downSorted ha ca (by change x≤cap-smallB; omega)
      (by simpa only [Nat.zero_add] using flag)
    rw [low] at contrad
    contradiction
  have hy : y∈highSums := by
    by_contra no
    have flag : (!(highSums.contains y)) = true := by simp [no]
    have contrad := detects (fun n => !(highSums.contains n)) up b j (cap-smallA) 0
      upSorted hb cb (by change y≤cap-smallA; omega)
      (by simpa only [Nat.zero_add] using flag)
    rw [high] at contrad
    contradiction
  have blocked := disjoint y hy q hq (by omega)
  exact blocked ((show q-base-y=x by omega).symm ▸ hx)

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

private def queries : List ℕ := [158488039,158670719,158747588,158866564,159033375,159132150,159227781,160062226,160106035,160301032,160317815,160473637,160473688,160473746,160473975,160474170,160474793,160476574,160477475,160481436,160485401,160487872,160493959,160506504,160523034,160524116,160531318,160536968,160557590,160579509,160591953,160635919,160671370,160735053,160842499,160907212,160942589,161019792,161031345,161061786,161152991,161290098,161478666,161557563,161557767,161601764,161700710,161941441,161956750,162029048,162527312,162639817,163005182,163005215,163014599,163414926,163714445,163714584,163912186,164205898,164618157,164644150,164751234,164945640]

set_option maxRecDepth 20000 in
private def qBound : ∀ q ∈ queries, q ≤ 140121294+24824346 := by decide +kernel
set_option maxRecDepth 20000 in
private def qAbove : ∀ q ∈ queries, 140121294<q := by decide +kernel


private def lowSums1 : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def highSums1 : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowComplete1 :
    scan (fun n => !(lowSums1.contains n)) downCost 1 22342165 0 = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def highComplete1 :
    scan (fun n => !(highSums1.contains n)) upCost 1 24824346 0 = false := by decide +kernel

private def good1 (h : ℕ) : Bool :=
    queries.all (fun q => decide (q<140121294+h) || !(lowSums1.contains (q-140121294-h)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At0 : good1 2482181 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At1 : good1 4121116 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At2 : good1 5878950 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At3 : good1 7761299 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At4 : good1 8417408 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At5 : good1 10474737 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At6 : good1 11922654 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At7 : good1 12670189 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At8 : good1 16652701 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good1At9 : good1 22956131 = true := by decide +kernel

private theorem good1All (h : ℕ) (mem : h∈highSums1) : good1 h = true := by
  have alternatives : h=2482181 ∨ h=4121116 ∨ h=5878950 ∨ h=7761299 ∨ h=8417408 ∨ h=10474737 ∨ h=11922654 ∨ h=12670189 ∨ h=16652701 ∨ h=22956131 := by
    simpa only [highSums1, List.mem_cons,List.not_mem_nil,or_false] using mem
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good1At0
  · exact good1At1
  · exact good1At2
  · exact good1At3
  · exact good1At4
  · exact good1At5
  · exact good1At6
  · exact good1At7
  · exact good1At8
  · exact good1At9
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludesSmall 140121294 24824346 1 0 2482181 downCost upCost queries lowSums1 highSums1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181] : List ℕ).toFinset upCost.toFinset 1 2482181 2482181
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact lowComplete1
  · exact highComplete1
  · intro h hm q qm inside hit
    have allGood := good1All h hm
    unfold good1 at allGood
    have good := List.all_eq_true.mp allGood q qm
    have ge : ¬q<140121294+h := by omega
    have flag := List.contains_iff_mem.mpr hit
    have impossible : false = true := by
      simpa only [decide_eq_false ge, flag, Bool.not_true, Bool.false_or] using good
    cases impossible
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq


private def lowSums2 : List ℕ := [460808,1775446,2236254,2597267,2992353,3058075,3453161,3751788,4212596,4372713,4767799,5527234,5589620,5797013,6257821,6349055,6744141,7521514,7572459,7780267,7982322,8241075,8274644,8394280,8510580,8735452,8789366,8971388,9296960,9548801,9555713,9583831,9778237,10044639,10050090,10118781,10239045,10286026,10323573,10377534,10513867,10772620,10784381,10815026,10871911,11107847,11114545,11266997,11273302,11275834,11359277,11502933,11524289,11532055,11553683,11575353,11889654,11985097,12002159,12026432,12099019,12181098,12262368,12350462,12375504,12462967,12500423,12576184,12588030,12590472,12770590,12828761,12889991,12920840,12961231,12971908,13048838,13289569,13299735,13315926,13318527,13335619,13376480,13412293,13432716,13467685,13509679,13530025,13577280,13586882,13622259,13665100,13686972,13711812,13777605,13794418,13807379,13837288,13858101,13893552,13928493,13937518,13949962,13970487,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14047690,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834,14071657,14075361,14083067,14106898,14121556,14147780,14255226,14275869,14307593,14318909,14354360,14363476,14398326,14410770,14432689,14458961,14466163,14483775,14486921,14496320,14502407,14504878,14508843,14512804,14513705,14515486,14516109,14516304,14516533,14516591,14516642,14566814,14599426,14604207,14747354,14866333,14882007,14994512,15097690,15151926,15185297,15243131,15276077,15285125,15301781,15362328,15380844,15397705,15426028,15462418,15492776,15569175,15569864,15575250,15580383,15633547,15641442,15668998,15712964,15725408,15747327,15753947,15773599,15780801,15796158,15798413,15810958,15817045,15819516,15821114,15823481,15827442,15828343,15830124,15830747,15830942,15831171,15831229,15831280,15964261,15973747,16032094,16054911,16064952,16106946,16120586,16184149,16219526,16252211,16284239,16290847,16339818,16368833,16391685,16455368,16460038,16490819,16502032,16534785,16547229,16569148,16579235,16580549,16595420,16602622,16612039,16614612,16620234,16632779,16638866,16641337,16645302,16649263,16650164,16651945,16652568,16652763,16652992,16653050,16653101,16679325,16723696,16785224,16786771,16850454,16885905,16911558,16929871,16942315,16964234,16990506,16997708,17015320,17027865,17033952,17036423,17040388,17044349,17045250,17047031,17047654,17047849,17048078,17048136,17048187,17105345,17128268,17219473,17261467,17299751,17321302,17338670,17364098,17374047,17438760,17546206,17558504,17609889,17645340,17686667,17689306,17701750,17723669,17749941,17757143,17774755,17787300,17793387,17795858,17799172,17799823,17803784,17804685,17806466,17807089,17807284,17807513,17807571,17807622,17845087,17858475,18052881,18094411,18103840]
private def highSums2 : List ℕ := [6603297,8361131,10000066,10243480,10899589,11882415,12538524,12956918,13640249,14296358,14404835,14595853,15152370,16043770,16178707,16353687,16791305,17801604,18236036,18549139,18892145,19134882,19683953,20340062,20431488,20773817,21087597,22397391,22531651,23144926]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowComplete2 :
    scan (fun n => !(lowSums2.contains n)) downCost 2 18221049 0 = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def highComplete2 :
    scan (fun n => !(highSums2.contains n)) upCost 2 24363538 0 = false := by decide +kernel

private def good2 (h : ℕ) : Bool :=
    queries.all (fun q => decide (q<140121294+h) || !(lowSums2.contains (q-140121294-h)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At0 : good2 6603297 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At1 : good2 8361131 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At2 : good2 10000066 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At3 : good2 10243480 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At4 : good2 10899589 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At5 : good2 11882415 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At6 : good2 12538524 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At7 : good2 12956918 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At8 : good2 13640249 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At9 : good2 14296358 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At10 : good2 14404835 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At11 : good2 14595853 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At12 : good2 15152370 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At13 : good2 16043770 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At14 : good2 16178707 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At15 : good2 16353687 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At16 : good2 16791305 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At17 : good2 17801604 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At18 : good2 18236036 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At19 : good2 18549139 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At20 : good2 18892145 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At21 : good2 19134882 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At22 : good2 19683953 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At23 : good2 20340062 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At24 : good2 20431488 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At25 : good2 20773817 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At26 : good2 21087597 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At27 : good2 22397391 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At28 : good2 22531651 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good2At29 : good2 23144926 = true := by decide +kernel

private theorem good2All (h : ℕ) (mem : h∈highSums2) : good2 h = true := by
  have alternatives : h=6603297 ∨ h=8361131 ∨ h=10000066 ∨ h=10243480 ∨ h=10899589 ∨ h=11882415 ∨ h=12538524 ∨ h=12956918 ∨ h=13640249 ∨ h=14296358 ∨ h=14404835 ∨ h=14595853 ∨ h=15152370 ∨ h=16043770 ∨ h=16178707 ∨ h=16353687 ∨ h=16791305 ∨ h=17801604 ∨ h=18236036 ∨ h=18549139 ∨ h=18892145 ∨ h=19134882 ∨ h=19683953 ∨ h=20340062 ∨ h=20431488 ∨ h=20773817 ∨ h=21087597 ∨ h=22397391 ∨ h=22531651 ∨ h=23144926 := by
    simpa only [highSums2, List.mem_cons,List.not_mem_nil,or_false] using mem
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good2At0
  · exact good2At1
  · exact good2At2
  · exact good2At3
  · exact good2At4
  · exact good2At5
  · exact good2At6
  · exact good2At7
  · exact good2At8
  · exact good2At9
  · exact good2At10
  · exact good2At11
  · exact good2At12
  · exact good2At13
  · exact good2At14
  · exact good2At15
  · exact good2At16
  · exact good2At17
  · exact good2At18
  · exact good2At19
  · exact good2At20
  · exact good2At21
  · exact good2At22
  · exact good2At23
  · exact good2At24
  · exact good2At25
  · exact good2At26
  · exact good2At27
  · exact good2At28
  · exact good2At29
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludesSmall 140121294 24824346 2 460808 6603297 downCost upCost queries lowSums2 highSums2 downOrder upOrder qBound
  · exact floor ([0,460808] : List ℕ).toFinset downCost.toFinset 2 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116] : List ℕ).toFinset upCost.toFinset 2 4121116 6603297
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact lowComplete2
  · exact highComplete2
  · intro h hm q qm inside hit
    have allGood := good2All h hm
    unfold good2 at allGood
    have good := List.all_eq_true.mp allGood q qm
    have ge : ¬q<140121294+h := by omega
    have flag := List.contains_iff_mem.mpr hit
    have impossible : false = true := by
      simpa only [decide_eq_false ge, flag, Bool.not_true, Bool.false_or] using good
    cases impossible
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq


private def lowSums3 : List ℕ := [2236254,3058075,3453161,4212596,4372713,4767799,4833521,5228607,5527234,5589620,5988042,6050428,6257821,6349055,6744141,6809863,7204949,7365066,7572459,7982322,8033267,8124501,8241075,8394280,8519587,8735452,8789366,8855088,8971388,9250174,9296960,9341408,9548801,9555713,9757768,10009609,10016521,10044639,10050090,10118781,10169726,10239045,10286026,10377534,10510898,10513867,10564812,10579589,10746834,10772620,10784381,10838342,10871911,10974675,11107847,11233428,11266997,11273302,11275834,11324247,11332719,11359277,11386633,11502933,11532055,11553683,11568655,11575353,11727805,11734110,11820085,11894227,11963741,11985097,11992863,12014491,12026432,12099019,12146068,12152980,12181098,12262368,12289313]
private def highSums3 : List ℕ := [12482247,14364596,15020705,16122430,16778539,17078034,17761365,18417474,18525951,18660888,18835868,19273486,20283785,20299823,20474803,20718217,21031320,21374326,21922720,22057657,22166134,22357152]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowComplete3 :
    scan (fun n => !(lowSums3.contains n)) downCost 3 12342099 0 = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def highComplete3 :
    scan (fun n => !(highSums3.contains n)) upCost 3 22588092 0 = false := by decide +kernel

private def good3 (h : ℕ) : Bool :=
    queries.all (fun q => decide (q<140121294+h) || !(lowSums3.contains (q-140121294-h)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At0 : good3 12482247 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At1 : good3 14364596 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At2 : good3 15020705 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At3 : good3 16122430 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At4 : good3 16778539 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At5 : good3 17078034 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At6 : good3 17761365 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At7 : good3 18417474 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At8 : good3 18525951 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At9 : good3 18660888 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At10 : good3 18835868 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At11 : good3 19273486 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At12 : good3 20283785 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At13 : good3 20299823 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At14 : good3 20474803 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At15 : good3 20718217 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At16 : good3 21031320 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At17 : good3 21374326 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At18 : good3 21922720 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At19 : good3 22057657 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At20 : good3 22166134 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def good3At21 : good3 22357152 = true := by decide +kernel

private theorem good3All (h : ℕ) (mem : h∈highSums3) : good3 h = true := by
  have alternatives : h=12482247 ∨ h=14364596 ∨ h=15020705 ∨ h=16122430 ∨ h=16778539 ∨ h=17078034 ∨ h=17761365 ∨ h=18417474 ∨ h=18525951 ∨ h=18660888 ∨ h=18835868 ∨ h=19273486 ∨ h=20283785 ∨ h=20299823 ∨ h=20474803 ∨ h=20718217 ∨ h=21031320 ∨ h=21374326 ∨ h=21922720 ∨ h=22057657 ∨ h=22166134 ∨ h=22357152 := by
    simpa only [highSums3, List.mem_cons,List.not_mem_nil,or_false] using mem
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good3At0
  · exact good3At1
  · exact good3At2
  · exact good3At3
  · exact good3At4
  · exact good3At5
  · exact good3At6
  · exact good3At7
  · exact good3At8
  · exact good3At9
  · exact good3At10
  · exact good3At11
  · exact good3At12
  · exact good3At13
  · exact good3At14
  · exact good3At15
  · exact good3At16
  · exact good3At17
  · exact good3At18
  · exact good3At19
  · exact good3At20
  · exact good3At21
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludesSmall 140121294 24824346 3 2236254 12482247 downCost upCost queries lowSums3 highSums3 downOrder upOrder qBound
  · exact floor ([0,460808,1775446] : List ℕ).toFinset downCost.toFinset 3 1775446 2236254
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact lowComplete3
  · exact highComplete3
  · intro h hm q qm inside hit
    have allGood := good3All h hm
    unfold good3 at allGood
    have good := List.all_eq_true.mp allGood q qm
    have ge : ¬q<140121294+h := by omega
    have flag := List.contains_iff_mem.mpr hit
    have impossible : false = true := by
      simpa only [decide_eq_false ge, flag, Bool.not_true, Bool.false_or] using good
    cases impossible
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem notReach (q : ℕ) (hq : q∈queries) : ¬ FourthRep.Reach 50 q := by
  intro yes
  have qo := qBound q hq
  have large := qAbove q hq
  have check : Limits.checkBounds 50 3 (140121294+24824346)=true := by decide +kernel
  have yes' := (ThinIndex.iff_index 50 q).mp yes
  obtain ⟨a,ha,b,hb,size,lim,eq⟩ := (Limits.bounded 50 3 _ q check qo).mp yes'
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
  have cases : b.card=0 ∨ b.card=1 ∨ b.card=2 ∨ b.card=3 := by omega
  rcases cases with z | c1 | c2 | c3
  · have xz := Finset.card_eq_zero.mp (xc.trans z)
    have yz := Finset.card_eq_zero.mp (yc.trans z)
    simp [xz,yz] at total
    omega
  · exact row1 x y xs ys (xc.trans c1) (yc.trans c1) hq total
  · exact row2 x y xs ys (xc.trans c2) (yc.trans c2) hq total
  · exact row3 x y xs ys (xc.trans c3) (yc.trans c3) hq total


open FourthRep

private theorem lower_weight {k q t : ℕ} (rep : Reach k q)
    (small_card : (primes t).card ≤ k) :
    (∑ p ∈ primes t, FourthRep.weight p) ≤ q := by
  obtain ⟨s,hs,card,sum⟩ := rep
  have left : ∀ p ∈ primes t, FourthRep.weight p≤FourthRep.weight t := by
    intro p hp
    have range := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 4)
  have right : ∀ p ∈ s \ primes t, FourthRep.weight t≤FourthRep.weight p := by
    intro p hp
    have present := Finset.mem_sdiff.mp hp
    have good := (Finset.mem_filter.mp (hs present.1)).2
    have ge : t≤p := by
      by_contra! h
      exact present.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,good⟩)
    exact Nat.div_le_div_right (Nat.pow_le_pow_left ge 4)
  have compared := FourthRep.minimum_sum (primes t) s FourthRep.weight (FourthRep.weight t) left right (by simpa only [card] using small_card)
  simpa only [sum] using compared

set_option maxRecDepth 10000 in
private theorem first62 : (primes 317).card=62 ∧
    (∑ p ∈ primes 317, FourthRep.weight p)=462987420 := by decide +kernel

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




theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro q qx positive
  have inside : q<236760139 := by
    have bound := qBound q qx
    omega
  exact notReach q qx ((class66 q inside).mp positive)

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := SparseExchangePoints.answer
