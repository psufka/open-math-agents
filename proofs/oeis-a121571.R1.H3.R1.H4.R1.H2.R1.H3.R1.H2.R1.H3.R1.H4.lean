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

private def queries : List ℕ := [216570283,220883324]
private def permitted : List ℕ := [215165465,215676824,216005867,216355345,216862956,217453784,218080533,218113179,218201319,218753247,218896778,219346564,219346615,219346673,219346902,219347097,219347720,219349501,219350402,219354363,219358328,219360735,219360799,219366886,219367818,219379431,219397043,219404245,219430517,219452436,219453280,219464880,219508846,219544297,219607980,219715426,219780139,219815516,219892719,219934713,219995528,220025918,220098043,220430490,220550147,220573637,220651637,220720238,220814368,220901975,221400239,221512744,221732626,221878109,222055218,222183831,222287853,222288142,222587372,222708966,223078825,223087006,223624161,223816435,223818567,223832126,223965402,224156883,224332896,224433451,224891818,224904418,225127754,225171139,225200208,225622131,225880884,226301740,227120851,227167199,227605385,228179587,228487261,228886930,229650610,229683261,229749527,229755379,230263396,230343796,230410045,230454252,230805131,231160197,231466640,231626952,231756325,231926092,232436927,232941590,233402398,233436718,233550449,234043194,234371406,234371457,234371515,234371744,234371939,234372562,234374343,234375244,234379205,234383170,234385641,234391728,234395706,234404273,234421885,234429087,234455359,234477278,234489722,234533688,234569139,234632822,234740268,234804981,234840358,234917561,234959555,235050760,235190360,235409429,235455332,235482596,235598479,235839210,235884579,235926817,236061655,236124118,236160945,236425081,236537586]

set_option maxRecDepth 30000 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+80762030 := by decide +kernel
set_option maxRecDepth 30000 in
private theorem qAbove : ∀ q ∈ queries, 140121294<q := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table1 : Array (List ℕ) := eval% suggest queries [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084] 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp1 : scan (rejectedDemand queries 140121294 0 table1) upCost 1 80762030 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown1 : scan (bucketHit table1) downCost 1 78279849 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 80762030 1 0 2482181 downCost upCost queries table1 downOrder upOrder qBound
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
private def table2 : Array (List ℕ) := eval% suggest queries [6603297,8361131,10000066,10243480,10899589,11882415,12538524,12956918,13640249,14296358,14404835,14595853,15152370,16043770,16178707,16353687,16791305,17801604,18236036,18549139,18892145,19134882,19683953,20340062,20431488,20773817,21087597,22397391,22531651,23144926,24414000,24592843,25070109,25438312,27077247,27127438,27405303,28417691,28575355,28835081,29044238,29322890,30056626,30501500,30717430,30802072,31373539,31814460,32140435,32684421,33340530,33430868,33696809,33898269,34352918,34878785,35397859,35626320,35780618,36410247,36436727,36845776,37593311,37858164,38441390,38494056,38605699,39608832,39941973,40080325,40689508,41575823,41838159,42167661,42588211,43720508,43806596,44376617,44672020,45564430,46433946,47446779,47879253,47881863,48102888,48629398,48836034,48891641,50160217,50240852,50474969,50858632,50975450,51608134,51879787,52232803,52355669,52611910,52942441,53123849,53637621,53954829,54115152,54762784,54771261,55519970,56176079,56338181,56520618,56828590,57635971,58233408,58276507,58402967,58915340,59024042,59059076,59274906,59681325,60428860,60882331,61032740,61116405,61894719,62564322,62641611,62915089,63006554,63311857,63571198,63978528,64014365,64411372,64608602,65620990,65628527,65653300,67076444,67294369,67411134,67704799,67823979,69079998,69293483,69309984,69949592,70714802,70718933,71276975,71806491,72006921,72289363,72476767,72681793,73454838,73597799,73694181,74202373,74359116,74373172,74396074,75015225,75564790,75644689,75777990,76035009,76577178,77072554,77792843,78083265,78109921,78184885,78520471,78660987,79268006,79675192,79722200,80076912] 460808

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp2 : scan (rejectedDemand queries 140121294 460808 table2) upCost 2 80301222 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown2 : scan (bucketHit table2) downCost 2 74158733 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 80762030 2 460808 6603297 downCost upCost queries table2 downOrder upOrder qBound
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
private def table3 : Array (List ℕ) := eval% suggest queries [12482247,14364596,15020705,16122430,16778539,17078034,17761365,18417474,18525951,18660888,18835868,19273486,20283785,20299823,20474803,20718217,21031320,21374326,21922720,22057657,22166134,22357152,22670255,22822243,22913669,23013261,23255998,23569778,23805069,24114986,24461178,24552604,24771095,24879572,25013832,25208713,25562903,25627107,26219012,26310438,26518507,26652767,26653444,26896181,26966547,27075024,27266042,27552290,28101361,28276341,28535116,28713959,28848896,29023876,29191225,29559428,29609619,30158690,30292950,30471793,30814799,30906225,30949059,31057536,31248554,31317262,31526419,31562334,31805071,32354142,32538807,32696471,32831408,32956197,33006388,33010251,33199611,33284253,33444006,33855720,34296641,34454305,34622616,34838546,34888737,34923188,35067580,35166602,35201840,35494655,35544846,35822711,35913049,35935576,36178990,36336654,36380450,36596380,36805537,36835099,36992763,37084189,37252489,37360966,37461646,37551984,37740298,37817925,37880040,38019385,38108501,38262799,38474034,38563371,38892428,38918908,38999901,39050092,39134838,39219480,39309818,39327957,39518975,39575759,39747436,39797627,39901734,40075492,40231868,40340345,40531363,40557843,40757735,40966892,40976237,41087880,41101829,41192167,41245544,41276809,41505270,41659568,41714427,41848276,41979280,42091013,42114217,42289197,42315677,42424154,42562506,42615172,42640084,42724726,42726815,43159158,43171689,43296193,43387619,43472261,43729948,43737114,43815267,44043728,44058004,44063089,44171546,44198026,44320340,44373006,44484649,44607075,44810624,44827655,45070392,45263184,45353522,45354610,45487782,45619463,45696939,45820923,45959275,46010719,46101057,46202689,46255355,46275572,46288777,46366998,46568458,46709327,46858798,46911464,47023107,47154201,47320513,47370131,47454773,47548974,47703272,47841624,48026240,48046611,48068048,48332901,48359381,48450807,48467161,48497733,48793136,48916127,49080436,49106916,49337122,49515965,49599458,49685546,49928960,49993231,50083569,50255567,50349510,50361434,50364044,50416710,50528353,50550970,50555062,50585069,51005619,51111579,51164245,51373822,51531486,51567895,52000369,52002979,52050560,52137916,52224004,52279021,52312896,52433319,52612162,52642398,52750514,52957150,53012757,53062948,53089428,53325729,53340813,53457631,53498477,53758203,53760813,53981838,54090315,54195245,54246012,54281333,54361968,54508348,54510865,54714984,54770591,54837850,54851354,54979748,55094091,55096566,55146757,55258400,55424622,55640552,55643162,55729250,55864187,56039167,56119802,56296661,56299271,56353919,56390697,56437010,56476785,56594674,56597333,56652940,56733026,56737582,56854400,57046806,57063557,57244965,57253442,57309049,57342209,57487084,57758737,57921516,58002151,58075945,58234619,58236268,58353990,58356600,58490860,58577625,58619931,58658260,58736749,58820362,58821391,58892377,59002799,59104135,59276040,59310771,59366378,59369433,59392858,59641086,59801907,59833779,59994102,60025542,60116968,60297195,60373209,60459297,60549442,60552052,60641734,60650211,60703740,60715589,60758688,60773077,60814295,60885148,60949706,61029318,61333369,61359849,61397521,61398920,61450187,61506223,61541257,61561830,61716128,61757087,62055029,62082871,62163506,62217131,62354524,62372237,62397623,62524083,62532560,62707540,62781286,62830406,62898104,62911041,63036456,63086647,63145158,63180192,63364512,63417178,63514921,63528821,63598586,63645639,63802441,63937378,64099480,64112358,64155457,64278323,64281917,64376900,64429566,64531954,64534564,64549976,64589889,64755589,64794290,64865095,64902992,64938026,65003447,65046503,65123792,65153856,65237521,65245998,65282099,65397270,65488735,65544342,65560275,65612630,65794038,65877483,65994707,66015835,66037806,66053379,66307810,66460709,66625018,66650816,66676639,66685438,66693915,66761281,66762727,66785341,66812918,66820375,66893553,66995355,67036205,67090783,67127670,67332748,67432973,67441450,67442624,67511333,67628151,67692314,67773669,68098733,68099644,68103171,68110708,68135481,68190159,68260835,68443272,68520561,68532488,68643630,68729718,68751244,68794039,68846268,68877704,68885504,69008370,69190807,69299739,69390077,69450148,69498779,69533813,69558625,69595142,69656018,69742106,69749643,69776550,69857478,69893315,70156062,70186980,70290322,70306160,70312127,70325621,70402910,70487552,70607530,70767853,70837994,70903597,70946696,70981730,71059019,71073156,71197560,71332497,71357068,71415485,71423962,71499940,71507477,71532250,71585529,71729265,71739827,71775664,71792165,71825915,71945095,72172671,72351514,72369456,72369901,72395936,72431773,72804985,72828780,72955394,73026010,73039059,73116348,73173319,73196983,73201114,73382289,73389826,73414599,73431100,73481291,73552520,73583749,73702929,73759156,73786594,73814763,73817373,74038398,74045935,74070708,74288672,74453265,74489102,74564265,74564908,74771544,74835918,74837743,74886109,74929208,74958948,75055668,75083339,75163974,75172433,75188934,75234511,75311800,75398091,75466098,75493852,75568041,75585278,75676743,75711777,75828542,75898572,75901182,75927607,75937019,76079980,76095727,76122207,76128037,76176362,76241387,76334026,76410479,76531256,76593752,76597883,76648717,76684554,76802909,76841297,76855353,76910960,77071283,77081561,77155925,77278791,77497406,77535032,77543644,77551181,77575954,77685441,77710891,77718915,77727392,77769106,77815297,77885871,78046971,78126870,78168313,78179536,78260171,78291179,78298716,78323489,78476101,78480232,78494288,78517190] 2236254

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp3 : scan (rejectedDemand queries 140121294 2236254 table3) upCost 3 78525776 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown3 : scan (bucketHit table3) downCost 3 68279783 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 80762030 3 2236254 12482247 downCost upCost queries table3 downOrder upOrder qBound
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
private def table4 : Array (List ℕ) := eval% suggest queries [20243546,20899655,22782004,22956984,24404901,24539838,24839333,25152436,25495442,26178773,26287250,26597167,26943359,27034785,27253276,27690894,28045084,28236102,28701193,28792619,28892211,29000688,29134948,29135625,29448728,29684019,29748223,30340128,30431554,30583542,30758522,30774560,31017297,31087663,31196140,31331077,31506057,31673406,32222477,32397457,32532394,32640871,32775131,32953974,32970012,33144992,33296980,33388406,33431240,33730735,33980311,34044515,34279806,34414066,34592909,34727846,34836323,34935915,35027341,35070175,35178652,35313589,35438378,35488569,35492432,35683450,35926187,36037640,36475258,36693749,36785175,36936486,36952524,37127504,37131367,37320727,37370918,37405369,37441284,37549761,37684021,37976836,38027027,38233092,38417757,38575421,38576098,38710358,38818835,38889201,39009853,39078561,39188696,39287718,39322956,39323633,39474944,39566370,39665962,39734670,39943827,40034165,40222479,40300106,40457770,40501566,40717496,40767687,40771550,40946530,40956215,41045552,41113879,41205305,41373605,41423796,41482082,41532273,41617019,41701661,41791999,41861414,42001156,42057940,42215604,42229617,42279808,42383915,42684487,42714049,42828879,42871713,42963139,43013544,43040024,43171208,43239916,43255954,43306145,43340596,43430934,43449073,43484988,43584010,43619248,43674348,43696875,43727725,43758990,43918743,43987451,44141749,44196608,44330457,44352984,44461461,44596398,44754062,44771378,44797858,44878851,44929042,45013788,45097353,45122265,45206907,45208996,45222945,45313283,45366660,45397925,45501597,45626386,45641339,45676577,45778374,45780684,45869800,45954442,45969392,46212129,46219295,46235333,46297448,46410313,46436793,46525909,46545270,46653727,46680207,46761200,46811391,46845842,46855187,46966830,46980779,47071117,47089256,47124494,47280274,47292805,47309836,47417309,47467500,47508735,47558926,47593377,47727226,47745365,47835703,47836791,47858230,47936383,47969963,47993167,48101644,48164844,48179120,48215035,48292662,48303104,48319142,48441456,48492900,48494122,48519034,48583238,48605765,48728191,48737536,48757753,48849179,48948771,49006843,49038108,49050639,49175143,49191508,49266569,49384300,49393645,49474638,49475726,49505288,49608898,49609575,49662952,49694217,49740579,49802694,49852312,49922678,49936954,49942039,50031155,50050496,50076976,50131835,50185453,50222173,50323805,50376471,50396688,50486025,50488114,50508421,50550229,50689574,50706605,50815082,50841562,50932988,50949342,50979914,51032580,51057492,51142134,51144223,51232472,51233560,51275317,51441629,51491247,51498413,51562617,51575889,51576566,51589097,51670090,51720281,51805027,51819303,51824388,51889669,51980007,51998146,52081639,52134305,52147356,52154522,52167727,52189164,52245948,52454017,52475412,52480497,52565750,52571923,52588277,52588954,52737748,52790414,52831691,52898891,52902057,53010534,53024483,53033151,53037243,53114821,53199463,53201552,53228032,53249081,53427924,53458238,53487800,53582222,53637081,53646426,53720574,53770930,53772018,53862356,53905190,53946998,54013667,54036871,54050076,54114347,54204685,54211851,54238331,54329757,54376683,54470626,54482550,54485160,54518465,54532741,54537826,54620097,54649469,54672086,54672763,54706185,54761202,54784406,54795077,54915500,54959386,54985866,55081812,55094343,55126735,55216072,55232695,55285361,55310273,55394915,55494938,55545129,55571609,55652602,55737921,55787539,55807910,55829347,55872181,55962519,55966382,55980658,56094200,56120680,56171676,56228460,56240384,56242994,56259032,56295660,56400137,56407303,56434012,56464019,56485456,56554435,56677426,56728193,56733278,56750309,56763514,56841735,56868215,56884569,56990529,56993046,57043195,57184064,57210544,57252772,57277264,57333535,57410436,57446845,57461929,57497844,57578747,57619593,57628938,57740581,57754530,57844868,57879319,57881929,57929510,57933373,58016866,58023711,58102954,58122733,58125343,58157971,58178009,58211431,58289652,58312269,58316361,58346368,58367128,58491112,58500977,58521348,58629464,58631981,58766918,58778842,58781452,58834118,58836100,58872878,58891707,58925544,58941898,58945761,58958966,58968378,58972470,59076855,59135121,59215207,59219763,59267873,59292785,59336581,59377427,59379516,59528987,59545738,59581653,59761668,59764278,59791230,59811859,59824390,59948894,59969265,59985303,59990702,60040320,60074195,60124962,60160283,60240918,60373461,60389815,60403697,60417777,60420387,60467968,60511813,60558126,60696429,60715790,60716800,60718449,60730304,60774056,60824247,60836171,60838781,60850727,60858698,60973041,60975516,61003090,61025707,61029570,61059806,61102112,61137350,61167922,61218930,61259776,61303572,61374558,61430165,61463325,61480356,61519502,61522112,61586316,61608200,61743137,61758221,61848559,61851614,61875039,61915885,62006223,62007311,62042632,62123267,62175611,62178221,62269647,62272164,62284088,62315960,62355735,62473624,62475106,62476283,62477716,62507723,62531890,62599149,62611976,62612653,62663420,62698741,62741047,62753758,62779376,62855390,62857865,62908056,62925756,62928273,62941478,62942507,63019699,63031623,63034233,63086899,63123915,63132392,63185921,63187999,63221159,63225251,63255258,63296476,63397156,63431887,63487494,63490549,63511499,63513974,63564165,63675808,63800466,63815550,63842030,63881101,63923023,63932368,63954895,63973214,64044011,64057960,64060570,64115218,64146658,64198309,64201675,64232940,64235550,64238084,64355973,64456575,64494325,64498881,64537210,64565052,64615699,64670558,64673168,64699312,64720749,64771327,64808105,64824856,64836705,64854418,64879804,64894193,64935411,64983085,64985602,65006264,65012082,65014741,65070348,65103508,65150434,65154990,65189721,65245328,65248383,65263467,65271808,65312587,65380285,65454485,65480965,65518637,65520036,65568828,65571303,65627339,65662373,65680857,65682946,65733137,65759617,65837244,65899359,65904492,65995918,66011002,66115289,66117899,66127820,66168666,66176145,66203987,66252159,66284622,66338247,66338924,66419559,66428392,66431002,66493353,66581661,66582690,66594539,66637638,66652027,66653676,66693245,66760504,66764098,66771398,66774008,66828656,66865434,66902402,66908268,66911747,66951522,67014135,67016745,67019220,67032157,67037339,67069411,67072070,67127677,67154157,67181054,67207763,67212319,67237770,67238799,67276471,67329137,67347276,67385173,67420207,67440780,67485628,67521543,67538294,67563206,67595078,67636037,67649937,67719702,67728179,67764280,67766755,67783786,67786841,67816946,67961821,68026523,68042456,68058494,68094811,68219315,68220596,68233474,68251187,68276573,68310741,68313351,68359664,68399439,68403033,68411510,68476888,68498016,68519987,68534376,68550682,68575594,68653070,68655680,68660236,68709356,68711005,68777054,68789991,68790617,68876705,68915406,68965597,68966850,68969460,68986211,69024108,69059142,69094668,69107199,69121148,69132997,69158820,69167619,69176096,69211486,69231703,69243462,69244908,69264863,69267522,69295099,69296128,69302556,69323129,69367114,69403215,69407771,69477536,69518386,69524589,69609851,69665458,69681391,69733746,69750777,69814929,69816328,69844170,69867595,69915154,69923631,69924805,69978430,69979238,69993514,69998599,70110332,70115823,70133536,70157273,70158922,70174495,70255850,70276644,70308516,70410904,70413514,70428926,70468839,70500279,70542585,70580914,70581825,70591705,70634539,70659403,70672340,70743016,70744045,70746134,70771932,70797755,70815031,70847946,70882397,70906457,70925453,70934034,70941491,71002742,71014669,71024179,71026789,71116471,71124948,71125811,71161049,71178477,71198694,71211899,71233425,71247814,71276220,71289032,71290120,71315512,71328449,71359885,71367685,71406938,71423292,71453864,71490551,71491580,71504055,71562566,71563740,71632449,71672988,71749267,71756433,71781920,71834586,71872258,71873657,71894785,71916756,71932329,71946229,71980960,72015994,72036567,72039622,72063047,72077323,72138199,72190865,72219849,72224287,72231824,72293253,72295863,72311275,72339659,72381951,72472096,72503968,72516888,72529766,72555589,72564388,72572865,72626394,72638243,72641677,72664291,72691868,72695731,72699325,72764746,72772503,72794308,72807802,72846974,72872360,72885091,72915155,72949362,72951972,72967384,72969733,72998820,73006620,73007297,73043398,73089711,73129486,73211698,73250034,73256023,73282503,73305641,73311923,73320175,73320400,73321574,73372841,73373929,73385778,73390283,73420855,73428877,73463911,73484484,73507101,73511193,73541200,73555337,73571264,73619895,73638782,73654929,73679741,73699507,73716258,73777134,73814678,73839249,73897666,73906143,73961750,73977683,73978594,73982121,73989658,74003558,74014431,74030038,74067710,74069109,74120376,74139785,74211446,74222008,74277178,74294891,74308096,74386317,74411438,74412115,74427276,74433243,74446737,74455214,74522580,74524026,74574217,74608668,74630194,74654852,74725218,74728646,74753060,74756654,74833695,74851637,74852082,74878117,74887320,74888969,74959110,75006691,75009301,75024713,75042426,75067812,75094047,75102846,75178689,75180135,75194272,75202749,75230326,75269027,75272632,75287166,75310961,75339832,75377729,75389450,75412763,75437575,75451475,75453613,75474092,75478184,75508191,75521240,75534968,75545078,75568293,75598529,75621056,75628593,75655500,75706645,75756836,75850381,75860032,75860943,75864470,75872007,75896780,75913281] 4833521

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp4 : scan (rejectedDemand queries 140121294 4833521 table4) upCost 4 75928509 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown4 : scan (bucketHit table4) downCost 4 60518484 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 80762030 4 4833521 20243546 downCost upCost queries table4 downOrder upOrder qBound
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
private def table5 : Array (List ℕ) := eval% suggest queries [28660954,30718283,31374392,32166200,32822309,32913735,33256741,33569844,34704658,34879638,35014575,35452193,35627173,36462492,36653510,36761987,36896247,37075090,37210027,37418096,37509522,37552356,38101427,38165631,38519821,38848962,38957439,39175930,39267356,39434705,39609685,39613548,39923465,40158756,40715273,40814865,40906291,41057602,41058279,41192539,41371382,41492034,41562400,41670877,41805137,41805814,42148143,42354208,42697214,42831474,42939951,43010317,43199677,43249868,43253731,43428711,43444749,43596060,43687486,43855786,43905977,44343595,44455048,44697785,44888803,44892666,45067646,45166668,45202583,45311060,45353894,45445320,45544912,45653389,45738135,45788326,45822777,45913115,45967169,46101429,46179056,46336720,46400924,46650500,46835165,46949995,46992829,47084255,47236243,47361032,47411223,47427261,47495969,47606104,47705126,47740364,47795464,47848841,47880106,47983778,48108567,48158758,48262865,48451573,48707829,48717514,48875178,48892494,48918974,49050158,49134904,49185095,49243381,49293572,49328023,49363938,49462960,49553298,49606675,49622713,49762455,49797693,49899490,49949681,49990916,50041107,50075558,50209407,50340411,50418564,50475348,50633012,50647025,50697216,50774843,50801323,50932507,50976303,51001215,51087946,51101895,51192233,51210372,51245610,51246287,51380547,51430952,51489024,51520289,51588616,51657324,51680042,51748750,51848342,51866481,51956819,51957907,52091079,52091756,52114283,52145133,52176398,52222760,52336151,52404859,52424220,52532677,52559157,52614016,52640150,52690341,52704354,52858652,52878869,52968206,52970295,53127959,53159224,53171755,53188786,53296259,53346450,53387685,53437876,53514761,53539673,53624315,53626404,53714653,53715741,53730691,53784068,53815333,53923810,53973428,53980594,54043794,54058070,54058747,54093985,54152271,54171612,54198092,54202462,54287208,54306569,54371850,54462188,54607141,54616486,54629537,54636703,54671345,54728129,54827721,54885793,54936198,54962678,55054104,55070458,55071135,55178608,55228799,55263250,55272595,55353588,55354676,55384238,55488525,55506664,55541902,55597002,55619529,55681644,55683733,55697682,55710213,55731262,55841397,55910105,55926143,55940419,55976334,56010785,56064403,56101123,56119262,56202755,56253111,56254199,56255421,56275638,56344537,56367064,56387371,56429179,56519052,56596528,56686866,56694032,56710070,56720512,56811938,56858864,56911530,56936442,56952807,57000646,57020007,57023173,57131650,57145599,57154267,57154944,57235937,57266587,57320579,57370197,57424251,57441567,57455516,57468047,57549040,57563993,57599231,57608916,57683977,57698253,57703338,57767542,57792454,57877096,57892046,57893134,57983472,58026306,58068114,58134783,58157987,58220102,58269720,58311528,58332967,58354362,58359447,58444700,58448563,58450873,58467904,58576381,58602861,58639581,58653857,58710641,58741213,58777841,58793879,58882318,58889484,58903433,58905522,58916193,58967637,58993771,59036616,59080502,59106982,59202928,59215459,59232490,59323916,59337188,59350396,59366750,59431389,59481580,59516031,59525376,59649880,59650968,59666245,59692725,59741306,59759445,59859037,59892617,59908655,59915821,59929026,59950463,59980025,59993297,60083635,60087498,60101774,60137689,60215316,60236711,60241796,60327049,60349576,60361500,60364110,60397415,60411691,60415554,60416776,60499047,60505892,60528419,60551713,60585135,60606572,60640152,60660190,60663356,60771833,60794450,60798542,60849309,60871425,60960762,60962851,60973293,60983158,60989331,61005685,61111645,61114162,61164311,61189223,61249099,61316299,61373888,61398380,61407725,61424079,61427942,61450559,61454651,61531552,61532229,61616871,61618960,61666489,61708297,61750054,61774966,61845332,61859608,61861697,61875646,61965984,61973150,61999630,62050626,62054489,62063834,62137982,62144827,62243849,62246459,62279087,62279764,62294040,62299125,62364406,62410768,62431075,62433385,62467484,62472883,62522501,62556376,62607143,62612228,62622093,62629259,62642464,62720685,62747165,62855642,62871996,62888034,62899958,62902568,62950149,62955234,62993994,63046660,63063014,63066877,63089494,63156214,63178610,63197971,63212485,63256237,63306428,63332908,63340879,63376794,63413901,63457697,63485271,63498543,63499220,63507888,63511751,63619531,63633480,63650103,63702769,63723818,63727681,63741957,63812323,63902661,63912346,63932975,63945506,63962537,64001683,64004293,64056959,64070010,64090381,64111818,64161436,64168602,64195311,64225318,64246078,64246755,64379927,64398066,64488404,64489492,64494577,64510931,64511608,64524813,64589084,64645868,64657792,64660402,64713068,64751828,64754345,64804494,64817545,64824711,64837916,64851420,64945363,64955805,64957287,64959897,64971843,65014071,65094157,65094834,65124206,65145601,65146823,65150686,65171735,65180922,65223228,65235939,65258466,65259143,65340046,65380892,65390237,65407937,65410454,65424688,65460603,65501880,65569080,65601472,65640618,65643228,65670180,65690809,65694672,65703340,65707432,65785010,65827844,65864253,65869652,65879337,65919270,65969675,65972730,65996155,66037001,66046346,66127339,66128427,66157989,66252411,66262276,66282647,66296727,66299337,66346918,66390763,66393280,66405204,66437076,66441119,66455395,66540141,66542751,66575379,66594740,66595417,66597399,66628839,66653006,66683856,66703197,66707060,66715121,66717731,66720265,66729677,66733769,66784536,66838154,66874874,66882040,66908520,66938756,66976506,66981062,67029172,67046872,67049389,67097880,67138726,67140815,67152739,67155349,67202930,67208015,67253508,67290286,67307037,67309115,67342275,67342952,67359306,67376374,67417592,67465266,67467783,67494263,67552529,67585689,67632615,67637171,67685281,67710193,67727509,67730564,67752001,67753989,67794835,67796924,67885173,67886261,67921582,67936666,67963146,68002217,68053484,68094330,68151114,68163038,68165127,68179076,68181686,68215318,68229267,68241798,68319425,68322791,68354056,68356666,68386673,68408110,68457728,68477089,68478099,68491603,68542370,68577691,68597470,68600080,68619997,68632708,68650847,68658326,68686168,68734340,68736815,68764389,68787006,68790869,68807223,68820428,68821105,68841865,68898649,68910573,68913183,68929221,68965849,68975534,69064871,69104201,69106718,69133198,69134208,69135857,69175426,69191464,69224624,69241655,69253579,69256189,69276106,69310837,69347615,69366444,69369499,69384583,69390449,69392924,69420498,69433703,69443115,69501401,69519520,69551592,69554758,69609858,69636338,69663235,69677184,69689944,69694500,69720980,69767522,69801973,69811318,69852164,69854253,69880733,69922961,69936910,69939520,70003724,70020475,70025608,70045387,70077259,70080625,70117034,70132118,70234923,70236405,70239015,70248936,70265967,70269022,70289782,70299127,70373275,70423631,70424719,70444002,70460040,70515057,70540675,70549508,70552118,70599699,70687055,70689572,70701496,70702777,70703806,70715655,70733368,70758754,70773143,70792922,70795532,70814361,70848198,70864552,70881620,70885214,70891032,70892514,70893691,70895124,70949298,70982458,70986550,71016557,71029384,71032863,71057775,71135251,71137861,71142417,71158455,71171166,71190527,71191537,71193186,71248793,71259235,71272798,71275273,71302170,71325464,71333435,71358886,71359915,71397587,71437107,71447778,71449031,71450253,71451641,71468392,71504307,71506289,71541323,71561896,71576849,71603329,71612087,71638567,71642659,71684322,71693667,71713884,71716194,71734513,71747044,71778309,71805310,71849295,71885396,71889952,71904902,71907957,71938062,71962974,71994239,71996849,72006770,72047616,72082937,72147639,72163572,72215927,72217874,72232958,72298509,72326351,72340431,72349776,72372303,72390622,72431857,72434467,72460611,72461419,72480780,72482048,72532626,72598004,72615717,72619083,72639454,72641103,72650348,72652958,72655492,72696710,72744384,72746901,72758825,72773381,72781352,72790697,72830472,72893085,72895695,72898170,72911107,72911733,72916289] 7825874

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 140121294 7825874 table5) upCost 5 72936156 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown5 : scan (bucketHit table5) downCost 5 52101076 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 80762030 5 7825874 28660954 downCost upCost queries table5 downOrder upOrder qBound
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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table6 : Array (List ℕ) := eval% suggest queries [39135691,40583608,41331143,42640937,43297046,43388472,44044581,44836389,45179395,45313655,45492498,45926930,46937229,47370984,47374847,47549827,47684764,48027093,48576164,48818901,49132681,49323699,49432176,49475010,49566436,49909442,50088285,50222545,50771616,51190010,51357359,51532339,51617085,51667276,51846119,52104894,52279874,52828945,53115193,53306211,53414688,53485054,53584076,53674414,53727791,53728468,53862728,54070797,54162223,54330523,54596464,54754128,54818332,55122331,55172522,55367403,55501663,55610140,55641405,55778440,55828631,55869866,55920057,56212872,56266249,56297514,56525975,56576166,56653793,56680273,56811457,57089322,57125237,57309902,57367974,57467566,57558992,57660789,57710980,57745431,57835769,57836857,57970706,58024083,58101710,58179863,58215101,58323578,58408324,58458515,58492966,58583304,58737602,58757819,58849245,59006909,59192251,59349915,59393711,59418623,59505354,59609641,59627780,59663018,59718118,59802760,59852378,59906432,59937697,60031221,60081412,60097450,60166158,60185519,60374227,60375315,60465653,60508487,60550295,60640168,60815148,60841628,60933054,60950085,61057558,61107749,61121762,61276060,61385614,61387703,61475952,61545367,61562683,61576632,61589163,61685109,61720347,61805093,61819369,61855284,61913570,61963761,61998212,62132061,62133149,62223487,62341218,62390836,62398002,62432644,62475478,62565816,62569679,62589020,62619870,62697497,62723977,62831757,62879596,62898957,63010600,63024549,63033894,63088753,63114887,63145537,63303201,63353606,63442943,63445032,63471512,63487866,63602696,63646492,63671404,63770996,63772084,63862422,63880561,64013733,64014410,64036937,64099052,64101141,64148670,64190478,64258805,64327513,64357827,64448165,64455331,64481811,64518531,64532807,64536670,64620163,64627008,64672829,64761268,64761945,64781306,64784472,64846587,64892949,64915566,65081878,65094409,65104274,65111440,65202866,65229346,65310339,65360530,65370215,65437415,65528841,65545195,65549058,65571675,65638395,65653345,65737987,65787605,65829413,65858975,65896082,65966448,65980724,65981401,66016639,66094266,66115661,66120746,66184950,66205999,66209862,66294504,66384842,66400880,66415156,66485522,66539140,66552191,66593999,66643617,66650783,66677492,66728259,66728936,66750375,66841801,66862108,66868281,66976758,66993112,66993789,67071265,67128049,67195249,67277330,67286675,67299726,67306892,67333601,67411179,67427544,67454024,67497910,67606387,67620336,67629004,67632867,67653916,67740647,67741324,67754596,67844934,67848797,67863073,67898988,67933439,67942784,68023777,68083653,68122799,68125409,68158714,68172990,68176853,68178075,68267191,68289718,68310025,68346434,68351833,68367871,68401451,68501043,68519182,68609520,68610608,68632724,68734592,68744457,68766984,68778908,68781518,68829099,68834184,68872944,68875461,68923300,68925610,68945827,69057560,69076921,69077598,69135187] 11577662

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp6 : scan (rejectedDemand queries 140121294 11577662 table6) upCost 6 69184368 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown6 : scan (bucketHit table6) downCost 6 41626339 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=6) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 80762030 6 11577662 39135691 downCost upCost queries table6 downOrder upOrder qBound
  · exact floor ([0,460808,1775446,2597267,2992353,3751788] : List ℕ).toFinset downCost.toFinset 6 3751788 11577662
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp6
  · exact checkDown6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table7 : Array (List ℕ) := eval% suggest queries [51058345,51805880,53253797,55311126,55788392,55967235,57236309,57849584,57983844,59293638,59607418,59949747,60041173,60697282,61246353,61489090,61832096,62091822,62145199,62579631] 17374675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp7 : scan (rejectedDemand queries 140121294 17374675 table7) upCost 7 63387355 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown7 : scan (bucketHit table7) downCost 7 29703685 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row7 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=7) (cy : y.card=7) {q : ℕ} (hq : q∈queries) :
    q ≠ 140121294 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 140121294 80762030 7 17374675 51058345 downCost upCost queries table7 downOrder upOrder qBound
  · exact floor ([0,460808,1775446,2597267,2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 7 5797013 17374675
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737,11922654] : List ℕ).toFinset upCost.toFinset 7 11922654 51058345
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp7
  · exact checkDown7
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
  have check : Limits.checkBounds 50 7 (140121294+80762030)=true := by decide +kernel
  have yes' := (ThinIndex.iff_index 50 q).mp yes
  obtain ⟨a,ha,b,hb,size,lim,eq⟩ := (Limits.bounded 50 7 _ q check qo).mp yes'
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
  have cases : b.card=0 ∨ b.card=1 ∨ b.card=2 ∨ b.card=3 ∨ b.card=4 ∨ b.card=5 ∨ b.card=6 ∨ b.card=7 := by omega
  rcases cases with z | c1 | c2 | c3 | c4 | c5 | c6 | c7
  · have xz := Finset.card_eq_zero.mp (xc.trans z)
    have yz := Finset.card_eq_zero.mp (yc.trans z)
    simp [xz,yz] at total
    omega
  · exact row1 x y xs ys (xc.trans c1) (yc.trans c1) hq total
  · exact row2 x y xs ys (xc.trans c2) (yc.trans c2) hq total
  · exact row3 x y xs ys (xc.trans c3) (yc.trans c3) hq total
  · exact row4 x y xs ys (xc.trans c4) (yc.trans c4) hq total
  · exact row5 x y xs ys (xc.trans c5) (yc.trans c5) hq total
  · exact row6 x y xs ys (xc.trans c6) (yc.trans c6) hq total
  · exact row7 x y xs ys (xc.trans c7) (yc.trans c7) hq total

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



private def relevant : Finset ℕ := (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)).filter (fun q => 215000000≤q ∧ q<236760139)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def covers : (relevant.toList.all (fun q => permitted.contains q || queries.contains q)) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private theorem permittedCount : permitted.toFinset.card = 145 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := SparseExchangePoints.answer
