import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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

open Finset FourthRep
open scoped Classical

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

private theorem no_large {k q : ℕ} (size : 62≤k) (below : q<212128782) : ¬ Reach k q := by
  intro yes
  have need := lower_weight (t:=317) yes (by rw [first62.1]; exact size)
  rw [first62.2] at need
  omega

private theorem class65 (q : ℕ) (inside : q<212128782) :
    BRep (240*q+65) ↔ Reach 49 q := by
  have bound : 240*q+65≤B := by change 240*q+65≤340250525752; omega
  rw [rep_iff bound]
  constructor
  · rintro ⟨e,he,k,hk,t,ht,eq,hit⟩
    simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at he
    have shape : (k=49 ∧ t=q) ∨ (62≤k ∧ t≤q) := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rcases shape with ⟨rfl,rfl⟩ | ⟨size,below⟩
    · exact hit
    · exact (no_large size (by omega) hit).elim
  · intro hit
    exact ⟨16,by decide,49,by decide,q,(by change q≤1417710523; omega),by omega,hit⟩



private def singletonPositions : Finset ℕ :=
  ((primes 764).image (fun p => weight p+2)).filter (·<212128782)

private def singletonBlock (i : ℕ) : List ℕ :=
  (((List.range 32).map (fun j => 32*i+j)).filter
    (fun p => decide (p<764 ∧ 7≤p ∧ weight p+2<212128782 ∧ p.Prime))).map
      (fun p => weight p+2)

private def singletonBlockData : List (List ℕ) := [
  [12,63,121,350,545,1168,2949,3850],
  [7811,11776,14247,20334,32879,50491,57693],
  [83965,105884,118328,162294,197745,261428],
  [368874,433587,468964,546167,588161,679366,1083938],
  [1227085,1467816,1555423,2053687,2166192,2531557],
  [2941301,3240820,3732273,4277609,4472015,5545266],
  [5781202,6275579,6534332,8258833,10304058],
  [11063493,11458579,12280400,13595038,14055846,16538027],
  [18176962,19934796,21817145,22473254,24530583,25978500,26726035],
  [30708547,37011977,38978968,39991356,42075165],
  [50015055,53741326,60409699,61814517],
  [64697514,69209636,75588030,80653663,85969739,89656930],
  [95408523,103502489,107737342,116595556],
  [128423605,130893219,143779790,146467190,154755768,160473627],
  [169345682,181741272,188188233,191475286,198178385],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

set_option maxRecDepth 10000 in
private theorem singletonBlock0 : singletonBlock 0 = [12,63,121,350,545,1168,2949,3850] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock1 : singletonBlock 1 = [7811,11776,14247,20334,32879,50491,57693] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock2 : singletonBlock 2 = [83965,105884,118328,162294,197745,261428] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock3 : singletonBlock 3 = [368874,433587,468964,546167,588161,679366,1083938] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock4 : singletonBlock 4 = [1227085,1467816,1555423,2053687,2166192,2531557] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock5 : singletonBlock 5 = [2941301,3240820,3732273,4277609,4472015,5545266] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock6 : singletonBlock 6 = [5781202,6275579,6534332,8258833,10304058] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock7 : singletonBlock 7 = [11063493,11458579,12280400,13595038,14055846,16538027] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock8 : singletonBlock 8 = [18176962,19934796,21817145,22473254,24530583,25978500,26726035] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock9 : singletonBlock 9 = [30708547,37011977,38978968,39991356,42075165] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock10 : singletonBlock 10 = [50015055,53741326,60409699,61814517] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock11 : singletonBlock 11 = [64697514,69209636,75588030,80653663,85969739,89656930] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock12 : singletonBlock 12 = [95408523,103502489,107737342,116595556] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock13 : singletonBlock 13 = [128423605,130893219,143779790,146467190,154755768,160473627] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock14 : singletonBlock 14 = [169345682,181741272,188188233,191475286,198178385] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock15 : singletonBlock 15 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock16 : singletonBlock 16 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock17 : singletonBlock 17 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock18 : singletonBlock 18 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock19 : singletonBlock 19 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock20 : singletonBlock 20 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock21 : singletonBlock 21 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock22 : singletonBlock 22 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlock23 : singletonBlock 23 = [] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem singletonBlocksChecked (i : Fin 24) :
    singletonBlock i.val = singletonBlockData[i.val]?.getD [] := by
  fin_cases i
  · exact singletonBlock0
  · exact singletonBlock1
  · exact singletonBlock2
  · exact singletonBlock3
  · exact singletonBlock4
  · exact singletonBlock5
  · exact singletonBlock6
  · exact singletonBlock7
  · exact singletonBlock8
  · exact singletonBlock9
  · exact singletonBlock10
  · exact singletonBlock11
  · exact singletonBlock12
  · exact singletonBlock13
  · exact singletonBlock14
  · exact singletonBlock15
  · exact singletonBlock16
  · exact singletonBlock17
  · exact singletonBlock18
  · exact singletonBlock19
  · exact singletonBlock20
  · exact singletonBlock21
  · exact singletonBlock22
  · exact singletonBlock23

private theorem singletonBlocksList :
    (List.range 24).flatMap (fun i => singletonBlockData[i]?.getD []) = [12,63,121,350,545,1168,2949,3850,7811,11776,14247,20334,32879,50491,57693,83965,105884,118328,162294,197745,261428,368874,433587,468964,546167,588161,679366,1083938,1227085,1467816,1555423,2053687,2166192,2531557,2941301,3240820,3732273,4277609,4472015,5545266,5781202,6275579,6534332,8258833,10304058,11063493,11458579,12280400,13595038,14055846,16538027,18176962,19934796,21817145,22473254,24530583,25978500,26726035,30708547,37011977,38978968,39991356,42075165,50015055,53741326,60409699,61814517,64697514,69209636,75588030,80653663,85969739,89656930,95408523,103502489,107737342,116595556,128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233,191475286,198178385] := by
  decide +kernel

private theorem singletonBlocksAll :
    (List.range 24).flatMap singletonBlock = [12,63,121,350,545,1168,2949,3850,7811,11776,14247,20334,32879,50491,57693,83965,105884,118328,162294,197745,261428,368874,433587,468964,546167,588161,679366,1083938,1227085,1467816,1555423,2053687,2166192,2531557,2941301,3240820,3732273,4277609,4472015,5545266,5781202,6275579,6534332,8258833,10304058,11063493,11458579,12280400,13595038,14055846,16538027,18176962,19934796,21817145,22473254,24530583,25978500,26726035,30708547,37011977,38978968,39991356,42075165,50015055,53741326,60409699,61814517,64697514,69209636,75588030,80653663,85969739,89656930,95408523,103502489,107737342,116595556,128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233,191475286,198178385] := by
  refine Eq.trans ?_ singletonBlocksList
  have checked : ∀ (rows : List ℕ), (∀ i ∈ rows, i<24) →
      rows.flatMap singletonBlock = rows.flatMap (fun i => singletonBlockData[i]?.getD []) := by
    intro rows
    induction rows with
    | nil => intro _; rfl
    | cons i rest ih =>
      intro valid
      have step := singletonBlocksChecked ⟨i,valid i (by simp)⟩
      change singletonBlock i = singletonBlockData[i]?.getD [] at step
      simp only [List.flatMap_cons,step,ih (fun j h => valid j (by simp [h]))]
  exact checked (List.range 24) (fun i hi => List.mem_range.mp hi)

private theorem singletonBlockMem (q i : ℕ) :
    q ∈ singletonBlock i ↔
      ∃ p, (32*i≤p ∧ p<32*i+32) ∧ p<764 ∧ 7≤p ∧ weight p+2<212128782 ∧ p.Prime ∧ weight p+2=q := by
  simp only [singletonBlock,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨⟨j,jr,e⟩,capP,low,weightP,prime⟩,rfl⟩
    exact ⟨p,⟨by omega,by omega⟩,capP,low,weightP,prime,rfl⟩
  · rintro ⟨p,⟨lo,hi⟩,capP,low,weightP,prime,rfl⟩
    exact ⟨p,⟨⟨p-32*i,by omega,by omega⟩,capP,low,weightP,prime⟩,rfl⟩

set_option maxRecDepth 12000 in
private theorem singleton_table :
    singletonPositions = ([12,63,121,350,545,1168,2949,3850,7811,11776,14247,20334,32879,50491,57693,83965,105884,118328,162294,197745,261428,368874,433587,468964,546167,588161,679366,1083938,1227085,1467816,1555423,2053687,2166192,2531557,2941301,3240820,3732273,4277609,4472015,5545266,5781202,6275579,6534332,8258833,10304058,11063493,11458579,12280400,13595038,14055846,16538027,18176962,19934796,21817145,22473254,24530583,25978500,26726035,30708547,37011977,38978968,39991356,42075165,50015055,53741326,60409699,61814517,64697514,69209636,75588030,80653663,85969739,89656930,95408523,103502489,107737342,116595556,128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233,191475286,198178385] : List ℕ).toFinset := by
  rw [← singletonBlocksAll]
  ext q
  simp only [singletonPositions,Finset.mem_filter,Finset.mem_image,primes,Finset.mem_range,
    List.mem_toFinset,List.mem_flatMap,List.mem_range,singletonBlockMem]
  constructor
  · rintro ⟨⟨p,⟨pbound,plow,pp⟩,rfl⟩,qbound⟩
    exact ⟨p/32,by omega,p,⟨by omega,by omega⟩,pbound,plow,qbound,pp,rfl⟩
  · rintro ⟨_,_,p,_,pbound,plow,qbound,pp,rfl⟩
    exact ⟨⟨p,⟨pbound,plow,pp⟩,rfl⟩,qbound⟩

private theorem singleton_iff (q : ℕ) (inside : q<212128782) :
    q∈singletonPositions ↔ 2≤q ∧ Reach 1 (q-2) := by
  simp only [singletonPositions,Finset.mem_filter,inside,and_true,Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨by omega,{p},?_,by simp,?_⟩
    · intro x hx
      have eq : x=p := Finset.mem_singleton.mp hx
      exact eq.symm ▸ hp
    · simp only [Finset.sum_singleton]
      omega
  · rintro ⟨two,s,sub,card,weight_sum⟩
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp card
    refine ⟨p,sub (Finset.mem_singleton_self p),?_⟩
    simp only [Finset.sum_singleton] at weight_sum
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem class146 (q : ℕ) (inside : q<212128782) :
    BRep (240*q+146) ↔ BRep (240*q+65) ∨ q∈singletonPositions := by
  have bound : 240*q+146≤B := by change 240*q+146≤340250525752; omega
  rw [rep_iff bound]
  constructor
  · rintro ⟨e,he,k,hk,t,ht,eq,hit⟩
    simp only [offsets,Finset.mem_insert,Finset.mem_singleton] at he
    have shape : (k=49 ∧ t=q) ∨ (k=1 ∧ 2≤q ∧ t=q-2) ∨ (62≤k ∧ t≤q) := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rcases shape with ⟨kEq,tEq⟩ | ⟨kEq,two,tEq⟩ | ⟨size,below⟩
    · rw [kEq,tEq] at hit
      exact Or.inl ((class65 q inside).mpr hit)
    · rw [kEq,tEq] at hit
      exact Or.inr ((singleton_iff q inside).mpr ⟨two,hit⟩)
    · exact (no_large size (by omega) hit).elim
  · rintro (high | extra)
    · have hit := (class65 q inside).mp high
      exact ⟨97,by decide,49,by decide,q,(by change q≤1417710523; omega),by omega,hit⟩
    · obtain ⟨two,hit⟩ := (singleton_iff q inside).mp extra
      exact ⟨625,by decide,1,by decide,q-2,(by change q-2≤1417710523; omega),by omega,hit⟩

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q inside
  rw [← singleton_table]
  exact class146 q inside
