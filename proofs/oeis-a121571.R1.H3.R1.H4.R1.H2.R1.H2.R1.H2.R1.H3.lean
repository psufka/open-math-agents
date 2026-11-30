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

namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

end FourthQuotientCount

namespace FourthQuotientCount.DAG.Audit.Data
open Finset

def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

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
  (t[q % 257]?.getD []).contains q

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

private def downCost : List ℕ := [0,1314638,2136459,2531545,3290980,5336205,7060706,7319459,7813836,8049772,9123023,9317429,9862765,10354218,10653737,11063481,11428846,11541351,12039615,12127222,12367953,12511100,12915672,13006877,13048871,13126074,13161451,13226164,13333610,13397293,13432744,13476710,13489154,13511073,13537345,13544547,13562159,13574704,13580791,13583262,13587227,13591188,13592089,13593870,13594493,13594688,13594917,13594975,13595026]
private def upCost : List ℕ := [460808,2942989,4581924,6339758,8222107,8878216,10935545,12383462,13130997,17113509,23416939,25383930,26396318,28480127,36420017,40146288,46814661,48219479,51102476,55614598,61992992,67058625,72374701,76061892,81813485,89907451,94142304,103000518,114828567,117298181,130184752,132872152,141160730,146878589,155750644,168146234,174593195,177880248,184583347,205751516,220776358,228571833,244744539,253128106,266083983,293405866,298147105,343330663,359430071,387465139,405027243,423159902,429333021,448245460,481104113,501642544,522813954,530013974,552049404,574748053,590255442,598123097,646955722,689834948,698655279,716544526,744007611,772238243,781821465,841174460,861677765,893121577,936355403,992550559,1039272413,1099941112,1150333730,1189236087,1229105575,1256230374,1311809664,1354676449,1383826350]
private def queries : List ℕ := [128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233]

set_option maxRecDepth 30000 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
private theorem qBound : ∀ q ∈ queries, q ≤ 126065450+62122783 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge≤i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩))
    (by omega)

private theorem downMem : ∀ i ∈ Limits.low 49, Limits.down 49 i ∈ downCost.toFinset := by decide +kernel
private theorem upMem : ∀ i ∈ Limits.high 49, Limits.up 49 i ∈ upCost.toFinset := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem downUnique : ∀ i ∈ Limits.low 49, ∀ j ∈ Limits.low 49,
    Limits.down 49 i = Limits.down 49 j → i=j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem upUnique : ∀ i ∈ Limits.high 49, ∀ j ∈ Limits.high 49,
    Limits.up 49 i = Limits.up 49 j → i=j := by decide +kernel

private def table1 : Array (List ℕ) := #[[],[],[7456343],[],[],[4583343],[129791],[],[29279504],[],[],[26166723],[],[],[],[],[],[4366961,42544825],[2294000],[11374582,14771351,38698308],[19863293],[],[],[],[],[],[],[15559321],[],[],[],[4573346,49336064,52732833],[],[],[51187238],[],[],[],[],[],[],[22350560,25747329],[16883914],[],[],[19940932],[],[],[],[],[],[23472632,30149235],[15529534],[],[],[49739321],[],[],[61224,8861161],[],[],[],[],[],[],[36940474,40337243],[53900676],[],[],[],[],[33642656],[22024715],[30291892],[],[],[],[],[53244567],[],[19255805],[],[],[3306388,26186070],[],[],[3133944],[],[5928050],[],[],[],[],[45009274],[17253532],[25529961],[],[],[],[],[],[57540859],[38705844],[],[],[],[55215014],[17896302],[],[],[17294668],[],[],[],[6860215,9466195],[],[28229510],[],[13903304,29826253],[10991238],[],[],[],[],[35726465],[],[],[],[],[],[],[],[],[48991786],[],[8018278],[],[],[],[],[42819424],[8011859],[],[],[],[],[12179633],[11020307,55783025,59179794],[],[],[21277180],[],[],[245845],[],[],[],[],[11523524],[],[],[],[],[6778795],[28068419,31465188],[],[],[],[21976495],[],[],[],[],[1897347,3288231],[6508185,15308122],[44740277],[],[],[],[],[],[15819816],[],[],[5330878],[17754773],[],[],[],[36738853],[],[],[],[],[],[9492233],[25702766,43292360],[],[],[1884780],[],[],[],[],[],[],[9024247,16306856],[8836124,47453715],[],[32344687],[],[],[27195695],[7270743],[],[],[],[20468211],[],[46797606],[],[],[210191,600831,61661975],[],[],[],[],[14061982,17458751],[],[19812102],[13132416,30896770],[],[],[],[38562313],[],[],[],[],[33947369],[],[35058125],[51093898],[32258883],[11576809],[],[14800105],[],[],[],[],[],[24108394],[5273379,34402016],[],[],[]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp1 : scan (rejectedDemand queries 126065450 0 table1) upCost 1 62122783 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown1 : scan (bucketHit table1) downCost 1 61661975 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 1 0 460808 downCost upCost queries table1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808] : List ℕ).toFinset upCost.toFinset 1 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp1
  · exact checkDown1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table2 : Array (List ℕ) := #[[2924660],[14767221,19846312,23243081,28818696,32356815],[],[],[25705915],[13754388,44409862],[2985061,25574847],[3436354],[],[],[42084017],[1833192,4765305,5371311,7086015,38669516,42066285],[10913774,14310543,36518170,38237500],[3429935,19190203,19402485,22586972],[4163671],[24355391],[],[13098279,16260150],[7597709],[6438383,51201101,54597870],[15098513,32366086,35762855],[],[9532666,13319304,16695256],[6429906],[4112538,35862061,48875256,52272025],[11556544,14953313],[28516746],[50726430],[10954910,14351679,22595468],[],[6941600],[8258726],[3126437,3917226,4862986,6523206],[17480659,35070253],[8876557,21889752,25286521],[2196871,16423106,19961225],[7563546,10960315,23486495,26883264],[4651480,8048249],[14812233,27860637],[27626768],[17394571],[],[29386707,32783476],[8084749],[23011824,29688427],[15068726,16824550,34414144],[1926261,10726198,24122580],[40158353],[21323338,49278513],[18973588],[],[3864560,8400353,42652028,46048797],[],[1678520,5075289,19625344],[],[7428640],[38575499],[13172849],[23466471,36479666,39876435],[1672101,5068870,53439868],[8589257,26178851],[18317479,32156929],[13321914],[],[5839875,9236644,33181848],[4680549,8077318,21563907,52840036],[11589995,29831084],[4910309,22674663],[14937422,18334191,21120842,38710436],[2285827,19875421],[18343959],[30340206,52783759],[2416643,8845498],[15231178,18794997],[],[],[2845580,5183766,8580535,10082186,25725262],[],[2177125,4442323,11724932],[2673136,4254200,22018554,31609280,42871791],[24036776],[3354702,3835806,5467242,27762763],[8927748,25125430],[6577998,29684097],[10342535,22613771],[2688819,3778756],[15636737,19033506,44548466],[],[25069153],[4623776,15886287],[26179909],[16896042,42215682],[3565196,8968364,12365133,23380667],[2698593,23607856,38400519,41797288],[13783261,57080051],[5921889,38245036],[],[],[],[9480058,12876827],[12571769,17435494,30161363],[15230178],[2387889,21057397,26314846],[7479831,11415015,14811784,16833860],[5948369],[17944616],[33980389],[6399407,9005387,15145374,30399095,33795864],[],[],[3175859],[13442496,29365445,34322718],[10530430],[3152475,6549244,19213690,30476201],[4593989,11641186,19363008,20401288,22759777,36952602,40349371],[27676959],[6994885,14064698],[17288507,35265657,38803776],[10218181],[],[],[7337214],[],[33666609],[2684489,6081258,9967098,13363867],[2496366,4500452,5893135,29820092,41113957,44510726],[10985077,48530978],[26004929,29401698],[7557470,42965131],[12165995],[20855937,24252706],[2874419,4327754],[],[6681105,22707111],[7551051,11089170,17765773],[3146072,14128453,17525222,19356347],[8661807],[24697580,40457848,43854617],[5862565,25431316],[11718825],[10559499,21584799,42309022,55322217,58718986],[2749784],[8320260],[20816372],[],[11118993,15250525,21927128],[7307427,37962901],[13472344,16869113,19127886],[6792658,8005698,10189427,24557012,27953781],[15281369,41517214],[1669108],[11062716],[32222555,35619324],[],[21259194],[34073729],[6317987,10977397,17908430],[14594416,21271019,27607611,31004380],[6651318],[28718367,32115136],[44754140,48150909],[21515687,25919125,29315894,40861105],[5237051,8633820],[6872343,46605314],[8460347,11857116,27770299],[25420549],[2827423,13802608],[6047377,14847314,22069785],[44279469],[6960757,16148507],[17768636,21165405],[2330390,12301990,28062258,31459027],[1811765,6359123,13035726,45022460],[],[11033698,15359008],[],[32625812],[4513354,4870070,24764440],[13146499,17293965],[21413676],[1640354,2967759,18890708,25567311],[6732296,10947610],[36278045],[22939746,26336515],[45157397],[26322382],[10377589,19826965,23223734,24790920],[4279237,36787167],[9031425],[17307854,25241958,42831552],[5512840],[],[1423972,16529147,36205067,39601836],[4911206],[8431593,13178383,32358550,35755319],[13523535,16920304,38056241,49318752],[30483737],[],[],[8563439,15846048,36131058],[8375316,29060732,46992907],[1519842,2142296,9674195,10225717,17442791],[9219563,12616332,25709968,31883879],[3752917,6874953],[9072561],[26734887],[1630357,6809935,46393075],[23343003,48662643],[29827628],[14673881,44847480,48244249],[20007403],[],[5681197,10341635,21604146,46336798],[2398537,2769131,9018086],[],[],[8416452,19407571,36608324],[1346126,10544156,13940925],[27504358],[],[13601174,16997943],[],[19351294,40427350],[7246338,12671608,21592335,30435962],[5025088,20948037],[2113022,3895574],[17132874,20529643,23809477,27206246],[9189776,12586545,38101505,40769679],[],[],[11040950,26848249,43399563,46796332],[34123920],[20511659],[2521403,5918172,8893718],[17160895,34597317],[50633090],[4372577,13314378,31798075],[11116001],[],[12712744,14339297,40113570],[33997485],[2798200,6124808,47560918,50957687],[],[2278291,4884271],[13055073],[18612956,23647586],[4812571,27302898,30699667,33941208],[9321380,15684957,19081726],[6409314,23952134,27348903],[],[],[9593033,25803308],[3301417,6995535],[2142091,31144541,46904809,50301578],[12309526,31878277],[4122535,12916047,16312816],[12398964]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp2 : scan (rejectedDemand queries 126065450 1314638 table2) upCost 2 60808145 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown2 : scan (bucketHit table2) downCost 2 58718986 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 2 1314638 3403797 downCost upCost queries table2 downOrder upOrder qBound
  · exact floor ([0,1314638] : List ℕ).toFinset downCost.toFinset 2 1314638 1314638
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989] : List ℕ).toFinset upCost.toFinset 2 2942989 3403797
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp2
  · exact checkDown2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table3 : Array (List ℕ) := #[[5984759,38383207],[3635009,7584071,19548192,23344339,26741108],[4002777,7399546,16274013,19670782],[12380978],[4304497,4910503,6625207,12693748,25195513,38208708,41605477],[9030214,18125187,36057362],[6507246,7926400,13183849,18729395,22126164],[3702863,9546529,12943298,14774423],[4079883,19840151,23236920,23894583],[4813619,10556284,13953053,35875924,39272693],[6025375,12637471,15799342,17040909,20437678,20849392],[7136901,17268098,20664867,35457530],[5977575,7443503,10840272,12407458,37727098,50740293,54137062],[18892083,24403705,31905278,35302047],[3738336,16542333],[4924392,9071858,12858496,16234448],[5969098,13191569],[6537069,10668601,17345204,35401253],[4145685,6232011,7270291,9628780,11095736,14492505,23821605,27218374],[8890420,12287189,14545962,28055938],[14717639,18114408,19975088,23371857],[4157510,4536842,8472026,10494102,13890871,22134660,25672779,36935290],[18100275],[6480792,11604858,15001627,16568813],[7797918,27640631,31037400],[3456418,4402178,6062398,8805616,12202385,23747596,27456106],[16677270,17019851,34609445],[8415749,29491805],[10656790,13326506,19500417],[7102738,8307040,10012492,10499507,16689095,23025687,26422456,27982960,31379729],[4190672,7587441],[4956276,12873932,14351425,16270701,24136443,27399829,27533212],[5301428,8698197,14061530,16420019,17458299,27165960,29834134,34009613],[16933763,21337201,24733970,36279181],[4051896,7724940,11121709,17444166],[10948749,14345518,15912704,28925899,32322668,32464018,35860787],[3878423,7275192,7623941,23188375,27908951],[9576114,20838625],[9220684,16363742,33953336],[4394225,6225350,10265390,17487861,23661772],[39697545],[7650931,11566583,20862530,27326851,30723620],[7024109,18512780],[4300167,23480334,26877103,38170968],[4645319,8042088,8453802,15120896,29178025,40440536,42191220,45587989],[21605521,23061940],[4614481,6451774,19164536,36625373,40022142],[5826237,9223006],[6967832,17912948,28043888],[9208873,20182516,38114691],[7677411,8564575,12712041],[3738116,16367353,16831752,19764122,23005663],[4608062,4749412,8146181,11426015,14822784],[8128449,11185464,13016589,16413358,25718043,28386217],[5718818,17856671,31696121],[12861106,18357822,21754591,37514859],[14464787,19091558,22488327],[5379067,8775836,21740458],[4219741,5795665,7616510,8128197,15245041,18641810,20208996,35969264,39366033,52379228],[11129187,20942732,32205243],[4449501,4777433,5377271,13370228,22213855],[12725930,14476614,17873383,20660034,38249628],[19414613],[8910767,12307536,15587370,17883151,18984139],[4364438,11947223,29879398,31623143,35019912],[8384690,10529355,12788128,16184897,27730108],[3849669,5062709,8596459,14770370,21614023],[8941611,12338380,18626142,33474317,35177456,38574225],[14639302,25901813],[4722958,8119727,9621378,12289552],[29279566],[3981515,6229494,8938788,11264124,31549134],[3793392,12714119,14919436,18316205,21557746,31148472,42410983],[5092271,5643793,23575968,27733971,31130740],[4637639,8034408,11568672,14965441,27301955],[8254658,8466940,11651427,14931261,18328030,24664622],[3708329,4490637,6117190,29223289,31891463],[9881727,13419846,22152963,25775378],[41811151],[15175929,18572698,18761079,22976136,34521347,37918116],[19494815,25245704],[3929354,11633443,40265556,43662325],[4162968,5517358,10390849,15425479,21430541,24827310],[8282679,19080791,22477560,25719101],[5759711,7462850,10859619,16435234,41754874],[4436162,8507556,11904325,15730027,19126796,22919859],[23147048,37939711,41336480],[4017768,9808749,13205518,13322453],[3834528,5461081,14825647,17581201,32026400],[5962232,9359001,13191385,25119269],[6695968,10092737,11659923,22922434,38682702,42079471],[4087419,23656170],[4693940,8090709,9019250,12416019],[4176857,12110961,29700555],[9734740,14769370,26286054,29682823],[6545114,17010411,18424682,20596589,21821451,24134708,25854038],[6806741,7019023,10203510,10954207,14350976],[5487561,15073918,18470687],[12550950,15947719,17483808,19227553,22624322],[3789307,4607852,8004621,33519581,36187755],[3876688,14684566,16925092,17352740,29938287,33335056],[19996757],[6459026,22266325,38817639,42214408],[19982624,23000061,23379393],[4037831,7434600,15929735,16883976,18451162,21847931,33861910],[4311794,30447409,33844178],[6088436,12578971,18752882,30015393],[4133181,5889005,10968096,11180378,14364865,18902200,19940480,22298969,23478599,36491794,39888563],[27216151],[6534077,13603890,16133284],[10189389,13586158,16827699,33262078,38342968],[4876172,8038043,9757373,10212006,35531646],[6838625,10235394,16696631,29415561],[10580546,31716483,35113252,42978994,46375763],[6876406,24143979,27540748],[8689799],[5097197,8473149,33205801],[5620450,9506290,12903059,14031032,29791300,33188069],[4039644,5432327,22720974,26117743,27639954,29359284,40653149,44049918],[3885959,6731206,7282728,10524269,11103033,14499802],[6276574,19370210,22766979,25544121,28940890],[3931964,15477175,42504323],[6129572,11705187,14373361,15243306],[5011109,7381934,20395129,21221384,23791898],[3866946],[17003245,20400014,42322885,45719654],[6220297,7727602,22246303,23487870,26884639,27296353],[8334123,8461338,10628362,11730892,17304965,41904491],[4441088,7817040,13667645,17064414,18895539],[8200999,11739118],[4001877,7398646,10185297,15264388,18661157,24236772,27774891,39997040,43393809],[5401757,6075097,8939876,24970508],[6590126,19638530],[19404661,21123991,41848214],[5473463,9172464,13717252,30268566,33665335],[7601167,7859452,20992923],[7241882,21164600,24561369],[],[10658185,14789717,21466320],[6846619,8602443,26192037,37502093],[13011536,16408305,18667078,34087592,37484361],[4303349,6331850,7544890,9728619,11083009,15252577,18649346,24096204,27492973,31936246],[13101231,14608279,14820561,18005048,41056406],[],[5934017,14189885,19773467,20866488],[6246787,18748552,31761747,34429921,35158516,37826690],[8516355,11678226],[11403237,20798386],[4701192,8097961,20508491,23905260,33612921,40456574],[5481959,10516589,17447622,27784162,31180931],[14133608,14171901,17568670,20810211],[4950742,5950729,6190510,8737380],[10821137,14217906,15244364,28257559,31654328],[5960497,31280137,44293332,47690101],[6974620,10371389,12445122,17956744,25458317,28855086,40400297],[4776243,8173012,10095372,12672311,23934822],[5099807,6411535,46144506],[6372986,7999539,9769755,11396308,18013544,27309491,33773812,37170581],[24959741],[10747128,13341800,44617929],[3676802,21608977],[],[6499949,6715315,10112084,12898735,15687699,19225818,30488329],[4294633,11653314,12273198,15669967,17307828,20704597],[10121852,11841182,15379301,24359909,27601450,30998219],[5898315,6378391,12574918,12741968,44561652],[3466325,17300635,21009145],[7009071,10230309,10572890,23278713],[4443698,23044844],[4209829,6650044,19463550,22860319,32165004],[4052546,24303632],[12685691,24804783,28201552,43961820],[3502825,5969768,9366537,20952868,25538519,28935288],[9973058,13796447,18429900,23387173,25106503],[6059206,6271488,9455975,10486802,12242626,29832220],[10997205,19540656],[8427463,9465743,11224394,11824232,16903323,22478938,25875707,26017057,29413826],[16741414,21461990,44696589],[14391664,25861574],[6352962,9916781,19366157,22762926,24330112],[3818429,7414630,10811399,36326359,38070104,41466873],[19235089,22631858],[15043420,16847046],[5052032],[],[8673935,16068339,22731064,33993575,35744259,39141028],[4143026,4450398,15158560,35726527],[7970785,12717575,15385749,18884547,30178412,31897742,33575181,35294511],[5561154,13062727,16247214,16459496,37595433,48857944],[4007333,21596927,30022929],[13735555,18015633,21412402],[8739990],[6758521,9920392,10155290,13317161,35670250],[4654720,28599924],[3495394,4349662,9213387,9764909,16981983,21939256,48258112],[7008071,8758755,12155524,25249160,29423097],[6414145,6830228,18092739],[6589677,6979546,8017826,8611753,10355498,10376315,13752267],[3486917,15293497],[13762035,14729640,29522303,32919072,45932267],[4905045,8613555,14495771,22882195,25758282,48201835],[4263574,6923267,22176988,25573757,29366820],[10649254,14213073,44386672,47783441],[8011921,16255710,19652479],[],[3998611,5220389,5500262,9880827,21143338],[3693553,5315737,8557278,21283147],[10991583],[11140901,12179181,14537670,17436630,27027356,28730495,32127264],[5933568,7955644,8192341,18946763,19454852,36147516],[5842591,10083348,13480117,13621467,17018236],[4345824,4620557,9066400,20543506,27043550,30581669],[25102173],[5760611,6267158,8472475,11869244,21520879,24917648],[6494347,21287010,24683779],[11054813,14451582,39966542],[6785530,10323649,21131527],[4564280,20487229,25444502,26443718],[5141760,6972885],[10335474,16672066,20068835,21597985,23348669,26745438],[8728968,10484792,12125737,12314118,13881561,28074386,31471155,40308871],[4386440,7783209,13047854,17782822,18798743,21179591],[5186482,19025932,33818595,37215364],[3943888,9201337,10580142,14983580,18380349,26387441,29925560,42938755,46335524],[12633830,16030599,33663112],[20050851],[5457364,8432910,39709039],[14485004,16700087],[9543666,13285586,16682355],[3911769,7989845,11134240,12853570,25579439],[4485651,6744424],[5212962,16475473,32235741,35632510],[6833091,10229860,12251936,17209209,39652762],[17126713,20523482,33536677],[5664000,13362692,34086915,47100110,50496879],[5646268,19839093,23235862],[4423463,10563450,11977721,15374490,25817171,29213940],[6982156,10378925,12594265],[18152148,21690267],[13828895,26842090,30238859],[8860572,8887557,15224149,18620918,29740794],[5250237,5948506,8647006,10478131,10905779,23491326,26888095],[14631766,16334905,19731674],[7059262,11994433,14781084,15819364,18177853,32370678,35767447],[9132225,13535663,16553100,16932432,25342500],[9482774,12004201,15400970],[12706583,24000448,27397217,30683733,34221852,46444001,49840770],[5902509,11848718,15386837,31417469],[8891420,12288189,12455239,13037087,15852008],[11938156,25851622],[9686323],[3742428,6372309,7139197,13048912,14306413,19385504,22782273,31896007],[3765045,29084685],[5385174,8781943,10249670],[5593602,15678796,19075565,25269522,28666291,36532033,39928802],[6403153,13293580,17697018,21093787,32638998,43949054],[21423005,24819774,25114039]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp3 : scan (rejectedDemand queries 126065450 3451097 table3) upCost 3 58671686 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown3 : scan (bucketHit table3) downCost 3 54137062 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 3 3451097 7985721 downCost upCost queries table3 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459] : List ℕ).toFinset downCost.toFinset 3 2136459 3451097
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924] : List ℕ).toFinset upCost.toFinset 3 4581924 7985721
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp3
  · exact checkDown3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table4 : Array (List ℕ) := #[[7447860,9085721,12482490,14313615,18487552],[7157194,16137802,19379343,22776112],[10095476,13492245,35415116,38811885],[9078528,12787038,16580101,19976870,20388584],[15056606,16807290,20204059,34996722],[6865760,6982695,10379464,11946650,14822737,37266290],[9135328,11241443,14638212,18431275,23942897,25686642,29083411],[6851627,10248396,16081525],[8716934,16582676,19979445,35739713],[12730761,17316412,20713181],[6076261,10207793,16884396],[6809483,9167972,10347602,21610113,23360797,26757566],[6791751,8429612,11826381,14085154,23343065],[6501085,10670653,14067422,14256831,15481693,17653600,17794950,19514280,21191719,22911049],[8011218,8519307,25211971,36474482],[12130929,17639467],[9607961,11144050,14540819,16108005,16284564],[14166628,27179823,29847997,30576592,33244766],[8344808,10585334,11012982,11741577,13982103,14409751,23286788,26995298],[6821313,16216462],[15926567,19323336,29030997,35874650],[10195982,12865698,16660303,17039635,20057072],[7846232,9551684,9589977,12986746,14508957,15508173,16228287,27522152,30918921],[27504420],[6239213,9635982,10662440,12413124,15809893,23675635,27072404],[8025107,8237389,13600722,15959211,16997491,17138841,20535610,29373326,33548805],[7863198,13374820,20876393,24273162,35818373],[7264132,8090387,9793526,10660901,13190295,16983358],[7246400,10487941,13884710,15451896,32003210,35399979],[6814384,7269017,22727567,27448143,29191888,32588657],[9115306,10356873,13753642,20377817],[6165204,8759876,28773494,40036005],[17027053,21200990],[],[7190123,11105775,14643894,26866043,30262812],[6563301,7071390,7691274,11088043,26848311],[6507533,19777985,21300196,23019526,24696965,26416295,37710160],[6273664,7581280,7992994,8160044,14660088,28717217,39979728],[12718711,16427221,21144713,22601132],[5990966,9137417,12534186,36164565,39561334],[8033603,8762198,8903548,11430372,12300317],[14881626,17452140,18278395,27583080],[8748065,19721708],[7216603,8103767,13061040,14060256,39379896],[15906545,16370944,19303314,20544881,20956595,24353364],[7685373,9214523,10965207,14361976,18805249],[10724656,12555781,15952550,27925409],[6415281,8796129],[6642470,7242308,12321399,17897014,21293783,21435133,24831902,37054051],[5996887,14003979,16880066,18630750,22027519],[13298772,16695541,21279650],[7667389,13064903,14784233,16461672,18181002,19748188,35508456,38905225],[6229475,7377494,10774263,20481924,27325577,31744435],[12909420,14653165,18049934],[12265122,18221611],[],[8449959,11846728,15126562,18523331],[11486415,18149140,19852279,23249048,31162335,34559104],[10068547,10576636,12327320,15724089,27269300,31144603],[8135651,8140020,10803825,12309588,21153215,25596488,28993257],[6761473,8480803,10158242,11665290,11877572,18165334,21703453,33013509,34716648,38113417],[14178494,25441005],[11828744,13433709,16830478],[12408794,15805563,28818758,31486932],[8477980,8735237,31088326],[8460248,12253311,14458628,17855397],[17357332,17565502,27273163,30669932],[7573600,11107864,14504633,24841173],[7793850,11190619,11228912,14470453,17867222],[31430655],[7878148,8904606,12301375,12959038,25314570],[10147716,24940379,28337148,41350343],[6105364,9502133,9913847,11616986,15013755,18300271,22515328,34060539,37457308],[6332553,7152383,9729322,17595064,19034007,20991833,24784896],[11172635,39804748,43201517],[9930041,11673786,13468160,15070555,20969733,24366502,30830823],[7821871,18619983,22016752],[7002042,7804139,10398811],[15269219,16701223,18665988],[6409659],[6558977,7597257,9347941,9955746,12744710,12886060,16282829,24148571,27545340],[8330993,8710325,9330209,14364839,17120393,31565592],[7178863,8898193,9039543,12436312,12730577,24658461],[6235160,9631929,11199115,22461626,25999745,38221894,41618663],[7164730,10960877,14357646,23195362],[7287320,7629901,16938955,20335724],[16705086,20101855],[9273932,12812051,16520561,25825246,29222015],[6084306,16549603,17963874,21360643,23673900],[6345933,9742702,20862578,21861794],[14613110,18009879,22595530],[7456689,10853458,12090142,15486911,17047415,18766745,20444184,22163514],[7543813,9299637,23492462,26889231,35726947],[8054216,8465930,13200898,16464284,16597667,16891932],[6522754,8281405,19535949,23074068],[5998218,10401656,13798425,15122232,18519001,21805517,25343636,38356831,41753600],[6508621,8051906,11448675,19521816,22539253,22918585],[6973792,15468927,16423168,17990354,21387123],[16973406,29986601,33383370,35127115],[9903080,12118163,16292100],[8703662,10507288,12100431,13904057,23017791],[6552316],[15672476],[9728581,13125350,16391306,19788075,27653817,31050586,32801270],[7577235,8818802,9751198,12215571,12627285,35070838],[6377817,9045991,9774586,12442760,12544789,15941558,16235823,27235423,28954753],[10119738,29504991,31255675,34652444,42518186,45914955],[10669976,15257169,18653938,23683171,27079940],[7395797,8228991,10792566,15072644],[8012341],[6977403,13570224,17108343,29330492,32727261],[9246971,22260166,25656935,27179146],[6270398,6821920,10642225,14038994,15599498,18996267],[6323855,18909402,22306171],[11752981,15016367,15149750],[7412509,13912553,14782498,17450672],[6921126,8953739,11971176,12350508,20760576],[7422277,8389882,10819046,11786651,26579314],[8156013,11552782,16542437,19418524,19939206,22815293,41862077,45258846],[7266794,10804913,15525489,19233999,23027062,26423831,26835545],[7706265,7873315,8000530,8455163,11270084,41443683],[7356232,13312721,21269698],[11278310],[6937838,8466988,9724489,14803580,18200349,27314083],[8479068,14943389,18340158],[6129318,8048594,19177722],[8197912,9236192,11096872,14493641,18943853,20687598,24084367,25787506],[8711656,13115094,13256444,16511863,16794563,28057074,29807758,33204527],[7140359,9222059,10678478,20532115],[6123411,6781074,7690597,20703792,24100561,24241911,27638680],[14966268,18762415,22159184],[18577890],[7799054,8141635,18344021,25731229],[8111824,20613589,33626784,37023553],[7380660,10622201,14791769,18188538,31475438],[12640423,14147471,17544240,19104744,22501513],[],[7392485,13729077,15258227,18654996,19312659,20405680],[7541803,9371129,18287744,20955918,25131397,33969113,37365882],[6708096,8055547,10104865,11217418,12458985,14839833,15855754],[10942429,12686174,16082943,30875606],[6258348,7637153,7825534,12040591,20047683,23444452,23585802,26982571,39995766],[8559270,9690841,14310159,19821781,27323354,30720123],[11960409,13711093,17107862],[8276572],[8145246,8609645,10360329,11542015,13757098,14783556],[6600677,10342597,30819329],[6513812,8191251,9910581,11984314,17495936,19239681,22636450],[9634564,12211503,23474014],[10135715,13532484,29292752],[6242680,9308947,10869451,14266220,17552736,21090855,33313004,36709773],[13518351,14183724],[7022934,10286320,10419703,11986889,27747157,31143926,44157121],[12720625,16896104],[7620461,9034732,19165672,22874182],[6254507,9651276,12437927,18765010,30027521],[11192506,11812390,15209159,15350509,18747278],[6074866,7489137,9661044,10885906,14918493,23899101],[12281160,23401036,26797805],[7535142,7962790,16839827,19508001,20548337],[6548263,8292008,9769501,11688777,13391916,22817905],[9479606,11838095,12876375,22584036,25252210,29427689],[6189236,6417195,10213342,10592674,13610111,19002742,22399511],[6539785,9061212,12862242],[6366825,9763594,11330780,21057459,24343975,27740744,27882094,31278863,43501012],[8905729,9047079,12064516,12443848,23327027,25077711,28474480],[6697329,9512250,10094098,13335639,22926365],[8995167,11781818,19511864,22908633,29371412],[6743334,10536397,19079848],[6709154,7966655,9004935,10105923,10763586,11363424,16442515,25556249,28953018],[16280606,21001182,22744927,26141696],[7306681,13930856],[12735807,22326533,33589044],[6953822,10350591,10538972,14754029,24596101,26299240,29696009,37609296,41006065],[11272708,17023597,18480016,18774281,22171050],[14582612,32043449,35440218],[13208434,16605203,20401350],[13331024],[6041220,8213127,9437989,22270256,33532767],[14697752,18855755,22252524,35265719],[6087225,11785429,14924941,15182198,18423739,29717604,33114373],[6844091,10240860,15786406],[6603540,8434665,11831434,21136119,23804293],[13274747,16897162,17554825,20951594],[7613295,8279182,32932935],[6297713,9459584,9694482,9882863,12856353,14097920,14509634,17906403],[10616599,14325109],[6067700,9464469,21478448,31387340,34784109,47797304],[6547263,12552325,15949094,16360808,18063947,21460716,28962289],[6369420,8788304,10202575,13599344,17631931],[6128869,6518738,7557018,9894690,9915507,13291459],[6851811,10248580,14832689],[7725612,11005446,13301227,14268832,14402215,29061495,32458264],[8152747,14034963,20878616,25297474],[6462459,8206204,8702985,11602973,21716180,23148184,25112949],[10188446,11774650,17032099],[7551113,14044218,15794902,19191671,19333021,22729790,30595532,33992301],[10057378,11760517,14777954,15157286],[7707628,8661869,10229055,13625824],[20822339,24697642],[10530775,17407838,20804607],[8132195,10337512,10680093,11718373,13734281,14076862,15256492,16975822,26566548,28269687,31666456],[7731533,18994044,23152047,26548816],[6986748,7713801,10383517,13160659,16557428],[7069503,8605592,10349337,13746106,20082698,25039971,30120861],[24641365,27309539],[8011667,8474524,8837922,9930943,11408436,21060071,21193454,24456840],[6033539,11118541,20826202,23494376,24222971,26891145],[10594005,13990774,18394212,29939423,33336192],[9862841,11104408,14501177,14912891],[7051519,8005760,9572946,12969715,24983694,25982910,29521029],[6512077,16848617,20245386,21569193,24965962],[6633125,9874666,14498867,17895636,21137177],[6277695,10023984,11853310,13420753,27613578,31010347],[7322401,11148103,12587046,14544872,17322014,18337935,20718783],[7255068,18565124,33357787,36754556],[7021199,8623594,8740529,14522772,17919541,24383862,29464752],[12173022,12999277,15569791],[8609461,20537345],[7077999,8781138,12177907,22838267,26235036,34100778,37497547,39248231],[14024196,15265763,18662532,19074246],[9082858,12824778,16221547,33682384],[7529037,10673432,25118631],[6283616,21704130,25100899],[6265884,13842758,16014665,17239527,19552784,31774933,35171702],[6372283,9769052,16748401],[10491994,13424364,13888763,16665905,20062674],[8483026,12901884,33626107],[6365090,10073600,19378285,22046459,22775054,25443228],[10102642,11516913,12343168,12770816,14913682,25356363,28753132],[6521348,9918117,15414833],[8125029,11521798,16148569,21229459],[13368087,15400700,18418137,18797469],[8426749,12302052,13869238,17266007,29279986,33026275],[8186198,10017323,10444971,14602974,17999743,25865485,29262254],[7030470,10427239,14170958,15874097,19270866],[6386172,6598454,9782941,11533625,14320276,15358556,17717045,18896675,31909870,35306639],[13074855,16092292,16471624],[9021966,11543393,11551360,12644381,14940162],[9004234,10526445,12245775,23539640,26936409,28680154,33761044],[9845139,14926029,21390350,24787119],[8430612,11827381,12114707,12576279],[5998622,12286384,15683153,25390814,27134559,30531328,32234467],[8299544,9225515,11696313,19562055,22958824],[6678389,9346563,12588104],[28623877],[5995799,8321135,9788862,25209376,28606145],[6374361,9771130,11976447,15217988,18614757,23058030,24808714,28205483,36071225,39467994],[17236210,20632979,24790982,32178190],[8625683,20962197,24358966],[10895251,11988272,37922399],[7123263,9791437,10661382,19087384,22883531,25551705,26280300,28948474],[6938738,7080088,10476857,15813205,19209974],[11920170],[12232940,12421321,15818090,24734705,31578358],[8569406,13155057,16551826,17664379,18905946,22302715],[6046438,7465592,8690454,11003711,12723041,37322567]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp4 : scan (rejectedDemand queries 126065450 5982642 table4) upCost 4 56140141 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown4 : scan (bucketHit table4) downCost 4 47797304 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 4 5982642 14325479 downCost upCost queries table4 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459,2531545] : List ℕ).toFinset downCost.toFinset 4 2531545 5982642
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758] : List ℕ).toFinset upCost.toFinset 4 6339758 14325479
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp4
  · exact checkDown4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table5 : Array (List ℕ) := #[[9787588],[16121868,19518637,19659987,23056756,35278905],[16855604,20252373],[13995966],[9886794,13762097,21149305],[9869062,22882257],[10209845,13606614,15020885,17334142,20730911],[14522820,17919589],[11670121],[14104426,15823756],[13705820,16373994,20549473,29387189,32783958],[10124526,10257909,10552174,13521295,13948943],[],[12179243,15465759,18862528,19003878,22400647,35413842],[16199495,16578827,19596264],[12525938,14048149,15047365],[10633648,14030417,27043612],[10201632],[16678033,20074802],[12914012],[9332718,12729487],[13448317,24710828],[9684296,28731080,32127849],[9601800,9896065,13292834],[23165233,26562002,28312686,39575197],[12314180,20740182],[],[14183086],[10627235,10768585,14165354,26387503],[19317177,20839388,24236157],[12656509],[12257903,14926077,15966413],[12073378],[10969564,11110914,11839509,14507683],[14420818,17817587],[],[12600232,13599448,16475535,38919088],[12582500,20084073,20495787,23892556],[18344441],[14929940,18326709],[],[11860591,20974325,24371094],[12000400,16419258],[12837964,16234733],[12604095,16000864,17744609],[10172105,10313455,10454805,13851574,21717316,25114085,26864769],[14192357,17589126],[17760803,21298922],[12023279,15819426],[],[17688332,19391471,22788240],[10115828,14273831,17670600,30683795],[10343017,11848780,25135680,28532449],[9697434,11204482,16161755,21242645],[],[12315238,12972901,16369670],[11947986,14616160,15344755,18012929,31026124],[9515996],[9743185],[16896524,17104694,20642813],[11367170,13482023,16878792,24380365],[10768104],[],[11840567],[9686908,24479571,27876340],[9453039,11156178,14552947,16296692],[17134256,20531025],[],[11212978,13007352,14609747,14751097,18147866,30370015],[10196030,10575362],[24804168],[9777636,16240415],[12825914,16222683],[9494938,10674568,12425252,15822021,23687763,27084532],[12407520],[11975504],[20458047,25538937],[10500069,13168243,13896838,16565012],[16478147,19874916],[16244278,18912452,19641047,22309221],[12351243,16059753],[9919253],[20401770,21400986,24939105],[16987269,20384038,22134722],[10392650,16586607,19983376],[16568875,23031654,26428423],[12740090,16136859],[22613260],[9940848,13337617,14661424,18058193,19801938,24882828],[10987867],[],[16512598,18256343,21653112,23356251,34666307],[9442272,10683839,14080608,15831292],[11639623,29100460],[10265445],[],[15930498,19327267,27193009,30589778],[11754763,12166477,15912766],[11981952,12083981,15480750,26774615],[29044183],[10209168,14796361,17464535,18193130,20861304],[10331758,14611836],[],[11566645,16647535],[],[15138690,18535459,28444351],[9609336,10021050,13417819,15120958],[11292173,14688942],[16989864],[11510368,11889700],[10358238,11325843,26118506],[11091974,18957716,22354485],[10344105,15064681,16808426,18773191,20205195],[],[11101229,12851913,16390032,20808890,27652543],[11834965],[],[14482581,17879350],[14464849],[10636064,12313503,14032833,20226790,23623559,25326698],[12654286,16051055,16333755,20209058,27596266],[10217670],[23781103,27177872],[14505460,18301607,20969781,21698376,24366550],[18117082],[17883213,20551387],[20152781,26996434],[11969902],[18643936,22040705],[13905628,18626204],[11555878,14797419,18194188],[20495110,24670589],[9644057,11998177,14379025,15394946],[12225366,15622135,30414798],[11579783,23124994,26521763],[10056288,13849351,19360973],[11499601],[19895278,31157789],[11081207,12322774,12734488,16131257],[9881789],[18778873,22175642],[18761141],[9674907,10899769,13071676,13213026,16609795,28831944],[10408643,13805412,20630047],[13057543,13722916],[9958895,11526081,27286349,30683118],[12259817,16435296,19103470],[9400179,9827827,18704864,22413374],[],[14889701,18286470],[10425098,12078379,12457711,15475148],[9927033,10926249,22940228,26336997],[11659985,19047193,22922496],[11227969,12931108],[11377287,12415567,12556917,15953686,24791402,28966881],[9752534,10131866,13149303],[12401434],[9302786,10869972,20596651,27421286,30818055],[11603708,11983040,18447361,22866219],[9633290],[9343395,19051056,22447825,24191570],[16619066],[9645115],[22284119,25680888],[22266387],[12274999,16718272,20115041,21865725,33128236],[10078164,14293221,24135293,25838432,29235201],[10811900,16562789,18019208],[31582641,34979410],[12747626,16144395,19940542,22608716],[12870216],[],[9478332,18394947,21791716],[10212068,11324621,14721390,15962957],[9780052],[11370626,23343485],[16436354],[32472127],[9422055,13637112,14048826,17445595],[10155791,12113617,13864301],[11879748,30926532,34323301],[12091517,15488286,15900000,17603139,20999908,22743653],[9741767,13138536],[13639687],[9787772,14373423],[10544638,13941407],[15270355,18667124,20417808],[11142165,22687376],[11313842,14851961,16571291],[13583410,17121529,18872213,22268982,30134724,33531493],[9596570,11299709,14317146,14696478],[9768247,13165016],[11223639,24236834,26905008],[16947030,20343799],[9876704,13273473,14795684],[12983578,22691239,26088008],[9922709,13717314],[9888529,11565968,13285298,24579163],[26848731],[9470135,20732646],[10657733,14195852,23033568,26430337],[10431831,17933404,29478615,32875384],[10643600,14040369,14452083],[12508907,29060221],[16387809,19784578,21108385,24505154,26248899],[14038059,17434828],[],[10687295,14084064],[],[11700905,23923054],[12538469],[18357207,20076537],[11717099,22377459,25774228,33639970,37036739],[9775722,14804955,18201724,18613438],[33221576],[],[11938637,21243322,24640091],[13381950,16778719,19091976],[10118051],[10031186,12963556,13427955,18013606],[12465491,15862260],[9612792,21585651,24982420],[11882360,12310008],[14954025,18492144],[10540308,11060990,13937077,15687761],[10355783,14939892,17957329,18336661],[10121914,11841244,13408430,16805199,32565467],[12391482,14142166,17538935,25404677,28801446],[9966431,11710176],[9322133,18435867],[],[11090552,12183573],[10065637,11809382,15206151,16909290,28219346],[9384331,20929542,24326311],[11653899,22653499],[11825576,15222345,15363695,18760464,26673751,30070520,31773659],[11235505,19101247,22498016],[10490720],[9465805],[24748568,28145337],[9310322,11515639,22597222],[11017574,14414343,24330174],[],[10434443,11527464],[9330629,10200574,12868748,25090897,28487666],[10016049],[21997390],[11960513,15357282,31117550],[10943565,12694249,14652075,16091018,18445138,21841907],[10542903,36861759],[10525171,18026744],[15676994],[],[10361465,12326230,13758234],[14595798],[9943071,14361929,21205582],[10780635,12212639,14177404,25225834,28622603]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 126065450 9273622 table5) upCost 5 52849161 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown5 : scan (bucketHit table5) downCost 5 39575197 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 5 9273622 22547586 downCost upCost queries table5 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459,2531545,3290980] : List ℕ).toFinset downCost.toFinset 5 3290980 9273622
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107] : List ℕ).toFinset upCost.toFinset 5 8222107 22547586
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp5
  · exact checkDown5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table6 : Array (List ℕ) := #[[17458781],[],[],[15913186,20088665],[],[],[18543070,21939839],[],[],[15313354],[],[],[],[],[24250020],[],[],[22704425,26101194],[],[],[],[],[],[],[],[],[],[],[],[16014727],[],[],[17865901],[],[],[],[],[17283801],[21256508,24653277],[],[20838114],[15358618,18026792],[],[],[17209792],[],[15700947],[],[],[17552121],[],[],[20182005],[16417984],[],[],[],[],[15835884],[],[],[17687058],[],[24343360],[],[15761875],[],[],[],[19997239],[16104204],[],[18451644,21848413],[],[],[24478297],[16526461,19923230],[],[16108067],[],[],[19341130],[],[],[17795535,21192304,22895443],[],[28639652],[],[],[],[15451958],[],[],[17003727,20400496],[],[],[],[],[27983543],[14660150],[],[],[],[],[],[16347618,19744387],[],[15929224,27191735],[],[],[],[],[],[19748250],[],[],[20508973,23905742],[],[20090579],[26535626],[],[],[18165396],[],[],[],[],[],[],[],[19434470,30696981],[15670449],[],[],[18300333],[16148987],[],[],[],[18642662],[],[],[],[15014340],[],[22461688],[],[15492878],[],[],[],[17986553],[],[23730762],[16158258],[],[],[21805579],[16257464,19654233],[],[],[],[22147908],[],[],[],[15502149],[],[],[],[],[],[],[],[22282845],[],[16716998],[],[],[14809547,18206316],[],[],[16660721],[],[],[26444200],[],[],[16060889],[],[],[],[],[],[],[],[],[25788091],[],[20222244],[],[],[],[],[17896399],[],[],[],[],[],[],[],[17552798],[15401452],[],[],[18031336],[],[],[],[18774327],[],[],[],[],[14745343,16448482],[],[22192691],[14902887,18299656],[],[],[],[],[],[],[],[],[],[],[21536582],[],[],[],[],[],[],[],[],[20744774],[],[],[19199179,22595948],[],[],[15969463],[],[]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp6 : scan (rejectedDemand queries 126065450 14609827 table6) upCost 6 47512956 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown6 : scan (bucketHit table6) downCost 6 30696981 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=6) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 6 14609827 31425802 downCost upCost queries table6 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459,2531545,3290980,5336205] : List ℕ).toFinset downCost.toFinset 6 5336205 14609827
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107,8878216] : List ℕ).toFinset upCost.toFinset 6 8878216 31425802
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp6
  · exact checkDown6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem notReach (q : ℕ) (hq : q∈queries) : ¬ FourthRep.Reach 49 q := by
  intro yes
  have qo := qBound q hq
  have large : 126065450<q := by
    have table : ∀ t∈queries, 126065450<t := by decide
    exact table q hq
  have check : Limits.checkBounds 49 6 (126065450+62122783)=true := by decide +kernel
  have yes' := (ThinIndex.iff_index 49 q).mp yes
  obtain ⟨a,ha,b,hb,size,lim,eq⟩ := (Limits.bounded 49 6 _ q check qo).mp yes'
  let x := a.image (Limits.down 49)
  let y := b.image (Limits.up 49)
  have ia : Set.InjOn (Limits.down 49) ↑a := by
    intro i hi j hj ij
    exact downUnique i (ha hi) j (ha hj) ij
  have ib : Set.InjOn (Limits.up 49) ↑b := by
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
  have init : Limits.initial 49 = 126065450 := by decide +kernel
  have total : q = 126065450+(∑ i ∈ x,i)+(∑ i ∈ y,i) := by
    simpa only [x,y,Finset.sum_image ia,Finset.sum_image ib,init] using eq
  have cases : b.card=0 ∨ b.card=1 ∨ b.card=2 ∨ b.card=3 ∨ b.card=4 ∨ b.card=5 ∨ b.card=6 := by omega
  rcases cases with z | c1 | c2 | c3 | c4 | c5 | c6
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

end SparseExchangePoints

namespace NoeLowerPoint146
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro q hq yes
  have query : q∈SparseExchangePoints.queries := List.mem_toFinset.mp hq
  have upper : q ≤ 126065450+62122783 := SparseExchangePoints.qBound q query
  exact SparseExchangePoints.notReach q query ((class65 q (by omega)).mp yes)
end NoeLowerPoint146

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := NoeLowerPoint146.answer
