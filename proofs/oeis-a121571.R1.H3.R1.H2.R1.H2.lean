import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise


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

private def smallPrimeFlag (n : ℕ) : Bool :=
  decide (7 ≤ n) && (List.range 19).all (fun j => decide (n=j+2 ∨ n%(j+2)≠0))

private theorem flag_ok {n : ℕ} (hn : n<402) : smallPrimeFlag n=true ↔ 7≤n ∧ n.Prime := by
  simp only [smallPrimeFlag,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨big,checked⟩
    refine ⟨big,?_⟩
    by_contra composite
    have prime := Nat.minFac_prime (show n≠1 by omega)
    have two := prime.two_le
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) composite
    have bound : n.minFac ≤ 20 := by
      by_contra! high
      have large := Nat.pow_le_pow_left (show 21≤n.minFac by omega) 2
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

private def scanPrimeFourth : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => let a := scanPrimeFourth n; if smallPrimeFlag n then (a.1+1,a.2+n^4) else a

private theorem scan_ok (n : ℕ) (hn : n ≤ 402) :
    scanPrimeFourth n = ((primes n).card,∑ p ∈ primes n,p^4) := by
  induction n with
  | zero => simp [scanPrimeFourth,primes]
  | succ n ih =>
    rw [scanPrimeFourth,ih (by omega)]
    have out : n ∉ primes n := by simp [primes]
    have step : primes (n+1) = if 7≤n ∧ n.Prime then insert n (primes n) else primes n := by
      simp only [primes,range_add_one,filter_insert]
    rw [step]
    by_cases ok : 7≤n ∧ n.Prime
    · have flag := (flag_ok (show n<402 by omega)).2 ok
      simp [ok,flag,out,Nat.add_comm]
    · have flag : smallPrimeFlag n=false := by
        cases k : smallPrimeFlag n with
        | false => rfl
        | true => exact False.elim (ok ((flag_ok (by omega)).1 k))
      simp [ok,flag]

private theorem scanned {n k v : ℕ} (hh : n≤402) (val : scanPrimeFourth n=(k,v)) :
    (primes n).card=k ∧ (∑ p ∈ primes n,p^4)=v := by
  rw [scan_ok n hh] at val
  exact ⟨congrArg Prod.fst val,congrArg Prod.snd val⟩

set_option maxRecDepth 5000 in
private theorem cut402 : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 :=
  scanned (by decide) (by decide +kernel)
set_option maxRecDepth 5000 in
theorem first64 : (primes 336).card=64 ∧ (∑ p ∈ primes 336,p^4)=133218632704 :=
  scanned (by decide) (by decide +kernel)
set_option maxRecDepth 5000 in
theorem first67 : (primes 352).card=67 ∧ (∑ p ∈ primes 352,p^4)=175450361347 :=
  scanned (by decide) (by decide +kernel)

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
  · exact cut402.1
  · exact cut402.2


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
namespace FourthRep
open Finset
private theorem cutoff_minimum {c x n h v : ℕ}
    (size : (primes n).card = h) (total : (∑ p ∈ primes n,p^4) = v)
    (hc : h ≤ c) (witness : Reach c x) : v ≤ 240*x+c := by
  obtain ⟨s,hs,sc,ss⟩ := witness
  have low : ∀ a ∈ primes n, a^4 ≤ n^4 := by
    intro a ha
    exact Nat.pow_le_pow_left (by have := mem_range.mp (mem_filter.mp ha).1; omega) 4
  have high : ∀ a ∈ s\primes n, n^4 ≤ a^4 := by
    intro a ha
    obtain ⟨ins,outer⟩ := mem_sdiff.mp ha
    have ok := (mem_filter.mp (hs ins)).2
    have bound : n ≤ a := by
      by_contra h
      exact outer (mem_filter.mpr ⟨mem_range.mpr (by omega),ok⟩)
    exact Nat.pow_le_pow_left bound 4
  have minimum := minimum_sum (primes n) s (fun p => p^4) (n^4) low high (by omega)
  rw [total,sum_weights hs,ss,sc] at minimum
  exact minimum

def pureWidth (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
open scoped Classical

private theorem cutoff_lt (i : ℕ) (hi : i<13) : pureWidth i ≤ 887161744 := by
  have t : ∀ j∈range 13, pureWidth j ≤ 887161744 := by decide +kernel
  exact t _ (mem_range.mpr hi)

private theorem reject_other {i c x : ℕ} (large : 66+i ≤ c) (small : c ≤ 75)
    (on : Reach c x) : pureWidth i ≤ x := by
  by_cases z : i=0
  · subst i
    have t := cutoff_minimum first64.1 first64.2 (by omega) on
    change 285062583 ≤ x
    omega
  · have ix : i<10 := by omega
    have tab : ∀ j∈range 10, pureWidth j ≤ 686591391 := by decide +kernel
    have wi := tab i (mem_range.mpr ix)
    have t := cutoff_minimum first67.1 first67.2 (by omega) on
    omega

theorem pure_left {i q : ℕ} (hi : i<13) (hq : q<pureWidth i) :
    BRep (240*q+(68+i)) ↔ Reach (52+i) q := by
  have w := cutoff_lt i hi
  have b : 240*q+(68+i)≤B := by change _≤340250525752; omega
  rw [rep_iff b]
  constructor
  · rintro ⟨e,he,c,hc,x,hx,eq,on⟩
    have alternatives : (c=52+i ∧ x=q) ∨ (66+i≤c ∧ x≤q) := by
      simp only [offsets,mem_insert,mem_singleton] at he
      rcases he with h|h|h|h|h|h|h|h <;> omega
    rcases alternatives with ⟨cc,xx⟩ | ⟨heavy,sm⟩
    · simpa [cc,xx] using on
    · have no := reject_other heavy hc on
      omega
  · intro on
    exact ⟨16,by decide,52+i,by omega,q,by change q≤1417710523; omega,by omega,on⟩

theorem pure_right {i q : ℕ} (hi : i<13) (hq : q<pureWidth i+2) :
    BRep (240*q+(213+i)) ↔ 2≤q ∧ Reach (52+i) (q-2) := by
  have w := cutoff_lt i hi
  have b : 240*q+(213+i)≤B := by change _≤340250525752; omega
  rw [rep_iff b]
  constructor
  · rintro ⟨e,he,c,hc,x,hx,eq,on⟩
    have alternatives : (c=52+i ∧ x+2=q) ∨ (66+i≤c ∧ x+2≤q) := by
      simp only [offsets,mem_insert,mem_singleton] at he
      rcases he with h|h|h|h|h|h|h|h <;> omega
    rcases alternatives with ⟨cc,xx⟩ | ⟨heavy,sm⟩
    · refine ⟨by omega,?_⟩
      have same : q-2=x := by omega
      simpa [cc,same] using on
    · have no := reject_other heavy hc on
      omega
  · rintro ⟨big,on⟩
    exact ⟨641,by decide,52+i,by omega,q-2,by change q-2≤1417710523; omega,by omega,on⟩

end FourthRep

namespace PurePublicPairs
open Finset
open scoped Classical
private theorem shift_two (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((range (n+2)).filter (fun q => ¬ (2 ≤ q ∧ P (q-2)))).card =
      2+((range n).filter (fun q => ¬ P q)).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Nat.add_comm n 2, Finset.sum_range_add]
  simp
  have same : (range 2).filter (fun x => 2≤x → ¬ P (x-2)) = range 2 := by
    ext x
    simp only [mem_filter,mem_range]
    constructor
    · exact And.left
    · intro h
      exact ⟨h,fun other => False.elim (by omega)⟩
  rw [same,card_range]

private theorem paired (n : ℕ) (P Q A : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred A]
    (first : ∀ q<n, P q ↔ A q) (second : ∀ q<n+2, Q q ↔ 2≤q ∧ A (q-2)) :
    ((range n).filter (fun q => ¬ P q)).card = ((range n).filter (fun q => ¬ A q)).card ∧
    ((range (n+2)).filter (fun q => ¬ Q q)).card = 2+((range n).filter (fun q => ¬ A q)).card := by
  constructor
  · apply congrArg Finset.card
    ext q
    simp only [mem_filter,mem_range]
    by_cases h : q<n
    · simp only [h,true_and,first q h]
    · simp [h]
  · refine Eq.trans ?_ (shift_two A n)
    apply congrArg Finset.card
    ext q
    simp only [mem_filter,mem_range]
    by_cases h : q<n+2
    · simp only [h,true_and,second q h]
    · simp [h]

set_option maxRecDepth 5000 in
theorem exactPairs : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H2
  intro width attainable missed i hi
  have agree (k x : ℕ) : attainable k x ↔ FourthRep.Reach k x := by
    constructor
    · rintro ⟨s,sub,hk,hx⟩
      exact ⟨s,fun _ t => mem_filter.mpr (mem_filter.mp (sub t)),hk,hx⟩
    · rintro ⟨s,sub,hk,hx⟩
      exact ⟨s,fun _ t => mem_filter.mpr (mem_filter.mp (sub t)),hk,hx⟩
  have left (q : ℕ) (hq : q<width i) : OMA.S_oeis_a121571.Rep (240*q+(68+i)) ↔ attainable (52+i) q :=
    (FourthRep.pure_left hi hq).trans (agree (52+i) q).symm
  have right (q : ℕ) (hq : q<width i+2) : OMA.S_oeis_a121571.Rep (240*q+(213+i)) ↔ 2≤q ∧ attainable (52+i) (q-2) :=
    (FourthRep.pure_right hi hq).trans (and_congr_right (fun _ => (agree (52+i) (q-2)).symm))
  exact paired (width i) (fun q => OMA.S_oeis_a121571.Rep (240*q+(68+i)))
    (fun q => OMA.S_oeis_a121571.Rep (240*q+(213+i))) (attainable (52+i)) left right
end PurePublicPairs

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H2 := PurePublicPairs.exactPairs
