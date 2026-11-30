import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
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
namespace NoeMixedDirect
open Finset FourthRep
open scoped Classical

private theorem residues {k e q u r : ℕ} (eq : 240*u+k+e=240*q+r) :
    (k+e)%240=r%240 := by
  have same := congrArg (fun a : ℕ => a%240) eq
  simpa only [Nat.add_assoc, Nat.mul_add_mod] using same

private theorem choices {k e r : ℕ} (hk : k≤75) (hr : 81≤r) (hs : r≤89) (he : e∈offsets) :
    ((k+e)%240=r%240 → e=16 ∨ e=81) ∧
    ((k+e)%240=(r+145)%240 → e=641 ∨ e=706) := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> intro h <;> omega

theorem translate (r q : ℕ) (hr : 81≤r) (hs : r≤89) (top : 240*q+(r+145)≤B) :
    BRep (240*q+(r+145)) ↔ 2≤q ∧ BRep (240*(q-2)+r) := by
  have before : 240*(q-2)+r≤B := by omega
  constructor
  · intro rep
    obtain ⟨e,he,k,hk,u,hu,eq,found⟩ := (rep_iff top).mp rep
    rcases (choices hk hr hs he).2 (residues eq) with rfl|rfl
    · exact ⟨by omega, (rep_iff before).mpr ⟨16,by decide,k,hk,u,hu,by omega,found⟩⟩
    · exact ⟨by omega, (rep_iff before).mpr ⟨81,by decide,k,hk,u,hu,by omega,found⟩⟩
  · rintro ⟨two,rep⟩
    obtain ⟨e,he,k,hk,u,hu,eq,found⟩ := (rep_iff before).mp rep
    rcases (choices hk hr hs he).1 (residues eq) with rfl|rfl
    · exact (rep_iff top).mpr ⟨641,by decide,k,hk,u,hu,by omega,found⟩
    · exact (rep_iff top).mpr ⟨706,by decide,k,hk,u,hu,by omega,found⟩

noncomputable def cut (r n : ℕ) :=
  ((range n).filter (fun q => ¬ BRep (240*q+r))).card
noncomputable def row (r : ℕ) :=
  ((range (B/240+1)).filter (fun q => 240*q+r≤B ∧ 0<240*q+r ∧ ¬ BRep (240*q+r))).card

theorem whole (r : ℕ) (pos : 0<r) (small : r≤B) :
    row r=cut r ((B-r)/240+1) := by
  unfold row cut
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨_,bound,_,missing⟩
    exact ⟨by omega,missing⟩
  · rintro ⟨qlt,missing⟩
    exact ⟨by omega,by omega,by omega,missing⟩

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


theorem shifted (r n : ℕ) (lo : 81≤r) (hi : r≤89) (cap : 240*(n+1)+(r+145)≤B) :
    cut (r+145) (n+2)=2+cut r n := by
  unfold cut
  calc
    _ = ((range (n+2)).filter (fun q => ¬ (2≤q ∧ BRep (240*(q-2)+r)))).card := by
      apply congrArg Finset.card
      ext q
      simp only [mem_filter,mem_range]
      by_cases h : q<n+2
      · rw [translate r q lo hi (by omega)]
      · simp [h]
    _ = _ := shift_two (fun q => BRep (240*q+r)) n

theorem covered_next (r n : ℕ) (found : BRep (240*n+r)) : cut r (n+1)=cut r n := by
  unfold cut
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
  simp [found]

end NoeMixedDirect

namespace NoeMixedDirect
open Finset FourthRep
open scoped Classical

private def primeFlag (n : ℕ) := decide (2≤n ∧ n<784) &&
  (List.range 26).all (fun j => decide (n=j+2 ∨ n%(j+2)≠0))

private theorem prime_of_flag {n : ℕ} (h : primeFlag n=true) : n.Prime := by
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  by_contra composite
  have prime := Nat.minFac_prime (show n≠1 by omega)
  have two := prime.two_le
  have sq := Nat.minFac_sq_le_self (show 0<n by omega) composite
  have bound : n.minFac≤27 := by
    by_contra! high
    have large := Nat.pow_le_pow_left (show 28≤n.minFac by omega) 2
    omega
  have trial := h.2 (n.minFac-2) (by omega)
  rw [show n.minFac-2+2=n.minFac by omega] at trial
  rcases trial with same | nondiv
  · exact composite (same.symm ▸ prime)
  · exact nondiv (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def cert (m : ℕ) (ps : List ℕ) : Bool :=
  ps.all primeFlag && decide (m=∑ p ∈ ps.toFinset, p^4)

private theorem from_certificate (m : ℕ) (ps : List ℕ) (h : cert m ps=true) : BRep m := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨ps.toFinset,?_,h.2⟩
  intro p hp
  exact prime_of_flag (List.all_eq_true.mp h.1 p (List.mem_toFinset.mp hp))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge81_1417710523 : BRep (240*1417710523+81) :=
  from_certificate _ [2,7,13,23,29,31,43,53,61,67,73,79,83,89,97,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge81_1417710522 : BRep (240*1417710522+81) :=
  from_certificate _ [2,11,17,23,29,37,43,47,61,67,71,73,83,89,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge82_1417710523 : BRep (240*1417710523+82) :=
  from_certificate _ [2,7,11,23,31,37,41,43,53,61,67,71,73,83,89,97,101,103,107,113,127,131,137,139,149,151,157,163,167,173,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge82_1417710522 : BRep (240*1417710522+82) :=
  from_certificate _ [2,11,19,29,37,41,43,47,53,61,67,73,79,83,89,97,101,107,109,113,127,131,137,139,149,151,157,163,167,173,179,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge83_1417710523 : BRep (240*1417710523+83) :=
  from_certificate _ [2,7,11,13,17,23,31,37,43,47,53,59,61,67,79,83,89,97,101,103,109,113,127,131,137,139,149,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,367,373,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge83_1417710522 : BRep (240*1417710522+83) :=
  from_certificate _ [2,7,13,23,29,31,41,43,47,53,59,61,67,71,79,89,97,101,103,107,109,113,127,131,137,139,149,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,367,373,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge84_1417710523 : BRep (240*1417710523+84) :=
  from_certificate _ [2,7,11,17,19,23,29,31,37,41,43,59,61,67,71,79,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge84_1417710522 : BRep (240*1417710522+84) :=
  from_certificate _ [2,7,13,17,19,23,29,31,37,41,43,53,59,61,71,73,83,89,97,101,103,107,109,113,127,137,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge85_1417710523 : BRep (240*1417710523+85) :=
  from_certificate _ [2,11,17,19,23,29,31,37,41,43,47,53,61,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,229,233,239,241,251,257,263,269,271,281,283,293,307,311,313,317,331,337,347,349,353,359,367,383,389,397,401,409] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge85_1417710522 : BRep (240*1417710522+85) :=
  from_certificate _ [2,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,107,109,127,131,139,149,151,157,163,167,173,179,181,193,197,199,211,223,227,229,233,239,241,257,263,269,277,281,283,293,307,311,313,317,331,337,347,349,353,367,373,383,389,397,401,409] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge86_1417710523 : BRep (240*1417710523+86) :=
  from_certificate _ [2,7,11,13,17,19,23,31,37,43,47,53,59,61,67,71,73,79,83,89,97,101,103,109,113,127,131,137,139,149,151,157,163,167,173,179,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,307,311,313,317,337,347,349,353,359,367,373,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge86_1417710522 : BRep (240*1417710522+86) :=
  from_certificate _ [2,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,97,101,107,109,113,127,131,137,139,149,151,157,167,179,181,191,193,197,199,211,223,227,229,233,239,241,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,353,359,367,373,379,383,389,397,401] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge87_1417710523 : BRep (240*1417710523+87) :=
  from_certificate _ [3,7,107,157,277,353,751] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge87_1417710522 : BRep (240*1417710522+87) :=
  from_certificate _ [3,29,277,283,439,541,673] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge88_1417710523 : BRep (240*1417710523+88) :=
  from_certificate _ [3,7,23,101,131,431,619,631] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge88_1417710522 : BRep (240*1417710522+88) :=
  from_certificate _ [3,7,29,41,179,521,587,619] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge88_1417710521 : BRep (240*1417710521+88) :=
  from_certificate _ [3,7,17,97,383,499,523,653] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge89_1417710523 : BRep (240*1417710523+89) :=
  from_certificate _ [3,7,11,19,67,103,281,599,673] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge89_1417710522 : BRep (240*1417710522+89) :=
  from_certificate _ [3,7,11,41,229,239,443,569,661] (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem edge89_1417710521 : BRep (240*1417710521+89) :=
  from_certificate _ [3,7,11,23,281,313,331,461,719] (by decide +kernel)
end NoeMixedDirect

namespace NoeMixedDirect
open Finset FourthRep
open scoped Classical

private theorem trim81 : cut 81 1417710524=cut 81 1417710522 := by
  calc
    _ = cut 81 1417710523 := covered_next 81 1417710523 edge81_1417710523
    _ = cut 81 1417710522 := covered_next 81 1417710522 edge81_1417710522

private theorem pair81 : row 226=row 81+2 :=
  calc
    _ = cut (81+145) (1417710522+2) := whole 226 (by decide) (by decide)
    _ = 2+cut 81 1417710522 := shifted 81 1417710522 (by decide) (by decide) (by decide)
    _ = cut 81 1417710522+2 := Nat.add_comm _ _
    _ = cut 81 1417710524+2 := congrArg (·+2) trim81.symm
    _ = row 81+2 := congrArg (·+2) (whole 81 (by decide) (by decide)).symm

private theorem trim82 : cut 82 1417710524=cut 82 1417710522 := by
  calc
    _ = cut 82 1417710523 := covered_next 82 1417710523 edge82_1417710523
    _ = cut 82 1417710522 := covered_next 82 1417710522 edge82_1417710522

private theorem pair82 : row 227=row 82+2 :=
  calc
    _ = cut (82+145) (1417710522+2) := whole 227 (by decide) (by decide)
    _ = 2+cut 82 1417710522 := shifted 82 1417710522 (by decide) (by decide) (by decide)
    _ = cut 82 1417710522+2 := Nat.add_comm _ _
    _ = cut 82 1417710524+2 := congrArg (·+2) trim82.symm
    _ = row 82+2 := congrArg (·+2) (whole 82 (by decide) (by decide)).symm

private theorem trim83 : cut 83 1417710524=cut 83 1417710522 := by
  calc
    _ = cut 83 1417710523 := covered_next 83 1417710523 edge83_1417710523
    _ = cut 83 1417710522 := covered_next 83 1417710522 edge83_1417710522

private theorem pair83 : row 228=row 83+2 :=
  calc
    _ = cut (83+145) (1417710522+2) := whole 228 (by decide) (by decide)
    _ = 2+cut 83 1417710522 := shifted 83 1417710522 (by decide) (by decide) (by decide)
    _ = cut 83 1417710522+2 := Nat.add_comm _ _
    _ = cut 83 1417710524+2 := congrArg (·+2) trim83.symm
    _ = row 83+2 := congrArg (·+2) (whole 83 (by decide) (by decide)).symm

private theorem trim84 : cut 84 1417710524=cut 84 1417710522 := by
  calc
    _ = cut 84 1417710523 := covered_next 84 1417710523 edge84_1417710523
    _ = cut 84 1417710522 := covered_next 84 1417710522 edge84_1417710522

private theorem pair84 : row 229=row 84+2 :=
  calc
    _ = cut (84+145) (1417710522+2) := whole 229 (by decide) (by decide)
    _ = 2+cut 84 1417710522 := shifted 84 1417710522 (by decide) (by decide) (by decide)
    _ = cut 84 1417710522+2 := Nat.add_comm _ _
    _ = cut 84 1417710524+2 := congrArg (·+2) trim84.symm
    _ = row 84+2 := congrArg (·+2) (whole 84 (by decide) (by decide)).symm

private theorem trim85 : cut 85 1417710524=cut 85 1417710522 := by
  calc
    _ = cut 85 1417710523 := covered_next 85 1417710523 edge85_1417710523
    _ = cut 85 1417710522 := covered_next 85 1417710522 edge85_1417710522

private theorem pair85 : row 230=row 85+2 :=
  calc
    _ = cut (85+145) (1417710522+2) := whole 230 (by decide) (by decide)
    _ = 2+cut 85 1417710522 := shifted 85 1417710522 (by decide) (by decide) (by decide)
    _ = cut 85 1417710522+2 := Nat.add_comm _ _
    _ = cut 85 1417710524+2 := congrArg (·+2) trim85.symm
    _ = row 85+2 := congrArg (·+2) (whole 85 (by decide) (by decide)).symm

private theorem trim86 : cut 86 1417710524=cut 86 1417710522 := by
  calc
    _ = cut 86 1417710523 := covered_next 86 1417710523 edge86_1417710523
    _ = cut 86 1417710522 := covered_next 86 1417710522 edge86_1417710522

private theorem pair86 : row 231=row 86+2 :=
  calc
    _ = cut (86+145) (1417710522+2) := whole 231 (by decide) (by decide)
    _ = 2+cut 86 1417710522 := shifted 86 1417710522 (by decide) (by decide) (by decide)
    _ = cut 86 1417710522+2 := Nat.add_comm _ _
    _ = cut 86 1417710524+2 := congrArg (·+2) trim86.symm
    _ = row 86+2 := congrArg (·+2) (whole 86 (by decide) (by decide)).symm

private theorem trim87 : cut 87 1417710524=cut 87 1417710522 := by
  calc
    _ = cut 87 1417710523 := covered_next 87 1417710523 edge87_1417710523
    _ = cut 87 1417710522 := covered_next 87 1417710522 edge87_1417710522

private theorem pair87 : row 232=row 87+2 :=
  calc
    _ = cut (87+145) (1417710522+2) := whole 232 (by decide) (by decide)
    _ = 2+cut 87 1417710522 := shifted 87 1417710522 (by decide) (by decide) (by decide)
    _ = cut 87 1417710522+2 := Nat.add_comm _ _
    _ = cut 87 1417710524+2 := congrArg (·+2) trim87.symm
    _ = row 87+2 := congrArg (·+2) (whole 87 (by decide) (by decide)).symm

private theorem trim88 : cut 88 1417710524=cut 88 1417710521 := by
  calc
    _ = cut 88 1417710523 := covered_next 88 1417710523 edge88_1417710523
    _ = cut 88 1417710522 := covered_next 88 1417710522 edge88_1417710522
    _ = cut 88 1417710521 := covered_next 88 1417710521 edge88_1417710521

private theorem pair88 : row 233=row 88+2 :=
  calc
    _ = cut (88+145) (1417710521+2) := whole 233 (by decide) (by decide)
    _ = 2+cut 88 1417710521 := shifted 88 1417710521 (by decide) (by decide) (by decide)
    _ = cut 88 1417710521+2 := Nat.add_comm _ _
    _ = cut 88 1417710524+2 := congrArg (·+2) trim88.symm
    _ = row 88+2 := congrArg (·+2) (whole 88 (by decide) (by decide)).symm

private theorem trim89 : cut 89 1417710524=cut 89 1417710521 := by
  calc
    _ = cut 89 1417710523 := covered_next 89 1417710523 edge89_1417710523
    _ = cut 89 1417710522 := covered_next 89 1417710522 edge89_1417710522
    _ = cut 89 1417710521 := covered_next 89 1417710521 edge89_1417710521

private theorem pair89 : row 234=row 89+2 :=
  calc
    _ = cut (89+145) (1417710521+2) := whole 234 (by decide) (by decide)
    _ = 2+cut 89 1417710521 := shifted 89 1417710521 (by decide) (by decide) (by decide)
    _ = cut 89 1417710521+2 := Nat.add_comm _ _
    _ = cut 89 1417710524+2 := congrArg (·+2) trim89.symm
    _ = row 89+2 := congrArg (·+2) (whole 89 (by decide) (by decide)).symm

theorem paired : ∀ r : ℕ, 81≤r → r≤89 → row (r+145)=row r+2 := by
  intro r lo hi
  interval_cases r
  · exact pair81
  · exact pair82
  · exact pair83
  · exact pair84
  · exact pair85
  · exact pair86
  · exact pair87
  · exact pair88
  · exact pair89
end NoeMixedDirect

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H1 := NoeMixedDirect.paired
