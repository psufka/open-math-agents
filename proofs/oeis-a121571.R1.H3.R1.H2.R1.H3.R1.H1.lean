import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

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

end FourthRep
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

namespace OneSwapCount
open Finset FourthExchange

def candidates (k b d : ℕ) : Finset ℕ :=
  let low := (Limits.low k).filter (fun i => Limits.down k i<d)
  let high := (Limits.high k).filter (fun j => Limits.up k j<d)
  let pairs := (low ×ˢ high).filter (fun ij => Limits.down k ij.1+Limits.up k ij.2<d)
  insert b (pairs.image (fun ij => b+Limits.down k ij.1+Limits.up k ij.2))

open scoped Classical

theorem mem_candidates (k b d q : ℕ) :
    q∈candidates k b d ↔ q=b ∨
      ∃ i∈Limits.low k, ∃ j∈Limits.high k,
        Limits.down k i+Limits.up k j<d ∧ q=b+Limits.down k i+Limits.up k j := by
  constructor
  · intro member
    rcases mem_insert.mp member with same | other
    · exact Or.inl same
    · obtain ⟨⟨i,j⟩,inside,rfl⟩ := mem_image.mp other
      obtain ⟨pair,small⟩ := mem_filter.mp inside
      obtain ⟨lc,hc⟩ := mem_product.mp pair
      exact Or.inr ⟨i,(mem_filter.mp lc).1,j,(mem_filter.mp hc).1,small,rfl⟩
  · rintro (rfl | ⟨i,il,j,jh,small,rfl⟩)
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply mem_image.mpr
      refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,small⟩,rfl⟩
      · exact mem_filter.mpr ⟨il,by change Limits.down k i<d; omega⟩
      · exact mem_filter.mpr ⟨jh,by change Limits.up k j<d; omega⟩

theorem identified (k b d q : ℕ) (base : Limits.initial k=b)
    (nxt : Limits.checkBounds k 1 (b+d-1)=true) (small : q<b+d) :
    FourthRep.Reach k q ↔ q∈candidates k b d := by
  rw [ThinIndex.iff_index,Limits.bounded k 1 _ q nxt (by omega),mem_candidates]
  constructor
  · rintro ⟨a,al,h,hh,card,le,price⟩
    by_cases empty : h=∅
    · have ae : a=∅ := card_eq_zero.mp (by simpa [empty] using card)
      exact Or.inl (by simpa [empty,ae,base] using price)
    · have positive : 0<h.card := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      have single : h.card=1 := by omega
      obtain ⟨j,he⟩ := card_eq_one.mp single
      obtain ⟨i,ae⟩ := card_eq_one.mp (card.trans single)
      subst h
      subst a
      simp only [sum_singleton,base] at price
      exact Or.inr ⟨i,al (by simp),j,hh (by simp),by omega,price⟩
  · rintro (rfl | ⟨i,il,j,jh,lt,price⟩)
    · refine ⟨∅,empty_subset _,∅,empty_subset _,rfl,by simp,?_⟩
      simp [base]
    · refine ⟨{i},?_,{j},?_,by simp,by simp,?_⟩
      · simpa using il
      · simpa using jh
      · simpa [base] using price

theorem census (k b d h : ℕ) (positive : 0<d) (base : Limits.initial k=b)
    (nxt : Limits.checkBounds k 1 (b+d-1)=true) (seen : (candidates k b d).card=h) :
    ((range (b+d)).filter (fun q=>¬ FourthRep.Reach k q)).card=b+d-h := by
  classical
  have sub : candidates k b d⊆range (b+d) := by
    intro q member
    rcases (mem_candidates _ _ _ _).mp member with rfl | ⟨i,_,j,_,small,rfl⟩
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (by omega)
  have missing : (range (b+d)).filter (fun q=>¬ FourthRep.Reach k q)=range (b+d) \ candidates k b d := by
    ext q
    simp only [mem_filter,mem_range,mem_sdiff]
    by_cases small : q<b+d
    · simp only [small,true_and,identified k b d q base nxt small]
    · simp [small]
  rw [missing,card_sdiff_of_subset sub,card_range,seen]

end OneSwapCount

namespace OneSwapCount
open Finset FourthExchange
open scoped Classical

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound52 : Limits.checkBounds 52 1 181873230=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented52 : (candidates 52 174836279 7036952).card=10 := by decide +kernel

theorem first52 : ((range 181873231).filter (fun q => ¬ FourthRep.Reach 52 q)).card=181873221 :=
  census 52 174836279 7036952 10 (by decide) (by decide +kernel) bound52 represented52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound53 : Limits.checkBounds 53 1 200949713=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented53 : (candidates 53 194771073 6178641).card=9 := by decide +kernel

theorem first53 : ((range 200949714).filter (fun q => ¬ FourthRep.Reach 53 q)).card=200949705 :=
  census 53 194771073 6178641 9 (by decide) (by decide +kernel) bound53 represented53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound54 : Limits.checkBounds 54 1 221840111=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented54 : (candidates 54 216588216 5251896).card=8 := by decide +kernel

theorem first54 : ((range 221840112).filter (fun q => ¬ FourthRep.Reach 54 q)).card=221840104 :=
  census 54 216588216 5251896 8 (by decide) (by decide +kernel) bound54 represented54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound55 : Limits.checkBounds 55 1 245280151=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented55 : (candidates 55 239061468 6218684).card=9 := by decide +kernel

theorem first55 : ((range 245280152).filter (fun q => ¬ FourthRep.Reach 55 q)).card=245280143 :=
  census 55 239061468 6218684 9 (by decide) (by decide +kernel) bound55 represented55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound56 : Limits.checkBounds 56 1 269292746=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented56 : (candidates 56 263592049 5700698).card=7 := by decide +kernel

theorem first56 : ((range 269292747).filter (fun q => ¬ FourthRep.Reach 56 q)).card=269292740 :=
  census 56 263592049 5700698 7 (by decide) (by decide +kernel) bound56 represented56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound57 : Limits.checkBounds 57 1 296496045=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented57 : (candidates 57 289570547 6925499).card=8 := by decide +kernel

theorem first57 : ((range 296496046).filter (fun q => ¬ FourthRep.Reach 57 q)).card=296496038 :=
  census 57 289570547 6925499 8 (by decide) (by decide +kernel) bound57 represented57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound58 : Limits.checkBounds 58 1 331312568=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented58 : (candidates 58 316296580 15015989).card=18 := by decide +kernel

theorem first58 : ((range 331312569).filter (fun q => ¬ FourthRep.Reach 58 q)).card=331312551 :=
  census 58 316296580 15015989 18 (by decide) (by decide +kernel) bound58 represented58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bound59 : Limits.checkBounds 59 1 365561487=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def represented59 : (candidates 59 347005125 18556363).card=24 := by decide +kernel

theorem first59 : ((range 365561488).filter (fun q => ¬ FourthRep.Reach 59 q)).card=365561464 :=
  census 59 347005125 18556363 24 (by decide) (by decide +kernel) bound59 represented59

end OneSwapCount
namespace OneSwapCount
open Finset
open scoped Classical

private theorem total8 (f : ℕ → ℕ) (h0 : f 0=181873221) (h1 : f 1=200949705) (h2 : f 2=221840104) (h3 : f 3=245280143) (h4 : f 4=269292740) (h5 : f 5=296496038) (h6 : f 6=331312551) (h7 : f 7=365561464) :
    ∑ i ∈ range 8, f i=2112605966 := by
  simp only [sum_range_succ,sum_range_zero]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem count_congr (P Q : ℕ → Prop)
    [DecidablePred (fun q=>¬ P q)] [DecidablePred (fun q=>¬ Q q)] (n : ℕ)
    (ok : ∀ x, P x ↔ Q x) :
    ((range n).filter (fun q=>¬P q)).card=((range n).filter (fun q=>¬Q q)).card := by
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,ok]

set_option maxRecDepth 5000 in
theorem total : OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1.H1
  intro cutoff attainable first
  have agree (k x : ℕ) : attainable k x ↔ FourthRep.Reach k x := by
    constructor
    · rintro ⟨s,sub,hk,hx⟩
      exact ⟨s,fun _ t=>mem_filter.mpr (mem_filter.mp (sub t)),hk,hx⟩
    · rintro ⟨s,sub,hk,hx⟩
      exact ⟨s,fun _ t=>mem_filter.mpr (mem_filter.mp (sub t)),hk,hx⟩
  let f (i : ℕ) := ((range (cutoff i)).filter (fun q => ¬FourthRep.Reach (52+i) q)).card
  have paired (i : ℕ) : first i=f i :=
    count_congr (attainable (52+i)) (FourthRep.Reach (52+i)) (cutoff i) (agree (52+i))
  calc
    _ = ∑ i ∈ range 8, f i := sum_congr rfl (fun i _ => paired i)
    _ = _ := total8 f first52 first53 first54 first55 first56 first57 first58 first59
end OneSwapCount

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H3_R1.H1 := OneSwapCount.total
