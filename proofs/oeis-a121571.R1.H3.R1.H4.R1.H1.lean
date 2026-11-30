import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1

import Mathlib.Data.Nat.Bitwise

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Data.Finset.Card

import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic

import Mathlib.Tactic.Eval

namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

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

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount
namespace FourthQuotientCount.DAG
open Finset

structure Band where
  n : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def empty : Band := ⟨0,0,1,0⟩

def Good (w : ℕ → ℕ) (b : Band) : Prop :=
  ∀ q, b.lo ≤ q → q ≤ b.hi → Reach w (range b.n) b.k q

theorem empty_good (w : ℕ → ℕ) : Good w empty := by
  intro q lhs rhs
  change 1 ≤ q at lhs
  change q ≤ 0 at rhs
  omega

def flip (w : ℕ → ℕ) (b : Band) : Band :=
  let total := ∑ i ∈ range b.n, w i
  if b.lo ≤ b.hi ∧ b.hi ≤ total then ⟨b.n,b.n-b.k,total-b.hi,total-b.lo⟩ else empty

theorem flip_good {w : ℕ → ℕ} {b : Band} (h : Good w b) : Good w (flip w b) := by
  dsimp only [flip]
  split
  · rename_i ok
    intro q hq htop
    let total := ∑ i ∈ range b.n, w i
    change total-b.hi ≤ q at hq
    change q ≤ total-b.lo at htop
    change b.lo ≤ b.hi ∧ b.hi ≤ total at ok
    obtain ⟨s,sub,card,wt⟩ := h (total-q) (by omega) (by omega)
    have hs := Finset.sum_sdiff (f := w) sub
    change (∑ i ∈ range b.n \ s, w i) + (∑ i ∈ s, w i) = total at hs
    refine ⟨range b.n \ s, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub,Finset.card_range,card]
    · omega
  · exact empty_good w

theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG
open Finset

private def extras : List (ℕ × Finset ℕ) :=
  [(0,∅),(16,{2}),(81,{3}),(97,{2,3}),(625,{5}),(641,{2,5}),(706,{3,5}),(722,{2,3,5})]

def allowed (e : ℕ) := e ∈ extras.map Prod.fst

instance (e : ℕ) : Decidable (allowed e) := inferInstanceAs (Decidable (e ∈ extras.map Prod.fst))

def Supported (C m : ℕ) := ∃ s ⊆ C.primesLE, m = ∑ p ∈ s, p^4

theorem add_early {C k q e : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ C) (wt : (∑ p ∈ S,p^4) = 240*q+k)
    (choice : allowed e) (smallEnough : 5 ≤ C) : Supported C (240*q+k+e) := by
  obtain ⟨⟨x,T⟩,member,eq⟩ := List.mem_map.mp choice
  change x=e at eq
  subst x
  have allok : extras.all (fun z => decide (z.2 ⊆ ({2,3,5} : Finset ℕ) ∧ (∑ p ∈ z.2,p^4) = z.1)) = true := by decide
  obtain ⟨sub,sm⟩ := of_decide_eq_true (List.all_eq_true.mp allok (e,T) member)
  have smallPr : ({2,3,5} : Finset ℕ) ⊆ (5 : ℕ).primesLE := by decide
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun p hp ht => by
    have lower := (pr p hp).2.1
    have upper := Nat.le_of_mem_primesLE (smallPr (sub ht))
    omega
  refine ⟨S ∪ T, Finset.union_subset ?_ (sub.trans (smallPr.trans (Nat.primesLE_mono smallEnough))), ?_⟩
  · exact fun p hp => Nat.mem_primesLE.mpr ⟨(pr p hp).2.2,(pr p hp).1⟩
  · rw [Finset.sum_union dis,wt,sm]

theorem indexed_sum {primes w : ℕ → ℕ} {N C n k q e : ℕ} (hn : n ≤ N)
    (pr : ∀ i < N, (primes i).Prime ∧ 7 ≤ primes i ∧ primes i ≤ C ∧ (primes i)^4 = 240*w i+1)
    (inj : ∀ i < N, ∀ j < N, primes i = primes j → i = j)
    (h : Reach w (range n) k q) (choice : allowed e) (smallEnough : 5 ≤ C) : Supported C (240*q+k+e) := by
  obtain ⟨s,hs,card,sum⟩ := h
  have lim (i : ℕ) (hi : i ∈ s) : i < N := (Finset.mem_range.mp (hs hi)).trans_le hn
  apply add_early (S := s.image primes) _ _ choice smallEnough
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(pr i (lim i hi)).1,(pr i (lim i hi)).2.1,(pr i (lim i hi)).2.2.1⟩
  · rw [Finset.sum_image (fun i hi j hj eq => inj i (lim i hi) j (lim j hj) eq)]
    calc
      _ = ∑ i ∈ s, (240*w i+1) := Finset.sum_congr rfl (fun i hi => (pr i (lim i hi)).2.2.2)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum,sum]; simp [card]

abbrev Segment := ℕ × ℕ

def intervalCheck : List Segment → ℕ → ℕ → Bool
  | [], lo, hi => decide (hi < lo)
  | (a,b)::tail, lo, hi => decide (hi<lo) || (decide (a≤lo) && intervalCheck tail (max lo (b+1)) hi)

theorem intervalCheck_sound {F : ℕ → Prop} {segments : List Segment}
    (ok : ∀ I ∈ segments, ∀ q, I.1 ≤ q → q ≤ I.2 → F q) {lo hi : ℕ}
    (check : intervalCheck segments lo hi = true) : ∀ q, lo ≤ q → q ≤ hi → F q := by
  intro q left right
  induction segments generalizing lo with
  | nil => simp [intervalCheck] at check; omega
  | cons s tail ih =>
    obtain ⟨a,b⟩ := s
    have good : ¬ hi < lo := by omega
    simp only [intervalCheck,decide_eq_false good,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at check
    by_cases inside : q ≤ b
    · exact ok (a,b) List.mem_cons_self q (check.1.trans left) inside
    · apply ih (fun I hI => ok I (List.mem_cons_of_mem _ hI)) check.2
      omega

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG.Audit.Data
open Finset

def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240

end FourthQuotientCount.DAG.Audit.Data

namespace FourthQuotientCount.DAG.Audit.Broad
open Finset Data
abbrev Ranges := List (ℕ × ℕ)
abbrev Row := List Ranges

def Valid (w : ℕ → ℕ) (n k : ℕ) (I : ℕ × ℕ) : Prop :=
  Good w ⟨n,k,I.1,I.2⟩

def RowGood (w : ℕ → ℕ) (n : ℕ) (row : Row) : Prop :=
  ∀ k, ∀ I ∈ row[k]?.getD [], Valid w n k I

def insertRange (out : Ranges) (I : ℕ × ℕ) : Ranges :=
  match out with
  | [] => [I]
  | J :: tail =>
    if I.1 ≤ I.2 ∧ J.1 ≤ J.2 ∧ I.1 ≤ J.2+1 ∧ J.1 ≤ I.2+1 then
      (min I.1 J.1,max I.2 J.2) :: tail
    else I :: J :: tail

theorem insertRange_good {w : ℕ → ℕ} {n k : ℕ} {out : Ranges} {I : ℕ × ℕ}
    (old : ∀ J ∈ out, Valid w n k J) (newRange : Valid w n k I) :
    ∀ J ∈ insertRange out I, Valid w n k J := by
  cases out with
  | nil => simpa [insertRange] using newRange
  | cons J tail =>
    simp only [insertRange]
    split
    · rename_i touch
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · have head := old J List.mem_cons_self
        intro q h₁ h₂
        change min I.1 J.1 ≤ q at h₁
        change q ≤ max I.2 J.2 at h₂
        by_cases hi : I.1 ≤ q ∧ q ≤ I.2
        · exact newRange q hi.1 hi.2
        · exact head q (by change J.1 ≤ q; omega) (by change q ≤ J.2; omega)
      · exact old b (List.mem_cons_of_mem _ h)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact newRange
      · exact old b h

def orderedInsert (first : Segment → Segment → Bool) (v : Segment) : Ranges → Ranges
  | [] => [v]
  | x :: xs => if first v x then v :: x :: xs else x :: orderedInsert first v xs

def ordered (first : Segment → Segment → Bool) (xs : Ranges) : Ranges :=
  xs.foldr (orderedInsert first) []

theorem mem_orderedInsert (f : Segment → Segment → Bool) (v I : Segment) (xs : Ranges) :
    I ∈ orderedInsert f v xs ↔ I = v ∨ I ∈ xs := by
  induction xs with
  | nil => simp [orderedInsert]
  | cons x xs ih =>
    by_cases h : f v x <;> simp [orderedInsert,h,ih,or_left_comm]

theorem mem_ordered (f : Segment → Segment → Bool) (I : Segment) (xs : Ranges) :
    I ∈ ordered f xs ↔ I ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [ordered,List.foldr_cons,mem_orderedInsert,List.mem_cons] using
      (or_congr_right (a := I=x) ih)

def selectRanges (inbox : Ranges) : Ranges :=
  let sorted := ordered (fun a b => a.1 ≤ b.1) inbox
  let united := sorted.foldl insertRange []
  (ordered (fun a b => b.2-b.1 ≤ a.2-a.1) united).take 2

theorem selectRanges_good {w : ℕ → ℕ} {n k : ℕ} {inbox : Ranges}
    (old : ∀ I ∈ inbox, Valid w n k I) :
    ∀ I ∈ selectRanges inbox, Valid w n k I := by
  have fold (items acc : Ranges) (ha : ∀ I ∈ acc, Valid w n k I)
      (hi : ∀ I ∈ items, Valid w n k I) :
      ∀ I ∈ items.foldl insertRange acc, Valid w n k I := by
    induction items generalizing acc with
    | nil => exact ha
    | cons I rest ih =>
      exact ih _ (insertRange_good ha (hi _ List.mem_cons_self))
        (fun J h => hi J (List.mem_cons_of_mem _ h))
  intro I hI
  apply fold (ordered (fun a b => a.1 ≤ b.1) inbox) [] (by simp)
    (fun J h => old J ((mem_ordered _ _ _).mp h)) I
  exact (mem_ordered _ _ _).mp (List.mem_of_mem_take hI)

def beginnings (w : ℕ → ℕ) : List Band :=
  let a : Band := ⟨51,11,1796974,8465346⟩
  let b : Band := ⟨72,8,15976560,220000000⟩
  [a,flip w a,b,flip w b]

def added (starts : List Band) (n k : ℕ) : Ranges :=
  (starts.filter (fun b => b.n=n ∧ b.k=k)).map (fun b => (b.lo,b.hi))

def stepCell (w : ℕ → ℕ) (starts : List Band) (n k : ℕ) (old : Row) : Ranges :=
  let kept := old[k]?.getD []
  let took := if k=0 then [] else
    (old[k-1]?.getD []).map (fun I => (I.1+w n,I.2+w n))
  selectRanges (kept ++ took ++ added starts (n+1) k)

def advanceRow (w : ℕ → ℕ) (starts : List Band) (n : ℕ) (old : Row) : Row :=
  (List.range (n+2)).map (fun k => stepCell w starts n k old)

theorem advanceRow_good {w : ℕ → ℕ} {starts : List Band} {n : ℕ} {old : Row}
    (fresh : ∀ b ∈ starts, Good w b) (sound : RowGood w n old) :
    RowGood w (n+1) (advanceRow w starts n old) := by
  intro k I hi
  by_cases hk : k < n+2
  · have eq : (advanceRow w starts n old)[k]?.getD [] = stepCell w starts n k old := by
      simp [advanceRow,hk]
    rw [eq] at hi
    apply selectRanges_good (inbox := _) _ I hi
    intro J hJ
    simp only [List.mem_append] at hJ
    rcases hJ with (keep | take) | start
    · intro q h₁ h₂
      exact on_larger_prefix (Nat.le_succ n) (sound k J keep q h₁ h₂)
    · by_cases zero : k=0
      · simp [zero] at take
      · simp only [if_neg zero,List.mem_map] at take
        obtain ⟨a,ha,rfl⟩ := take
        intro q h₁ h₂
        change a.1+w n ≤ q at h₁
        change q ≤ a.2+w n at h₂
        change Reach w (range (n+1)) k q
        have eqk : k = (k-1)+1 := by omega
        rw [Finset.range_add_one,eqk,reach_step (by simp)]
        exact Or.inr ⟨by omega,sound (k-1) a ha (q-w n) (by change a.1 ≤ q-w n; omega)
          (by change q-w n ≤ a.2; omega)⟩
    · simp only [added,List.mem_map,List.mem_filter,decide_eq_true_eq] at start
      obtain ⟨b,⟨hb,hn,hk'⟩,rfl⟩ := start
      rw [←hn,←hk']
      exact fresh b hb
  · have no : (advanceRow w starts n old)[k]? = none :=
      List.getElem?_eq_none (by simpa [advanceRow] using Nat.le_of_not_gt hk)
    simp [no] at hi

end FourthQuotientCount.DAG.Audit.Broad



namespace FourthQuotientCount.DAG.Cells
open Finset
def CellOK (w : ℕ → ℕ) (n k v : ℕ) : Prop :=
  ∀ q, v.testBit q = true → Reach w (range n) k q

def mix (a b d cap : ℕ) : ℕ :=
  a ||| ((b <<< d) &&& ((1 <<< (cap+1))-1))

theorem cell_unit (w : ℕ → ℕ) (n : ℕ) : CellOK w n 0 1 := by
  intro q h
  exact empty_card.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)

theorem cell_empty (w : ℕ → ℕ) (n k : ℕ) : CellOK w n k 0 := by
  intro q h
  simp at h

theorem cell_step (w : ℕ → ℕ) (n k a b cap : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mix a b (w n) cap) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mix,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true,
    Nat.testBit_shiftLeft,decide_eq_true_eq] at h
  rcases h with h | ⟨⟨le,hit⟩,_⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def mixPlain (a b d : ℕ) : ℕ := a ||| (b <<< d)

theorem cell_step_plain (w : ℕ → ℕ) (n k a b : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mixPlain a b (w n)) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mixPlain,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨le,hit⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def clip (v cap : ℕ) := v &&& ((1 <<< (cap+1))-1)

theorem cell_cut {w : ℕ → ℕ} {n k v : ℕ} (h : CellOK w n k v) (cap : ℕ) :
    CellOK w n k (clip v cap) := by
  intro q hq
  simp only [clip,Nat.testBit_land,Bool.and_eq_true] at hq
  exact h q hq.1

theorem cell_band {w : ℕ → ℕ} {n k v lo hi : ℕ} (sound : CellOK w n k v)
    (ok : fullMask v lo hi = true) : Good w ⟨n,k,lo,hi⟩ := by
  intro q a b
  exact sound q (fullMask_sound ok q a b)

end FourthQuotientCount.DAG.Cells

namespace FourthBroadStrict

def forceNat {β : Type} (x : ℕ) (ret : ℕ → β) : β :=
  match x with
  | 0 => ret 0
  | n+1 => ret (n+1)

def cut (x endAt : ℕ) : ℕ :=
  if x >>> endAt = 0 then x else x &&& ((1 <<< endAt)-1)

def merged {β : Type} (w endAt a b : ℕ) (ret : ℕ → β) : β :=
  if endAt=0 then ret 0 else
  forceNat (cut a endAt) (fun x =>
    if endAt≤w then ret x else
    forceNat (cut b (endAt-w)) (fun y =>
      forceNat (x ||| (y <<< w)) ret))

def build {β : Type} (w : ℕ) : List ℕ → ℕ → List ℕ → List ℕ → (List ℕ → β) → β
  | [], _, _, acc, ret => ret acc.reverse
  | c::cs, lower, old, acc, ret =>
    let upper := old.headD 0
    merged w c upper lower (fun x => build w cs upper old.tail (x::acc) ret)

def run {β : Type} : List (ℕ × List ℕ) → List ℕ → (List ℕ → β) → β
  | [], old, ret => ret old
  | (w,cs)::rest, old, ret =>
    build w cs 1 old.tail [1] (fun new => run rest new ret)

def check (steps : List (ℕ × List ℕ)) (k lo hi : ℕ) := run steps [1] fun rows =>
  let needed := (1 <<< (hi+1-lo))-1
  decide (((rows[k]?.getD 0 >>> lo) &&& needed) = needed)
end FourthBroadStrict

namespace FourthBroadStrict
open Finset FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Cells

def field (r : List ℕ) (k : ℕ) : ℕ := r[k]?.getD 0

@[simp] theorem force_eq {β : Type} (x : ℕ) (ret : ℕ → β) : forceNat x ret = ret x := by
  cases x <;> rfl

def value (w c a b : ℕ) :=
  if c=0 then 0 else if c≤w then cut a c else cut a c ||| (cut b (c-w) <<< w)

theorem merged_eq {β : Type} (w c a b : ℕ) (ret : ℕ → β) :
    merged w c a b ret = ret (value w c a b) := by
  by_cases h : c=0 <;> by_cases z : c≤w <;> simp [merged,value,h,z]

def cells (w : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | c::cs, lower, old => value w c (old.headD 0) lower :: cells w cs (old.headD 0) old.tail

theorem build_eq {β : Type} (w : ℕ) (cs : List ℕ) (lower : ℕ) (old acc : List ℕ)
    (ret : List ℕ → β) : build w cs lower old acc ret = ret (acc.reverse ++ cells w cs lower old) := by
  induction cs generalizing lower old acc with
  | nil => simp [build,cells]
  | cons c cs ih => simp [build,cells,merged_eq,ih,List.append_assoc]

def plain : List (ℕ × List ℕ) → List ℕ → List ℕ
  | [], old => old
  | (w,cs)::steps, old => plain steps (1 :: cells w cs 1 old.tail)

theorem run_eq {β : Type} (steps : List (ℕ × List ℕ)) (old : List ℕ) (ret : List ℕ → β) :
    run steps old ret = ret (plain steps old) := by
  induction steps generalizing old with
  | nil => rfl
  | cons a steps ih => obtain ⟨w,cs⟩ := a; simp [run,plain,build_eq,ih]

def aligned (w : ℕ → ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | n, (a,_)::xs => decide (a=w n) && aligned w (n+1) xs

theorem cut_ok {w : ℕ → ℕ} {n k x : ℕ} (hx : CellOK w n k x) (c : ℕ) :
    CellOK w n k (cut x c) := by
  unfold cut
  split
  · exact hx
  · intro q h
    simp only [Nat.testBit_land,Bool.and_eq_true] at h
    exact hx q h.1

theorem value_ok {w : ℕ → ℕ} {n k a b : ℕ} (left : CellOK w n (k+1) a)
    (below : CellOK w n k b) (c : ℕ) : CellOK w (n+1) (k+1) (value (w n) c a b) := by
  unfold value
  split
  · exact cell_empty _ _ _
  · split
    · intro q h
      exact on_larger_prefix (Nat.le_succ _) (cut_ok left c q h)
    · exact cell_step_plain w n k _ _ (cut_ok left _) (cut_ok below _)

theorem head_eq (xs : List ℕ) : xs.headD 0 = field xs 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (i : ℕ) : field xs.tail i = field xs (i+1) := by
  cases xs <;> rfl

theorem cells_ok {w : ℕ → ℕ} {n : ℕ} (cs : List ℕ) (j : ℕ) (lower : ℕ) (old : List ℕ)
    (low : CellOK w n j lower) (tail : ∀ i, CellOK w n (j+i+1) (field old i)) :
    ∀ i, CellOK w (n+1) (j+i+1) (field (cells (w n) cs lower old) i) := by
  induction cs generalizing j lower old with
  | nil =>
    intro i
    exact cell_empty _ _ _
  | cons c cs ih =>
    intro i
    cases i with
    | zero =>
      have h : CellOK w n (j+1) (old.headD 0) := by rw [head_eq]; simpa only [Nat.add_zero] using tail 0
      exact value_ok h low c
    | succ i =>
      have h : CellOK w n (j+1) (old.headD 0) := by rw [head_eq]; simpa only [Nat.add_zero] using tail 0
      have more (s : ℕ) : CellOK w n (j+1+s+1) (field old.tail s) := by
        rw [field_tail]
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail (s+1)
      have res := ih (j+1) (old.headD 0) old.tail h more i
      simpa [cells,field,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using res

def valid (w : ℕ → ℕ) (n : ℕ) (row : List ℕ) := ∀ k, CellOK w n k (field row k)

theorem next_ok {w : ℕ → ℕ} {n : ℕ} {old : List ℕ} (h : valid w n old) (cs : List ℕ) :
    valid w (n+1) (1::cells (w n) cs 1 old.tail) := by
  intro k
  cases k with
  | zero => exact cell_unit _ _
  | succ k =>
    have tail (i : ℕ) : CellOK w n (0+i+1) (field old.tail i) := by
      simpa [field_tail] using h (i+1)
    simpa only [Nat.zero_add,field,List.getElem?_cons_succ] using cells_ok cs 0 1 old.tail (cell_unit w n) tail k

theorem plain_ok (w : ℕ → ℕ) (ss : List (ℕ × List ℕ)) (n : ℕ) (old : List ℕ)
    (h : valid w n old) (hw : aligned w n ss=true) : valid w (n+ss.length) (plain ss old) := by
  induction ss generalizing n old with
  | nil => simpa [plain] using h
  | cons it ss ih =>
    obtain ⟨x,cs⟩ := it
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at hw
    rcases hw with ⟨rfl,hs⟩
    simpa [plain,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1) _ (next_ok h cs) hs

theorem good (w : ℕ → ℕ) (ss : List (ℕ × List ℕ)) (k lo hi : ℕ)
    (align : aligned w 0 ss=true) (h : check ss k lo hi=true) :
    Good w ⟨ss.length,k,lo,hi⟩ := by
  have init : valid w 0 [1] := by
    intro i
    cases i with
    | zero => exact cell_unit _ _
    | succ i => exact cell_empty _ _ _
  have table : valid w ss.length (plain ss [1]) := by simpa using plain_ok w ss 0 [1] init align
  apply cell_band (table k)
  simpa only [check,run_eq,fullMask,field,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod] using h
end FourthBroadStrict

namespace FourthSuffixBank
open FourthBroadStrict

abbrev Probe := Nat × Nat × Nat
abbrev Step := Nat × List Nat × List Probe

def probe (row : List Nat) (p : Probe) : Bool :=
  let ones := (1 <<< (p.2.2 + 1 - p.2.1)) - 1
  decide ((((row[p.1]?.getD 0) >>> p.2.1) &&& ones) = ones)

def bank : List Step → List Nat → Bool
  | [], _ => true
  | (w, cs, tests) :: more, old =>
    build w cs 1 old.tail [1] fun next => tests.all (probe next) && bank more next

end FourthSuffixBank

namespace FourthSuffixBank

def capsSchedule : List Step := [
  (10,[11],[]),
  (61,[62,72],[]),
  (119,[120,181,191],[]),
  (348,[349,468,529,539],[]),
  (543,[544,892,1011,1072,1082],[]),
  (1166,[1167,1710,2058,2177,2238,2248],[]),
  (2947,[2948,4114,4657,5005,5124,5185,5195],[]),
  (3848,[3849,6796,7962,8505,8853,8972,9033,9043],[]),
  (7809,[7810,11658,14605,15771,16314,16662,16781,16842,16852],[]),
  (11774,[11775,19584,23432,26379,27545,28088,28436,28555,28616,28626],[]),
  (14245,[14246,26020,33829,37677,40624,41790,42333,42681,42800,42861,42871],[]),
  (20332,[20333,34578,46352,54161,58009,60956,62122,62665,63013,63132,63193,63203],[]),
  (32877,[32878,53210,67455,79229,87038,90886,93833,94999,95542,95890,96009,96070,96080],[]),
  (50489,[50490,83367,103699,117944,129718,137527,141375,144322,145488,146031,146379,146498,146559,146569],[]),
  (57691,[57692,108181,141058,161390,175635,187409,195218,199066,202013,203179,203722,204070,204189,204250,204260],[]),
  (83963,[83964,141655,192144,225021,245353,259598,271372,279181,283029,285976,287142,287685,288033,288152,288213],[]),
  (105882,[105883,189846,247537,298026,330903,351235,365480,377254,385063,388911,391858,393024,393567,393915,394034],[]),
  (118326,[118327,224209,308172,365863,416352,449229,469561,483806,495580,503389,507237,510184,511350,511893,512241],[]),
  (162292,[162293,280619,386501,470464,528155,578644,611521,631853,646098,657872,665681,669529,672476,673642,674185],[]),
  (197743,[197744,360036,478362,584244,668207,725898,776387,809264,829596,843841,855615,863424,867272,870219,871385],[]),
  (261426,[261427,459170,621462,739788,845670,929633,987324,1037813,1070690,1091022,1105267,1117041,1124850,1128698,1131645],[]),
  (368872,[368873,630299,828042,990334,1108660,1214542,1298505,1356196,1406685,1439562,1459894,1474139,1485913,1493722,1497570],[]),
  (433585,[433586,802458,1063884,1261627,1423919,1542245,1648127,1732090,1789781,1840270,1873147,1893479,1907724,1919498,1927307],[]),
  (468962,[468963,902548,1271420,1532846,1730589,1892881,2011207,2117089,2201052,2258743,2309232,2342109,2362441,2376686,2388460],[]),
  (546165,[546166,1015128,1448713,1817585,2079011,2276754,2439046,2557372,2663254,2747217,2804908,2855397,2888274,2908606,2922851],[]),
  (588159,[588160,1134325,1603287,2036872,2405744,2667170,2864913,3027205,3145531,3251413,3335376,3393067,3443556,3476433,3496765],[]),
  (679364,[679365,1267524,1813689,2282651,2716236,3085108,3346534,3544277,3706569,3824895,3930777,4014740,4072431,4122920,4155797],[]),
  (1083936,[1083937,1763301,2351460,2897625,3366587,3800172,4169044,4430470,4628213,4790505,4908831,4648884,5098676,5156367,5206856],[]),
  (1227083,[1227084,2311020,2990384,3578543,4124708,4593670,5027255,5396127,5657553,5855296,6017588,4648884,5189446,5739715,5977394],[]),
  (1467814,[1467815,2694898,3778834,4458198,5046357,5592522,6061484,6495069,6863941,7125367,7323110,4648884,5189446,5739715,5977394],[(9,2724137,2724994),(10,1525846,1530917),(10,1691430,1704142),(10,1880990,1894420),(10,1894422,1912503),(10,1927091,1947385),(10,1967521,2020662),(10,2020664,2052045),(10,2052047,2084574),(10,2094317,2138576),(10,2138578,2164980),(10,2164982,2176702),(10,2176704,2219371),(10,2219373,2248735),(10,2269216,2333252),(10,2349110,2371237),(10,2371239,2402304),(10,2402306,2442279),(10,2442281,2481776),(10,2485116,2635030),(10,2635032,2664954),(10,2666064,2682845),(10,2682847,2701421),(10,2701423,2720703),(10,2720705,2728434),(10,2728436,2763808),(10,2763810,2771596),(10,2771598,2784725),(10,2795515,2875611),(10,2877237,2913659),(10,2913661,2933773),(10,2936697,2941869),(10,2965726,2998640),(10,2998642,3018126),(10,3018128,3030294),(10,3030296,3053669),(10,3053996,3078142),(10,3078144,3103268),(10,3103270,3121442),(10,3121444,3144396),(10,3219903,3227443),(10,3262696,3270942),(10,3278856,3291491),(10,3369916,3380558),(10,3548241,3552114),(11,1796974,3854249),(11,3854251,4126480),(11,4188519,4194488),(11,4215495,4225723),(11,4235849,4239410),(11,4250943,4266855),(11,4270146,4277463),(11,4278479,4285016),(11,4318923,4321069),(11,4321071,4328219),(11,4431561,4433538),(11,4467095,4470107),(11,4487494,4489731),(11,4489733,4492842),(12,1664574,4648883),(13,1625470,5189445),(14,1737921,5739714),(15,2020438,5977393)]),
  (1555421,[1555422,3023236,4250319,5334255,6013619,6601778,7147943,7616905,8050490,8419362,8680788],[]),
  (2053685,[2053686,3609107,5076921,6304004,7387940,8067304,8655463,9201628,9670590,10104175,10473047],[]),
  (2166190,[2166191,4219876,5775297,7243111,8470194,9554130,10233494,10821653,11367818,11836780,12270365],[]),
  (2531555,[2531556,4697746,6751431,8306852,9774666,11001749,12085685,12765049,13353208,13899373,14368335],[]),
  (2941299,[2941300,5472855,7639045,9692730,11248151,12715965,13943048,15026984,15706348,16294507,16840672],[]),
  (3240818,[3240819,6182118,8713673,10879863,12933548,14488969,15956783,17183866,18267802,18947166,19535325],[]),
  (3732271,[3732272,6973090,9914389,12445944,14612134,16665819,18221240,19689054,20916137,22000073,22679437],[]),
  (4277607,[4277608,8009879,11250697,14191996,16723551,18889741,20943426,22498847,23966661,25193744,26277680],[]),
  (4472013,[4472014,8749621,12481892,15722710,18664009,21195564,23361754,25415439,26970860,28438674,29665757],[]),
  (5545264,[5545265,10017278,14294885,18027156,21267974,24209273,26740828,28907018,30960703,32516124,33983938],[]),
  (5781200,[5781201,11326465,15798478,20076085,23808356,27049174,29990473,32522028,34688218,36741903,38297324],[]),
  (6275577,[6275578,12056778,17602042,22074055,26351662,30083933,33324751,36266050,38797605,40963795,43017480],[]),
  (6534330,[6534331,12809908,18591108,24136372,28608385,32885992,36618263,39859081,42800380,45331935,47498125],[(11,1796974,30358099)]),
  (8258831,[8258832,14793162,21068739,26849939,32395203,36867216,41144823,44877094,48117912,51059211,53590766],[(11,1796974,34583004)]),
  (10304056,[10304057,18562888,25097218,31372795,37153995,42699259,47171272,51448879,55181150,58421968,61363267],[(11,1796974,39810330)]),
  (11063491,[11063492,21367548,29626379,36160709,42436286,48217486,53762750,58234763,62512370,66244641,69485459],[(11,1796974,44440981)]),
  (11458577,[11458578,22522069,32826125,41084956,47619286,53894863,59676063,65221327,69693340,73970947,77703218],[(11,1796974,50498699)]),
  (12280398,[12280399,23738976,34802467,45106523,53365354,59899684,66175261,71956461,77501725,81973738,86251345],[(11,1796974,56131326)]),
  (13595036,[13595037,25875435,37334012,48397503,58701559,66960390,73494720,79770297,85551497,91096761,95568774],[(11,1796974,61674023)]),
  (14055844,[14055845,27650881,39931279,51389856,62453347,72757403,81016234,87550564,93826141,99607341,105152605],[(11,1796974,68253019)]),
  (16538025,[16538026,30593870,44188906,56469304,67927881,78991372,89295428,97554259,104088589,110364166,116145366],[(11,1796974,75850871)]),
  (18176960,[18176961,34714986,48770830,62365866,74646264,86104841,97168332,107472388,115731219,122265549,128541126],[(11,1796974,82183027)]),
  (19934794,[19934795,38111755,54649780,68705624,82300660,94581058,106039635,117103126,127407182,135666013,142200343],[(11,1796974,93053469)]),
  (21817143,[21817144,41751938,59928898,76466923,90522767,104117803,116398201,127856778,138920269,149224325,157483156],[(11,1796974,101673064)]),
  (22473252,[19818668,44290396,64225190,82402150,98940175,112996019,126591055,138871453,150330030,161393521,171697577],[(11,1796974,111416070)]),
  (24530581,[4357895,44349249,68820977,88755771,106932731,123470756,137526600,151121636,163402034,174860611,185924102],[(11,1796974,120291651)]),
  (25978498,[0,30336393,70327747,94799475,114734269,132911229,149449254,163505098,177100134,189380532,200839109],[(11,1796974,132000894)]),
  (26726033,[0,14987263,57062426,97053780,121525508,141460302,159637262,176175287,190231131,203826167,216106565],[(11,1796974,142523112)]),
  (30708545,[0,0,45695808,87770971,127762325,152234053,172168847,190345807,206883832,220000001,220000001],[(11,1796974,153957533)]),
  (37011975,[0,0,32692730,82707783,124782946,164774300,189246028,209180822,220000001,220000001,220000001],[(11,1796974,171888318)]),
  (38978966,[0,0,17930372,71671696,121686749,163761912,203753266,220000001,220000001,220000001,220000001],[(11,1796974,186235927)]),
  (39991354,[0,0,0,57921726,111663050,161678103,203753266,220000001,220000001,220000001,220000001],[(11,1796974,202931593)]),
  (42075163,[0,0,0,39587192,99996889,153738213,203753266,220000001,220000001,220000001,220000001],[(10,2094317,185392425),(11,1796974,220000000)]),
  (50015053,[0,0,0,27787730,89602245,150011942,203753266,220000001,220000001,220000001],[(9,4125174,166658874),(10,2094317,205484133)]),
  (53741324,[0,0,0,16831542,81529054,143343569,203753266,220000001,220000001,220000001],[(9,4125174,179766350),(10,2094317,220000000)]),
  (60409697,[0,0,0,8031605,77241239,141938751,203753266,220000001,220000001],[(9,4125174,197260931)]),
  (61814515,[0,0,0,0,69846120,139055754,203753266,220000001,220000001],[(9,4125174,215140409)]),
  (64697512,[0,0,0,0,58955604,134543632,203753266,220000001,220000001],[(8,15976560,161551146),(9,4125174,220000000)]),
  (69209634,[0,0,0,0,47511577,128165238,203753266,220000001],[(8,15976560,178358927)]),
  (75588028,[0,0,0,0,37129868,123099605,203753266,220000001],[(8,15976560,192015007)]),
  (80653661,[0,0,0,0,28126601,117783529,203753266,220000001],[(8,15976560,207825684)]),
  (85969737,[0,0,0,0,18687817,114096338,203753266,220000001],[(8,15976560,220000000)]),
  (89656928,[0,0,0,0,4842258,108344745,203753266],[]),
  (95408521,[0,0,0,0,0,100250779,203753266],[]),
  (103502487,[0,0,0,0,0,96015926,203753266],[]),
  (107737340,[0,0,0,0,0,87157712,203753266],[]),
  (116595554,[0,0,0,0,0,75329663,203753266],[(7,124036681,124095598),(7,125453590,125523567)]),
  (128423603,[0,0,0,0,0,72860049,203753266],[(7,133232712,133298035)]),
  (130893217,[0,0,0,0,0,59973478,203753266],[(7,140188194,140271625),(7,153765302,153840559)]),
  (143779788,[0,0,0,0,0,57286078,203753266],[(7,148386903,148498506),(7,159401163,159545031),(7,170722880,170816480)]),
  (146467188,[0,0,0,0,0,48997500,203753266],[(7,152945821,153061129),(7,159398177,159564836),(7,170938304,171050009),(7,174655977,174767763)]),
  (154755766,[0,0,0,0,0,43279641,203753266],[(7,161272451,161422716),(7,185863420,186020532)]),
  (160473625,[0,0,0,0,0,0,203753266],[(7,166580643,166775013),(7,171692356,171879942),(7,172453014,172637153),(7,172692925,172956927),(7,192108880,192321480),(7,200160873,200357040),(7,203565429,203753265)])]

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Cells

def atStage (n : Nat) (p : Probe) : Band := ⟨n, p.1, p.2.1, p.2.2⟩

def marks : Nat → List Step → List Band
  | _, [] => []
  | n, (_, _, tests)::more => tests.map (atStage (n+1)) ++ marks (n+1) more

def agrees (w : Nat → Nat) : Nat → List Step → Bool
  | _, [] => true
  | n, (v, _, _)::more => decide (w n = v) && agrees w (n+1) more

theorem probe_sound {w : Nat → Nat} {n : Nat} {row : List Nat} (hr : valid w n row)
    (p : Probe) (h : probe row p = true) : Good w (atStage n p) := by
  apply cell_band (hr p.1)
  simpa only [probe, fullMask, field, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod] using h

theorem bank_sound {w : Nat → Nat} (ss : List Step) (n : Nat) (old : List Nat)
    (hr : valid w n old) (hw : agrees w n ss = true) (hb : bank ss old = true) :
    ∀ b ∈ marks n ss, Good w b := by
  induction ss generalizing n old with
  | nil => simp [marks]
  | cons s ss ih =>
    obtain ⟨v, cs, tests⟩ := s
    simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨rfl, hnext⟩ := hw
    simp only [bank, build_eq, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Bool.and_eq_true] at hb
    have hr' := next_ok hr cs
    intro b member
    rcases List.mem_append.mp member with here | rest
    · obtain ⟨p, member', rfl⟩ := List.mem_map.mp here
      exact probe_sound hr' p (List.all_eq_true.mp hb.1 p member')
    · exact ih (n+1) _ hr' hnext hb.2 b rest

theorem initial (w : Nat → Nat) : valid w 0 [1] := by
  intro i
  cases i with
  | zero => exact cell_unit _ _
  | succ i => exact cell_empty _ _ _

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount.DAG

def arithmetic (xs : List Step) := xs.map (fun s => (s.1, s.2.1))

theorem aligned_arithmetic (w : Nat → Nat) (n : Nat) (ss : List Step)
    (h : agrees w n ss = true) : aligned w n (arithmetic ss) = true := by
  induction ss generalizing n with
  | nil => rfl
  | cons s more ih =>
    obtain ⟨v, cs, tests⟩ := s
    simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simpa [arithmetic, aligned] using ih (n+1) h

def evaluate (xs : List Step) (old : List Nat) := run (arithmetic xs) old id

theorem evaluate_good (w : Nat → Nat) (n : Nat) (xs : List Step) (old : List Nat)
    (v : valid w n old) (ok : agrees w n xs = true) : valid w (n+xs.length) (evaluate xs old) := by
  simpa [evaluate, run_eq, arithmetic] using
    plain_ok w (arithmetic xs) n old v (aligned_arithmetic w n xs ok)

def valueAt : List Step → Nat → List Nat → Nat
  | [], k, old => field old k
  | s::rest, k, old =>
    if k = 0 then 1 else
      let c := s.2.1[k-1]?.getD 0
      value s.1 c (valueAt rest k old) (valueAt rest (k-1) old)

private theorem field_after (w : Nat) (cs : List Nat) (k : Nat) (old : List Nat)
    (one : field old 0 = 1) :
    field (1::cells w cs 1 old.tail) k =
      if k=0 then 1 else value w (cs[k-1]?.getD 0) (field old k) (field old (k-1)) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have compute (limits : List Nat) (prior : Nat) (data : List Nat) (j : Nat) :
        field (cells w limits prior data) j = value w (limits[j]?.getD 0) (field data j)
          (if j=0 then prior else field data (j-1)) := by
      induction limits generalizing prior data j with
      | nil => simp [cells,field,value]
      | cons c cs ih =>
        cases j with
        | zero => cases data <;> rfl
        | succ j =>
          simp only [cells,field,List.getElem?_cons_succ, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_one_sub_one] at *
          rw [ih]
          cases j <;> cases data <;> rfl
    change field (cells w cs 1 old.tail) k = _
    rw [compute,field_tail]
    cases k with
    | zero => simp [one]
    | succ k => simp [field_tail]

private theorem eval_append (xs : List Step) (s : Step) (old : List Nat) :
    evaluate (xs ++ [s]) old = 1::cells s.1 s.2.1 1 (evaluate xs old).tail := by
  simp only [evaluate, run_eq, arithmetic, List.map_append, List.map_cons, List.map_nil,
    id_eq]
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem eval_first (xs : List Step) (old : List Nat) (h : field old 0 = 1) :
    field (evaluate xs old) 0 = 1 := by
  induction xs using List.reverseRecOn with
  | nil => exact h
  | append_singleton xs s ih => rw [eval_append]; rfl

theorem valueAt_eq (xs : List Step) (k : Nat) (old : List Nat) (one : field old 0 = 1) :
    valueAt xs.reverse k old = field (evaluate xs old) k := by
  induction xs using List.reverseRecOn generalizing k with
  | nil => rfl
  | append_singleton xs s ih =>
    rw [List.reverse_append,eval_append,field_after _ _ _ _ (eval_first _ _ one)]
    simp [valueAt,ih]

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount.DAG FourthQuotientCount.DAG.Cells

theorem checkpoint_valid {w : Nat → Nat} (n : Nat) (xs : List Step) (old next : List Nat)
    (ok : agrees w n xs = true) (ho : valid w n old) (one : field old 0 = 1)
    (each : ∀ k, k < next.length → field next k = valueAt xs.reverse k old) :
    valid w (n+xs.length) next := by
  intro k
  by_cases h : k < next.length
  · rw [each k h, valueAt_eq _ _ _ one]
    exact evaluate_good w n xs old ho ok k
  · have e : next[k]? = none := List.getElem?_eq_none (by omega)
    simp only [field,e,Option.getD_none]
    exact cell_empty _ _ _

def allOnes (v lo hi : Nat) : Bool :=
  let ones := (1 <<< (hi+1-lo)) - 1
  decide (((v >>> lo) &&& ones) = ones)

theorem read_band {w : Nat → Nat} (n : Nat) (xs : List Step) (old : List Nat)
    (ok : agrees w n xs = true) (ho : valid w n old) (one : field old 0 = 1)
    (k lo hi : Nat) (hit : allOnes (valueAt xs.reverse k old) lo hi = true) :
    Good w ⟨n+xs.length,k,lo,hi⟩ := by
  have right := evaluate_good w n xs old ho ok k
  apply cell_band right
  rw [←valueAt_eq _ _ _ one]
  simpa only [allOnes,FourthQuotientCount.fullMask,Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod] using hit

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict

/-- This computes proposed checkpoint literals. Their correctness is checked per output cell. -/
def proposed (steps : List Step) (first count : Nat) : List Nat := Id.run do
  let size := first+count
  let mut row : Array Nat := (Array.replicate size 0).set! 0 1
  for item in steps do
    let cs := item.2.1.toArray
    for j in [:size-1] do
      let k := size-1-j
      let c := cs[k-1]?.getD 0
      row := row.set! k (value item.1 c (row[k]?.getD 0) (row[k-1]?.getD 0))
  return (row.extract first size).toList

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data

def segment (a b : Nat) := (capsSchedule.drop a).take (b-a)
def selected (n : Nat) : List Probe := (capsSchedule[n-1]?.getD (0,[],[])).2.2
def StageGood (n : Nat) := ∀ p ∈ selected n, Good weight (atStage n p)

def stageCheck (a n : Nat) (old : List Nat) :=
  (selected n).all (fun p => allOnes (valueAt (segment a n).reverse p.1 old) p.2.1 p.2.2)

theorem stage_from {a n : Nat} {old : List Nat} (h : valid weight a old)
    (one : field old 0 = 1) (shape : a+(segment a n).length = n)
    (agree : agrees weight a (segment a n) = true) (bank : stageCheck a n old = true) : StageGood n := by
  intro p hp
  have hit := List.all_eq_true.mp bank p hp
  simpa only [shape,atStage] using read_band a (segment a n) old agree h one p.1 p.2.1 p.2.2 hit

theorem stage_cons {n : Nat} {ns : List Nat} (h : StageGood n) (t : ∀ i ∈ ns, StageGood i) :
    ∀ i ∈ n::ns, StageGood i := by
  intro i member
  rcases List.mem_cons.mp member with rfl | later
  · exact h
  · exact t _ later

end FourthSuffixBank

namespace FourthSuffixBank.Cert
open FourthBroadStrict FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def r0 : List Nat := [1]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok0 : valid weight 0 r0 := initial weight
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one0 : field r0 0 = 1 := rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_0 : List Nat := eval% proposed (capsSchedule.take 10) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_3 : List Nat := eval% proposed (capsSchedule.take 10) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_6 : List Nat := eval% proposed (capsSchedule.take 10) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_9 : List Nat := eval% proposed (capsSchedule.take 10) 9 2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r10 : List Nat := n10_0 ++ n10_3 ++ n10_6 ++ n10_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len10 : r10.length = 11 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one10 : field r10 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_0 : field r10 0 = valueAt ((capsSchedule.drop 0).take 10).reverse 0 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_1 : field r10 1 = valueAt ((capsSchedule.drop 0).take 10).reverse 1 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_2 : field r10 2 = valueAt ((capsSchedule.drop 0).take 10).reverse 2 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_3 : field r10 3 = valueAt ((capsSchedule.drop 0).take 10).reverse 3 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_4 : field r10 4 = valueAt ((capsSchedule.drop 0).take 10).reverse 4 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_5 : field r10 5 = valueAt ((capsSchedule.drop 0).take 10).reverse 5 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_6 : field r10 6 = valueAt ((capsSchedule.drop 0).take 10).reverse 6 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_7 : field r10 7 = valueAt ((capsSchedule.drop 0).take 10).reverse 7 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_8 : field r10 8 = valueAt ((capsSchedule.drop 0).take 10).reverse 8 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_9 : field r10 9 = valueAt ((capsSchedule.drop 0).take 10).reverse 9 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_10 : field r10 10 = valueAt ((capsSchedule.drop 0).take 10).reverse 10 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok10 : valid weight 10 r10 := by
  have shape : 0 + ((capsSchedule.drop 0).take 10).length = 10 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 0 ((capsSchedule.drop 0).take 10) r0 r10 (by decide +kernel) ok0 one0
  intro k hk; rw [len10] at hk
  interval_cases k
  · exact edge10_0
  · exact edge10_1
  · exact edge10_2
  · exact edge10_3
  · exact edge10_4
  · exact edge10_5
  · exact edge10_6
  · exact edge10_7
  · exact edge10_8
  · exact edge10_9
  · exact edge10_10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_0 : List Nat := eval% proposed (capsSchedule.take 20) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_3 : List Nat := eval% proposed (capsSchedule.take 20) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_6 : List Nat := eval% proposed (capsSchedule.take 20) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_9 : List Nat := eval% proposed (capsSchedule.take 20) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_12 : List Nat := eval% proposed (capsSchedule.take 20) 12 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_15 : List Nat := eval% proposed (capsSchedule.take 20) 15 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r20 : List Nat := n20_0 ++ n20_3 ++ n20_6 ++ n20_9 ++ n20_12 ++ n20_15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len20 : r20.length = 16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one20 : field r20 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_0 : field r20 0 = valueAt ((capsSchedule.drop 10).take 10).reverse 0 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_1 : field r20 1 = valueAt ((capsSchedule.drop 10).take 10).reverse 1 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_2 : field r20 2 = valueAt ((capsSchedule.drop 10).take 10).reverse 2 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_3 : field r20 3 = valueAt ((capsSchedule.drop 10).take 10).reverse 3 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_4 : field r20 4 = valueAt ((capsSchedule.drop 10).take 10).reverse 4 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_5 : field r20 5 = valueAt ((capsSchedule.drop 10).take 10).reverse 5 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_6 : field r20 6 = valueAt ((capsSchedule.drop 10).take 10).reverse 6 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_7 : field r20 7 = valueAt ((capsSchedule.drop 10).take 10).reverse 7 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_8 : field r20 8 = valueAt ((capsSchedule.drop 10).take 10).reverse 8 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_9 : field r20 9 = valueAt ((capsSchedule.drop 10).take 10).reverse 9 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_10 : field r20 10 = valueAt ((capsSchedule.drop 10).take 10).reverse 10 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_11 : field r20 11 = valueAt ((capsSchedule.drop 10).take 10).reverse 11 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_12 : field r20 12 = valueAt ((capsSchedule.drop 10).take 10).reverse 12 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_13 : field r20 13 = valueAt ((capsSchedule.drop 10).take 10).reverse 13 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_14 : field r20 14 = valueAt ((capsSchedule.drop 10).take 10).reverse 14 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_15 : field r20 15 = valueAt ((capsSchedule.drop 10).take 10).reverse 15 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok20 : valid weight 20 r20 := by
  have shape : 10 + ((capsSchedule.drop 10).take 10).length = 20 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 10 ((capsSchedule.drop 10).take 10) r10 r20 (by decide +kernel) ok10 one10
  intro k hk; rw [len20] at hk
  interval_cases k
  · exact edge20_0
  · exact edge20_1
  · exact edge20_2
  · exact edge20_3
  · exact edge20_4
  · exact edge20_5
  · exact edge20_6
  · exact edge20_7
  · exact edge20_8
  · exact edge20_9
  · exact edge20_10
  · exact edge20_11
  · exact edge20_12
  · exact edge20_13
  · exact edge20_14
  · exact edge20_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_0 : List Nat := eval% proposed (capsSchedule.take 25) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_3 : List Nat := eval% proposed (capsSchedule.take 25) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_6 : List Nat := eval% proposed (capsSchedule.take 25) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_9 : List Nat := eval% proposed (capsSchedule.take 25) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_12 : List Nat := eval% proposed (capsSchedule.take 25) 12 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_15 : List Nat := eval% proposed (capsSchedule.take 25) 15 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r25 : List Nat := n25_0 ++ n25_3 ++ n25_6 ++ n25_9 ++ n25_12 ++ n25_15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len25 : r25.length = 16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one25 : field r25 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_0 : field r25 0 = valueAt ((capsSchedule.drop 20).take 5).reverse 0 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_1 : field r25 1 = valueAt ((capsSchedule.drop 20).take 5).reverse 1 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_2 : field r25 2 = valueAt ((capsSchedule.drop 20).take 5).reverse 2 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_3 : field r25 3 = valueAt ((capsSchedule.drop 20).take 5).reverse 3 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_4 : field r25 4 = valueAt ((capsSchedule.drop 20).take 5).reverse 4 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_5 : field r25 5 = valueAt ((capsSchedule.drop 20).take 5).reverse 5 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_6 : field r25 6 = valueAt ((capsSchedule.drop 20).take 5).reverse 6 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_7 : field r25 7 = valueAt ((capsSchedule.drop 20).take 5).reverse 7 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_8 : field r25 8 = valueAt ((capsSchedule.drop 20).take 5).reverse 8 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_9 : field r25 9 = valueAt ((capsSchedule.drop 20).take 5).reverse 9 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_10 : field r25 10 = valueAt ((capsSchedule.drop 20).take 5).reverse 10 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_11 : field r25 11 = valueAt ((capsSchedule.drop 20).take 5).reverse 11 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_12 : field r25 12 = valueAt ((capsSchedule.drop 20).take 5).reverse 12 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_13 : field r25 13 = valueAt ((capsSchedule.drop 20).take 5).reverse 13 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_14 : field r25 14 = valueAt ((capsSchedule.drop 20).take 5).reverse 14 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_15 : field r25 15 = valueAt ((capsSchedule.drop 20).take 5).reverse 15 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok25 : valid weight 25 r25 := by
  have shape : 20 + ((capsSchedule.drop 20).take 5).length = 25 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 20 ((capsSchedule.drop 20).take 5) r20 r25 (by decide +kernel) ok20 one20
  intro k hk; rw [len25] at hk
  interval_cases k
  · exact edge25_0
  · exact edge25_1
  · exact edge25_2
  · exact edge25_3
  · exact edge25_4
  · exact edge25_5
  · exact edge25_6
  · exact edge25_7
  · exact edge25_8
  · exact edge25_9
  · exact edge25_10
  · exact edge25_11
  · exact edge25_12
  · exact edge25_13
  · exact edge25_14
  · exact edge25_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_0 : List Nat := eval% proposed (capsSchedule.take 30) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_3 : List Nat := eval% proposed (capsSchedule.take 30) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_6 : List Nat := eval% proposed (capsSchedule.take 30) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_9 : List Nat := eval% proposed (capsSchedule.take 30) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_12 : List Nat := eval% proposed (capsSchedule.take 30) 12 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_15 : List Nat := eval% proposed (capsSchedule.take 30) 15 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r30 : List Nat := n30_0 ++ n30_3 ++ n30_6 ++ n30_9 ++ n30_12 ++ n30_15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len30 : r30.length = 16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one30 : field r30 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_0 : field r30 0 = valueAt ((capsSchedule.drop 25).take 5).reverse 0 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_1 : field r30 1 = valueAt ((capsSchedule.drop 25).take 5).reverse 1 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_2 : field r30 2 = valueAt ((capsSchedule.drop 25).take 5).reverse 2 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_3 : field r30 3 = valueAt ((capsSchedule.drop 25).take 5).reverse 3 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_4 : field r30 4 = valueAt ((capsSchedule.drop 25).take 5).reverse 4 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_5 : field r30 5 = valueAt ((capsSchedule.drop 25).take 5).reverse 5 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_6 : field r30 6 = valueAt ((capsSchedule.drop 25).take 5).reverse 6 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_7 : field r30 7 = valueAt ((capsSchedule.drop 25).take 5).reverse 7 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_8 : field r30 8 = valueAt ((capsSchedule.drop 25).take 5).reverse 8 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_9 : field r30 9 = valueAt ((capsSchedule.drop 25).take 5).reverse 9 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_10 : field r30 10 = valueAt ((capsSchedule.drop 25).take 5).reverse 10 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_11 : field r30 11 = valueAt ((capsSchedule.drop 25).take 5).reverse 11 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_12 : field r30 12 = valueAt ((capsSchedule.drop 25).take 5).reverse 12 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_13 : field r30 13 = valueAt ((capsSchedule.drop 25).take 5).reverse 13 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_14 : field r30 14 = valueAt ((capsSchedule.drop 25).take 5).reverse 14 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_15 : field r30 15 = valueAt ((capsSchedule.drop 25).take 5).reverse 15 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok30 : valid weight 30 r30 := by
  have shape : 25 + ((capsSchedule.drop 25).take 5).length = 30 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 25 ((capsSchedule.drop 25).take 5) r25 r30 (by decide +kernel) ok25 one25
  intro k hk; rw [len30] at hk
  interval_cases k
  · exact edge30_0
  · exact edge30_1
  · exact edge30_2
  · exact edge30_3
  · exact edge30_4
  · exact edge30_5
  · exact edge30_6
  · exact edge30_7
  · exact edge30_8
  · exact edge30_9
  · exact edge30_10
  · exact edge30_11
  · exact edge30_12
  · exact edge30_13
  · exact edge30_14
  · exact edge30_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_0 : List Nat := eval% proposed (capsSchedule.take 35) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_3 : List Nat := eval% proposed (capsSchedule.take 35) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_6 : List Nat := eval% proposed (capsSchedule.take 35) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_9 : List Nat := eval% proposed (capsSchedule.take 35) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r35 : List Nat := n35_0 ++ n35_3 ++ n35_6 ++ n35_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len35 : r35.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one35 : field r35 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_0 : field r35 0 = valueAt ((capsSchedule.drop 30).take 5).reverse 0 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_1 : field r35 1 = valueAt ((capsSchedule.drop 30).take 5).reverse 1 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_2 : field r35 2 = valueAt ((capsSchedule.drop 30).take 5).reverse 2 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_3 : field r35 3 = valueAt ((capsSchedule.drop 30).take 5).reverse 3 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_4 : field r35 4 = valueAt ((capsSchedule.drop 30).take 5).reverse 4 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_5 : field r35 5 = valueAt ((capsSchedule.drop 30).take 5).reverse 5 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_6 : field r35 6 = valueAt ((capsSchedule.drop 30).take 5).reverse 6 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_7 : field r35 7 = valueAt ((capsSchedule.drop 30).take 5).reverse 7 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_8 : field r35 8 = valueAt ((capsSchedule.drop 30).take 5).reverse 8 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_9 : field r35 9 = valueAt ((capsSchedule.drop 30).take 5).reverse 9 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_10 : field r35 10 = valueAt ((capsSchedule.drop 30).take 5).reverse 10 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_11 : field r35 11 = valueAt ((capsSchedule.drop 30).take 5).reverse 11 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok35 : valid weight 35 r35 := by
  have shape : 30 + ((capsSchedule.drop 30).take 5).length = 35 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 30 ((capsSchedule.drop 30).take 5) r30 r35 (by decide +kernel) ok30 one30
  intro k hk; rw [len35] at hk
  interval_cases k
  · exact edge35_0
  · exact edge35_1
  · exact edge35_2
  · exact edge35_3
  · exact edge35_4
  · exact edge35_5
  · exact edge35_6
  · exact edge35_7
  · exact edge35_8
  · exact edge35_9
  · exact edge35_10
  · exact edge35_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_0 : List Nat := eval% proposed (capsSchedule.take 40) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_3 : List Nat := eval% proposed (capsSchedule.take 40) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_6 : List Nat := eval% proposed (capsSchedule.take 40) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_9 : List Nat := eval% proposed (capsSchedule.take 40) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r40 : List Nat := n40_0 ++ n40_3 ++ n40_6 ++ n40_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len40 : r40.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one40 : field r40 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_0 : field r40 0 = valueAt ((capsSchedule.drop 35).take 5).reverse 0 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_1 : field r40 1 = valueAt ((capsSchedule.drop 35).take 5).reverse 1 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_2 : field r40 2 = valueAt ((capsSchedule.drop 35).take 5).reverse 2 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_3 : field r40 3 = valueAt ((capsSchedule.drop 35).take 5).reverse 3 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_4 : field r40 4 = valueAt ((capsSchedule.drop 35).take 5).reverse 4 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_5 : field r40 5 = valueAt ((capsSchedule.drop 35).take 5).reverse 5 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_6 : field r40 6 = valueAt ((capsSchedule.drop 35).take 5).reverse 6 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_7 : field r40 7 = valueAt ((capsSchedule.drop 35).take 5).reverse 7 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_8 : field r40 8 = valueAt ((capsSchedule.drop 35).take 5).reverse 8 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_9 : field r40 9 = valueAt ((capsSchedule.drop 35).take 5).reverse 9 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_10 : field r40 10 = valueAt ((capsSchedule.drop 35).take 5).reverse 10 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_11 : field r40 11 = valueAt ((capsSchedule.drop 35).take 5).reverse 11 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok40 : valid weight 40 r40 := by
  have shape : 35 + ((capsSchedule.drop 35).take 5).length = 40 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 35 ((capsSchedule.drop 35).take 5) r35 r40 (by decide +kernel) ok35 one35
  intro k hk; rw [len40] at hk
  interval_cases k
  · exact edge40_0
  · exact edge40_1
  · exact edge40_2
  · exact edge40_3
  · exact edge40_4
  · exact edge40_5
  · exact edge40_6
  · exact edge40_7
  · exact edge40_8
  · exact edge40_9
  · exact edge40_10
  · exact edge40_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_0 : List Nat := eval% proposed (capsSchedule.take 43) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_3 : List Nat := eval% proposed (capsSchedule.take 43) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_6 : List Nat := eval% proposed (capsSchedule.take 43) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_9 : List Nat := eval% proposed (capsSchedule.take 43) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r43 : List Nat := n43_0 ++ n43_3 ++ n43_6 ++ n43_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len43 : r43.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one43 : field r43 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_0 : field r43 0 = valueAt ((capsSchedule.drop 40).take 3).reverse 0 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_1 : field r43 1 = valueAt ((capsSchedule.drop 40).take 3).reverse 1 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_2 : field r43 2 = valueAt ((capsSchedule.drop 40).take 3).reverse 2 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_3 : field r43 3 = valueAt ((capsSchedule.drop 40).take 3).reverse 3 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_4 : field r43 4 = valueAt ((capsSchedule.drop 40).take 3).reverse 4 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_5 : field r43 5 = valueAt ((capsSchedule.drop 40).take 3).reverse 5 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_6 : field r43 6 = valueAt ((capsSchedule.drop 40).take 3).reverse 6 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_7 : field r43 7 = valueAt ((capsSchedule.drop 40).take 3).reverse 7 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_8 : field r43 8 = valueAt ((capsSchedule.drop 40).take 3).reverse 8 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_9 : field r43 9 = valueAt ((capsSchedule.drop 40).take 3).reverse 9 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_10 : field r43 10 = valueAt ((capsSchedule.drop 40).take 3).reverse 10 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_11 : field r43 11 = valueAt ((capsSchedule.drop 40).take 3).reverse 11 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok43 : valid weight 43 r43 := by
  have shape : 40 + ((capsSchedule.drop 40).take 3).length = 43 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 40 ((capsSchedule.drop 40).take 3) r40 r43 (by decide +kernel) ok40 one40
  intro k hk; rw [len43] at hk
  interval_cases k
  · exact edge43_0
  · exact edge43_1
  · exact edge43_2
  · exact edge43_3
  · exact edge43_4
  · exact edge43_5
  · exact edge43_6
  · exact edge43_7
  · exact edge43_8
  · exact edge43_9
  · exact edge43_10
  · exact edge43_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_0 : List Nat := eval% proposed (capsSchedule.take 46) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_3 : List Nat := eval% proposed (capsSchedule.take 46) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_6 : List Nat := eval% proposed (capsSchedule.take 46) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_9 : List Nat := eval% proposed (capsSchedule.take 46) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r46 : List Nat := n46_0 ++ n46_3 ++ n46_6 ++ n46_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len46 : r46.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one46 : field r46 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_0 : field r46 0 = valueAt ((capsSchedule.drop 43).take 3).reverse 0 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_1 : field r46 1 = valueAt ((capsSchedule.drop 43).take 3).reverse 1 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_2 : field r46 2 = valueAt ((capsSchedule.drop 43).take 3).reverse 2 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_3 : field r46 3 = valueAt ((capsSchedule.drop 43).take 3).reverse 3 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_4 : field r46 4 = valueAt ((capsSchedule.drop 43).take 3).reverse 4 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_5 : field r46 5 = valueAt ((capsSchedule.drop 43).take 3).reverse 5 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_6 : field r46 6 = valueAt ((capsSchedule.drop 43).take 3).reverse 6 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_7 : field r46 7 = valueAt ((capsSchedule.drop 43).take 3).reverse 7 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_8 : field r46 8 = valueAt ((capsSchedule.drop 43).take 3).reverse 8 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_9 : field r46 9 = valueAt ((capsSchedule.drop 43).take 3).reverse 9 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_10 : field r46 10 = valueAt ((capsSchedule.drop 43).take 3).reverse 10 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_11 : field r46 11 = valueAt ((capsSchedule.drop 43).take 3).reverse 11 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok46 : valid weight 46 r46 := by
  have shape : 43 + ((capsSchedule.drop 43).take 3).length = 46 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 43 ((capsSchedule.drop 43).take 3) r43 r46 (by decide +kernel) ok43 one43
  intro k hk; rw [len46] at hk
  interval_cases k
  · exact edge46_0
  · exact edge46_1
  · exact edge46_2
  · exact edge46_3
  · exact edge46_4
  · exact edge46_5
  · exact edge46_6
  · exact edge46_7
  · exact edge46_8
  · exact edge46_9
  · exact edge46_10
  · exact edge46_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_0 : List Nat := eval% proposed (capsSchedule.take 49) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_3 : List Nat := eval% proposed (capsSchedule.take 49) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_6 : List Nat := eval% proposed (capsSchedule.take 49) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_9 : List Nat := eval% proposed (capsSchedule.take 49) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r49 : List Nat := n49_0 ++ n49_3 ++ n49_6 ++ n49_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len49 : r49.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one49 : field r49 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_0 : field r49 0 = valueAt ((capsSchedule.drop 46).take 3).reverse 0 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_1 : field r49 1 = valueAt ((capsSchedule.drop 46).take 3).reverse 1 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_2 : field r49 2 = valueAt ((capsSchedule.drop 46).take 3).reverse 2 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_3 : field r49 3 = valueAt ((capsSchedule.drop 46).take 3).reverse 3 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_4 : field r49 4 = valueAt ((capsSchedule.drop 46).take 3).reverse 4 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_5 : field r49 5 = valueAt ((capsSchedule.drop 46).take 3).reverse 5 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_6 : field r49 6 = valueAt ((capsSchedule.drop 46).take 3).reverse 6 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_7 : field r49 7 = valueAt ((capsSchedule.drop 46).take 3).reverse 7 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_8 : field r49 8 = valueAt ((capsSchedule.drop 46).take 3).reverse 8 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_9 : field r49 9 = valueAt ((capsSchedule.drop 46).take 3).reverse 9 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_10 : field r49 10 = valueAt ((capsSchedule.drop 46).take 3).reverse 10 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_11 : field r49 11 = valueAt ((capsSchedule.drop 46).take 3).reverse 11 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok49 : valid weight 49 r49 := by
  have shape : 46 + ((capsSchedule.drop 46).take 3).length = 49 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 46 ((capsSchedule.drop 46).take 3) r46 r49 (by decide +kernel) ok46 one46
  intro k hk; rw [len49] at hk
  interval_cases k
  · exact edge49_0
  · exact edge49_1
  · exact edge49_2
  · exact edge49_3
  · exact edge49_4
  · exact edge49_5
  · exact edge49_6
  · exact edge49_7
  · exact edge49_8
  · exact edge49_9
  · exact edge49_10
  · exact edge49_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_0 : List Nat := eval% proposed (capsSchedule.take 52) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_3 : List Nat := eval% proposed (capsSchedule.take 52) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_6 : List Nat := eval% proposed (capsSchedule.take 52) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_9 : List Nat := eval% proposed (capsSchedule.take 52) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r52 : List Nat := n52_0 ++ n52_3 ++ n52_6 ++ n52_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len52 : r52.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one52 : field r52 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_0 : field r52 0 = valueAt ((capsSchedule.drop 49).take 3).reverse 0 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_1 : field r52 1 = valueAt ((capsSchedule.drop 49).take 3).reverse 1 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_2 : field r52 2 = valueAt ((capsSchedule.drop 49).take 3).reverse 2 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_3 : field r52 3 = valueAt ((capsSchedule.drop 49).take 3).reverse 3 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_4 : field r52 4 = valueAt ((capsSchedule.drop 49).take 3).reverse 4 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_5 : field r52 5 = valueAt ((capsSchedule.drop 49).take 3).reverse 5 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_6 : field r52 6 = valueAt ((capsSchedule.drop 49).take 3).reverse 6 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_7 : field r52 7 = valueAt ((capsSchedule.drop 49).take 3).reverse 7 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_8 : field r52 8 = valueAt ((capsSchedule.drop 49).take 3).reverse 8 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_9 : field r52 9 = valueAt ((capsSchedule.drop 49).take 3).reverse 9 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_10 : field r52 10 = valueAt ((capsSchedule.drop 49).take 3).reverse 10 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_11 : field r52 11 = valueAt ((capsSchedule.drop 49).take 3).reverse 11 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok52 : valid weight 52 r52 := by
  have shape : 49 + ((capsSchedule.drop 49).take 3).length = 52 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 49 ((capsSchedule.drop 49).take 3) r49 r52 (by decide +kernel) ok49 one49
  intro k hk; rw [len52] at hk
  interval_cases k
  · exact edge52_0
  · exact edge52_1
  · exact edge52_2
  · exact edge52_3
  · exact edge52_4
  · exact edge52_5
  · exact edge52_6
  · exact edge52_7
  · exact edge52_8
  · exact edge52_9
  · exact edge52_10
  · exact edge52_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_0 : List Nat := eval% proposed (capsSchedule.take 55) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_3 : List Nat := eval% proposed (capsSchedule.take 55) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_6 : List Nat := eval% proposed (capsSchedule.take 55) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_9 : List Nat := eval% proposed (capsSchedule.take 55) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r55 : List Nat := n55_0 ++ n55_3 ++ n55_6 ++ n55_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len55 : r55.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one55 : field r55 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_0 : field r55 0 = valueAt ((capsSchedule.drop 52).take 3).reverse 0 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_1 : field r55 1 = valueAt ((capsSchedule.drop 52).take 3).reverse 1 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_2 : field r55 2 = valueAt ((capsSchedule.drop 52).take 3).reverse 2 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_3 : field r55 3 = valueAt ((capsSchedule.drop 52).take 3).reverse 3 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_4 : field r55 4 = valueAt ((capsSchedule.drop 52).take 3).reverse 4 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_5 : field r55 5 = valueAt ((capsSchedule.drop 52).take 3).reverse 5 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_6 : field r55 6 = valueAt ((capsSchedule.drop 52).take 3).reverse 6 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_7 : field r55 7 = valueAt ((capsSchedule.drop 52).take 3).reverse 7 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_8 : field r55 8 = valueAt ((capsSchedule.drop 52).take 3).reverse 8 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_9 : field r55 9 = valueAt ((capsSchedule.drop 52).take 3).reverse 9 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_10 : field r55 10 = valueAt ((capsSchedule.drop 52).take 3).reverse 10 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_11 : field r55 11 = valueAt ((capsSchedule.drop 52).take 3).reverse 11 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok55 : valid weight 55 r55 := by
  have shape : 52 + ((capsSchedule.drop 52).take 3).length = 55 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 52 ((capsSchedule.drop 52).take 3) r52 r55 (by decide +kernel) ok52 one52
  intro k hk; rw [len55] at hk
  interval_cases k
  · exact edge55_0
  · exact edge55_1
  · exact edge55_2
  · exact edge55_3
  · exact edge55_4
  · exact edge55_5
  · exact edge55_6
  · exact edge55_7
  · exact edge55_8
  · exact edge55_9
  · exact edge55_10
  · exact edge55_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_0 : List Nat := eval% proposed (capsSchedule.take 58) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_3 : List Nat := eval% proposed (capsSchedule.take 58) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_6 : List Nat := eval% proposed (capsSchedule.take 58) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_9 : List Nat := eval% proposed (capsSchedule.take 58) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r58 : List Nat := n58_0 ++ n58_3 ++ n58_6 ++ n58_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len58 : r58.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one58 : field r58 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_0 : field r58 0 = valueAt ((capsSchedule.drop 55).take 3).reverse 0 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_1 : field r58 1 = valueAt ((capsSchedule.drop 55).take 3).reverse 1 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_2 : field r58 2 = valueAt ((capsSchedule.drop 55).take 3).reverse 2 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_3 : field r58 3 = valueAt ((capsSchedule.drop 55).take 3).reverse 3 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_4 : field r58 4 = valueAt ((capsSchedule.drop 55).take 3).reverse 4 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_5 : field r58 5 = valueAt ((capsSchedule.drop 55).take 3).reverse 5 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_6 : field r58 6 = valueAt ((capsSchedule.drop 55).take 3).reverse 6 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_7 : field r58 7 = valueAt ((capsSchedule.drop 55).take 3).reverse 7 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_8 : field r58 8 = valueAt ((capsSchedule.drop 55).take 3).reverse 8 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_9 : field r58 9 = valueAt ((capsSchedule.drop 55).take 3).reverse 9 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_10 : field r58 10 = valueAt ((capsSchedule.drop 55).take 3).reverse 10 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_11 : field r58 11 = valueAt ((capsSchedule.drop 55).take 3).reverse 11 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok58 : valid weight 58 r58 := by
  have shape : 55 + ((capsSchedule.drop 55).take 3).length = 58 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 55 ((capsSchedule.drop 55).take 3) r55 r58 (by decide +kernel) ok55 one55
  intro k hk; rw [len58] at hk
  interval_cases k
  · exact edge58_0
  · exact edge58_1
  · exact edge58_2
  · exact edge58_3
  · exact edge58_4
  · exact edge58_5
  · exact edge58_6
  · exact edge58_7
  · exact edge58_8
  · exact edge58_9
  · exact edge58_10
  · exact edge58_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_0 : List Nat := eval% proposed (capsSchedule.take 61) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_3 : List Nat := eval% proposed (capsSchedule.take 61) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_6 : List Nat := eval% proposed (capsSchedule.take 61) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_9 : List Nat := eval% proposed (capsSchedule.take 61) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r61 : List Nat := n61_0 ++ n61_3 ++ n61_6 ++ n61_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len61 : r61.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one61 : field r61 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_0 : field r61 0 = valueAt ((capsSchedule.drop 58).take 3).reverse 0 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_1 : field r61 1 = valueAt ((capsSchedule.drop 58).take 3).reverse 1 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_2 : field r61 2 = valueAt ((capsSchedule.drop 58).take 3).reverse 2 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_3 : field r61 3 = valueAt ((capsSchedule.drop 58).take 3).reverse 3 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_4 : field r61 4 = valueAt ((capsSchedule.drop 58).take 3).reverse 4 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_5 : field r61 5 = valueAt ((capsSchedule.drop 58).take 3).reverse 5 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_6 : field r61 6 = valueAt ((capsSchedule.drop 58).take 3).reverse 6 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_7 : field r61 7 = valueAt ((capsSchedule.drop 58).take 3).reverse 7 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_8 : field r61 8 = valueAt ((capsSchedule.drop 58).take 3).reverse 8 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_9 : field r61 9 = valueAt ((capsSchedule.drop 58).take 3).reverse 9 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_10 : field r61 10 = valueAt ((capsSchedule.drop 58).take 3).reverse 10 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_11 : field r61 11 = valueAt ((capsSchedule.drop 58).take 3).reverse 11 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok61 : valid weight 61 r61 := by
  have shape : 58 + ((capsSchedule.drop 58).take 3).length = 61 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 58 ((capsSchedule.drop 58).take 3) r58 r61 (by decide +kernel) ok58 one58
  intro k hk; rw [len61] at hk
  interval_cases k
  · exact edge61_0
  · exact edge61_1
  · exact edge61_2
  · exact edge61_3
  · exact edge61_4
  · exact edge61_5
  · exact edge61_6
  · exact edge61_7
  · exact edge61_8
  · exact edge61_9
  · exact edge61_10
  · exact edge61_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_0 : List Nat := eval% proposed (capsSchedule.take 63) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_3 : List Nat := eval% proposed (capsSchedule.take 63) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_6 : List Nat := eval% proposed (capsSchedule.take 63) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_9 : List Nat := eval% proposed (capsSchedule.take 63) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r63 : List Nat := n63_0 ++ n63_3 ++ n63_6 ++ n63_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len63 : r63.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one63 : field r63 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_0 : field r63 0 = valueAt ((capsSchedule.drop 61).take 2).reverse 0 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_1 : field r63 1 = valueAt ((capsSchedule.drop 61).take 2).reverse 1 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_2 : field r63 2 = valueAt ((capsSchedule.drop 61).take 2).reverse 2 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_3 : field r63 3 = valueAt ((capsSchedule.drop 61).take 2).reverse 3 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_4 : field r63 4 = valueAt ((capsSchedule.drop 61).take 2).reverse 4 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_5 : field r63 5 = valueAt ((capsSchedule.drop 61).take 2).reverse 5 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_6 : field r63 6 = valueAt ((capsSchedule.drop 61).take 2).reverse 6 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_7 : field r63 7 = valueAt ((capsSchedule.drop 61).take 2).reverse 7 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_8 : field r63 8 = valueAt ((capsSchedule.drop 61).take 2).reverse 8 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_9 : field r63 9 = valueAt ((capsSchedule.drop 61).take 2).reverse 9 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_10 : field r63 10 = valueAt ((capsSchedule.drop 61).take 2).reverse 10 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_11 : field r63 11 = valueAt ((capsSchedule.drop 61).take 2).reverse 11 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok63 : valid weight 63 r63 := by
  have shape : 61 + ((capsSchedule.drop 61).take 2).length = 63 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 61 ((capsSchedule.drop 61).take 2) r61 r63 (by decide +kernel) ok61 one61
  intro k hk; rw [len63] at hk
  interval_cases k
  · exact edge63_0
  · exact edge63_1
  · exact edge63_2
  · exact edge63_3
  · exact edge63_4
  · exact edge63_5
  · exact edge63_6
  · exact edge63_7
  · exact edge63_8
  · exact edge63_9
  · exact edge63_10
  · exact edge63_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage43 : StageGood 43 := stage_from ok43 one43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage59 : StageGood 59 := stage_from ok58 one58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage60 : StageGood 60 := stage_from ok58 one58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage61 : StageGood 61 := stage_from ok61 one61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage62 : StageGood 62 := stage_from ok61 one61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage63 : StageGood 63 := stage_from ok63 one63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage64 : StageGood 64 := stage_from ok63 one63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourthSuffixBank.Cert

namespace FourthQuotientCount.DAG.Audit.NoeLowerTails
open Finset Data Broad
def starts : List Band := [⟨43,11,1796974,30358099⟩,
⟨59,11,1796974,153957533⟩,
⟨60,11,1796974,171888318⟩,
⟨61,11,1796974,186235927⟩,
⟨62,11,1796974,202931593⟩,
⟨63,10,2094317,185392425⟩,
⟨63,11,1796974,220000000⟩,
⟨64,9,4125174,166658874⟩,
⟨64,10,2094317,205484133⟩,
⟨43,32,28746962,57308087⟩,
⟨59,48,193047592,345208151⟩,
⟨60,49,212128782,382220126⟩,
⟨61,50,236760139,421199092⟩,
⟨62,51,260055827,461190446⟩,
⟨63,53,319670158,502968266⟩,
⟨63,52,285062583,503265609⟩,
⟨64,55,388418762,550952462⟩,
⟨64,54,349593503,552983319⟩]

private theorem original43_11 : Good weight ⟨43,11,1796974,30358099⟩ :=
  FourthSuffixBank.Cert.stage43 (11,1796974,30358099) (by decide +kernel)
private theorem original59_11 : Good weight ⟨59,11,1796974,153957533⟩ :=
  FourthSuffixBank.Cert.stage59 (11,1796974,153957533) (by decide +kernel)
private theorem original60_11 : Good weight ⟨60,11,1796974,171888318⟩ :=
  FourthSuffixBank.Cert.stage60 (11,1796974,171888318) (by decide +kernel)
private theorem original61_11 : Good weight ⟨61,11,1796974,186235927⟩ :=
  FourthSuffixBank.Cert.stage61 (11,1796974,186235927) (by decide +kernel)
private theorem original62_11 : Good weight ⟨62,11,1796974,202931593⟩ :=
  FourthSuffixBank.Cert.stage62 (11,1796974,202931593) (by decide +kernel)
private theorem original63_10 : Good weight ⟨63,10,2094317,185392425⟩ :=
  FourthSuffixBank.Cert.stage63 (10,2094317,185392425) (by decide +kernel)
private theorem original63_11 : Good weight ⟨63,11,1796974,220000000⟩ :=
  FourthSuffixBank.Cert.stage63 (11,1796974,220000000) (by decide +kernel)
private theorem original64_9 : Good weight ⟨64,9,4125174,166658874⟩ :=
  FourthSuffixBank.Cert.stage64 (9,4125174,166658874) (by decide +kernel)
private theorem original64_10 : Good weight ⟨64,10,2094317,205484133⟩ :=
  FourthSuffixBank.Cert.stage64 (10,2094317,205484133) (by decide +kernel)

theorem seeds_good : ∀ w∈starts, Good weight w := by
  intro w member
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact original43_11
  · exact original59_11
  · exact original60_11
  · exact original61_11
  · exact original62_11
  · exact original63_10
  · exact original63_11
  · exact original64_9
  · exact original64_10
  · have h : ⟨43,32,28746962,57308087⟩ = flip weight ⟨43,11,1796974,30358099⟩ := by decide +kernel
    rw [h]
    exact flip_good original43_11
  · have h : ⟨59,48,193047592,345208151⟩ = flip weight ⟨59,11,1796974,153957533⟩ := by decide +kernel
    rw [h]
    exact flip_good original59_11
  · have h : ⟨60,49,212128782,382220126⟩ = flip weight ⟨60,11,1796974,171888318⟩ := by decide +kernel
    rw [h]
    exact flip_good original60_11
  · have h : ⟨61,50,236760139,421199092⟩ = flip weight ⟨61,11,1796974,186235927⟩ := by decide +kernel
    rw [h]
    exact flip_good original61_11
  · have h : ⟨62,51,260055827,461190446⟩ = flip weight ⟨62,11,1796974,202931593⟩ := by decide +kernel
    rw [h]
    exact flip_good original62_11
  · have h : ⟨63,53,319670158,502968266⟩ = flip weight ⟨63,10,2094317,185392425⟩ := by decide +kernel
    rw [h]
    exact flip_good original63_10
  · have h : ⟨63,52,285062583,503265609⟩ = flip weight ⟨63,11,1796974,220000000⟩ := by decide +kernel
    rw [h]
    exact flip_good original63_11
  · have h : ⟨64,55,388418762,550952462⟩ = flip weight ⟨64,9,4125174,166658874⟩ := by decide +kernel
    rw [h]
    exact flip_good original64_9
  · have h : ⟨64,54,349593503,552983319⟩ = flip weight ⟨64,10,2094317,205484133⟩ := by decide +kernel
    rw [h]
    exact flip_good original64_10

def rows42 : Row := []
theorem checks42 : RowGood weight 42 rows42 := by
  intro k I h
  simp [rows42] at h
end FourthQuotientCount.DAG.Audit.NoeLowerTails


namespace FourthQuotientCount.DAG.Audit.NoeLowerTails
open Finset Data Broad
def rows43 : Row := eval% (advanceRow weight starts 42 rows42)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks43 : RowGood weight 43 rows43 :=
  (show rows43 = advanceRow weight starts 42 rows42 by decide +kernel).symm ▸ advanceRow_good seeds_good checks42
def rows44 : Row := eval% (advanceRow weight starts 43 rows43)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks44 : RowGood weight 44 rows44 :=
  (show rows44 = advanceRow weight starts 43 rows43 by decide +kernel).symm ▸ advanceRow_good seeds_good checks43
def rows45 : Row := eval% (advanceRow weight starts 44 rows44)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks45 : RowGood weight 45 rows45 :=
  (show rows45 = advanceRow weight starts 44 rows44 by decide +kernel).symm ▸ advanceRow_good seeds_good checks44
def rows46 : Row := eval% (advanceRow weight starts 45 rows45)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks46 : RowGood weight 46 rows46 :=
  (show rows46 = advanceRow weight starts 45 rows45 by decide +kernel).symm ▸ advanceRow_good seeds_good checks45
def rows47 : Row := eval% (advanceRow weight starts 46 rows46)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks47 : RowGood weight 47 rows47 :=
  (show rows47 = advanceRow weight starts 46 rows46 by decide +kernel).symm ▸ advanceRow_good seeds_good checks46
def rows48 : Row := eval% (advanceRow weight starts 47 rows47)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks48 : RowGood weight 48 rows48 :=
  (show rows48 = advanceRow weight starts 47 rows47 by decide +kernel).symm ▸ advanceRow_good seeds_good checks47
def rows49 : Row := eval% (advanceRow weight starts 48 rows48)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks49 : RowGood weight 49 rows49 :=
  (show rows49 = advanceRow weight starts 48 rows48 by decide +kernel).symm ▸ advanceRow_good seeds_good checks48
def rows50 : Row := eval% (advanceRow weight starts 49 rows49)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks50 : RowGood weight 50 rows50 :=
  (show rows50 = advanceRow weight starts 49 rows49 by decide +kernel).symm ▸ advanceRow_good seeds_good checks49
def rows51 : Row := eval% (advanceRow weight starts 50 rows50)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks51 : RowGood weight 51 rows51 :=
  (show rows51 = advanceRow weight starts 50 rows50 by decide +kernel).symm ▸ advanceRow_good seeds_good checks50
def rows52 : Row := eval% (advanceRow weight starts 51 rows51)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks52 : RowGood weight 52 rows52 :=
  (show rows52 = advanceRow weight starts 51 rows51 by decide +kernel).symm ▸ advanceRow_good seeds_good checks51
end FourthQuotientCount.DAG.Audit.NoeLowerTails


namespace FourthQuotientCount.DAG.Audit.NoeLowerTails
open Finset Data Broad
def rows53 : Row := eval% (advanceRow weight starts 52 rows52)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks53 : RowGood weight 53 rows53 :=
  (show rows53 = advanceRow weight starts 52 rows52 by decide +kernel).symm ▸ advanceRow_good seeds_good checks52
def rows54 : Row := eval% (advanceRow weight starts 53 rows53)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks54 : RowGood weight 54 rows54 :=
  (show rows54 = advanceRow weight starts 53 rows53 by decide +kernel).symm ▸ advanceRow_good seeds_good checks53
def rows55 : Row := eval% (advanceRow weight starts 54 rows54)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks55 : RowGood weight 55 rows55 :=
  (show rows55 = advanceRow weight starts 54 rows54 by decide +kernel).symm ▸ advanceRow_good seeds_good checks54
def rows56 : Row := eval% (advanceRow weight starts 55 rows55)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks56 : RowGood weight 56 rows56 :=
  (show rows56 = advanceRow weight starts 55 rows55 by decide +kernel).symm ▸ advanceRow_good seeds_good checks55
def rows57 : Row := eval% (advanceRow weight starts 56 rows56)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks57 : RowGood weight 57 rows57 :=
  (show rows57 = advanceRow weight starts 56 rows56 by decide +kernel).symm ▸ advanceRow_good seeds_good checks56
def rows58 : Row := eval% (advanceRow weight starts 57 rows57)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks58 : RowGood weight 58 rows58 :=
  (show rows58 = advanceRow weight starts 57 rows57 by decide +kernel).symm ▸ advanceRow_good seeds_good checks57
def rows59 : Row := eval% (advanceRow weight starts 58 rows58)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks59 : RowGood weight 59 rows59 :=
  (show rows59 = advanceRow weight starts 58 rows58 by decide +kernel).symm ▸ advanceRow_good seeds_good checks58
def rows60 : Row := eval% (advanceRow weight starts 59 rows59)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks60 : RowGood weight 60 rows60 :=
  (show rows60 = advanceRow weight starts 59 rows59 by decide +kernel).symm ▸ advanceRow_good seeds_good checks59
def rows61 : Row := eval% (advanceRow weight starts 60 rows60)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks61 : RowGood weight 61 rows61 :=
  (show rows61 = advanceRow weight starts 60 rows60 by decide +kernel).symm ▸ advanceRow_good seeds_good checks60
def rows62 : Row := eval% (advanceRow weight starts 61 rows61)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks62 : RowGood weight 62 rows62 :=
  (show rows62 = advanceRow weight starts 61 rows61 by decide +kernel).symm ▸ advanceRow_good seeds_good checks61
end FourthQuotientCount.DAG.Audit.NoeLowerTails


namespace FourthQuotientCount.DAG.Audit.NoeLowerTails
open Finset Data Broad
def rows63 : Row := eval% (advanceRow weight starts 62 rows62)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks63 : RowGood weight 63 rows63 :=
  (show rows63 = advanceRow weight starts 62 rows62 by decide +kernel).symm ▸ advanceRow_good seeds_good checks62
def rows64 : Row := eval% (advanceRow weight starts 63 rows63)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks64 : RowGood weight 64 rows64 :=
  (show rows64 = advanceRow weight starts 63 rows63 by decide +kernel).symm ▸ advanceRow_good seeds_good checks63
def rows65 : Row := eval% (advanceRow weight starts 64 rows64)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks65 : RowGood weight 65 rows65 :=
  (show rows65 = advanceRow weight starts 64 rows64 by decide +kernel).symm ▸ advanceRow_good seeds_good checks64
def rows66 : Row := eval% (advanceRow weight starts 65 rows65)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks66 : RowGood weight 66 rows66 :=
  (show rows66 = advanceRow weight starts 65 rows65 by decide +kernel).symm ▸ advanceRow_good seeds_good checks65
def rows67 : Row := eval% (advanceRow weight starts 66 rows66)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks67 : RowGood weight 67 rows67 :=
  (show rows67 = advanceRow weight starts 66 rows66 by decide +kernel).symm ▸ advanceRow_good seeds_good checks66
def rows68 : Row := eval% (advanceRow weight starts 67 rows67)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks68 : RowGood weight 68 rows68 :=
  (show rows68 = advanceRow weight starts 67 rows67 by decide +kernel).symm ▸ advanceRow_good seeds_good checks67
def rows69 : Row := eval% (advanceRow weight starts 68 rows68)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks69 : RowGood weight 69 rows69 :=
  (show rows69 = advanceRow weight starts 68 rows68 by decide +kernel).symm ▸ advanceRow_good seeds_good checks68
def rows70 : Row := eval% (advanceRow weight starts 69 rows69)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks70 : RowGood weight 70 rows70 :=
  (show rows70 = advanceRow weight starts 69 rows69 by decide +kernel).symm ▸ advanceRow_good seeds_good checks69
def rows71 : Row := eval% (advanceRow weight starts 70 rows70)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks71 : RowGood weight 71 rows71 :=
  (show rows71 = advanceRow weight starts 70 rows70 by decide +kernel).symm ▸ advanceRow_good seeds_good checks70
def rows72 : Row := eval% (advanceRow weight starts 71 rows71)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks72 : RowGood weight 72 rows72 :=
  (show rows72 = advanceRow weight starts 71 rows71 by decide +kernel).symm ▸ advanceRow_good seeds_good checks71
end FourthQuotientCount.DAG.Audit.NoeLowerTails


namespace FourthQuotientCount.DAG.Audit.NoeLowerTails
open Finset Data Broad
def rows73 : Row := eval% (advanceRow weight starts 72 rows72)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks73 : RowGood weight 73 rows73 :=
  (show rows73 = advanceRow weight starts 72 rows72 by decide +kernel).symm ▸ advanceRow_good seeds_good checks72
def rows74 : Row := eval% (advanceRow weight starts 73 rows73)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks74 : RowGood weight 74 rows74 :=
  (show rows74 = advanceRow weight starts 73 rows73 by decide +kernel).symm ▸ advanceRow_good seeds_good checks73
def rows75 : Row := eval% (advanceRow weight starts 74 rows74)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks75 : RowGood weight 75 rows75 :=
  (show rows75 = advanceRow weight starts 74 rows74 by decide +kernel).symm ▸ advanceRow_good seeds_good checks74
def rows76 : Row := eval% (advanceRow weight starts 75 rows75)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks76 : RowGood weight 76 rows76 :=
  (show rows76 = advanceRow weight starts 75 rows75 by decide +kernel).symm ▸ advanceRow_good seeds_good checks75
def rows77 : Row := eval% (advanceRow weight starts 76 rows76)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks77 : RowGood weight 77 rows77 :=
  (show rows77 = advanceRow weight starts 76 rows76 by decide +kernel).symm ▸ advanceRow_good seeds_good checks76
def rows78 : Row := eval% (advanceRow weight starts 77 rows77)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks78 : RowGood weight 78 rows78 :=
  (show rows78 = advanceRow weight starts 77 rows77 by decide +kernel).symm ▸ advanceRow_good seeds_good checks77
def rows79 : Row := eval% (advanceRow weight starts 78 rows78)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks79 : RowGood weight 79 rows79 :=
  (show rows79 = advanceRow weight starts 78 rows78 by decide +kernel).symm ▸ advanceRow_good seeds_good checks78
end FourthQuotientCount.DAG.Audit.NoeLowerTails


namespace FourthQuotientCount.DAG.Audit.NoeLowerTails
open Finset Data Broad
def width (i : ℕ) := ([193047592,212128782,236760139,260055827,285062583,319670158,349593503,388418762] : List ℕ)[i]?.getD 0
private def covered (i : ℕ) := (rows79[48+i]?.getD []).any (fun ab => decide (ab.1≤width i ∧ 1417710523≤ab.2))
set_option maxRecDepth 8000 in
private theorem table : ∀ i∈range 8, covered i=true := by decide +kernel

theorem reach {i q : ℕ} (hi : i<8) (lo : width i≤q) (upper : q≤1417710523) :
    Reach weight (range 79) (48+i) q := by
  obtain ⟨ab,hmem,h⟩ := List.any_eq_true.mp (table i (mem_range.mpr hi))
  have ok : ab.1≤width i ∧ 1417710523≤ab.2 := of_decide_eq_true h
  exact checks79 _ ab hmem q (by change ab.1≤q; omega) (by change q≤ab.2; omega)

private def smallPrimeFlag (n : ℕ) : Bool :=
  decide (7 ≤ n) && (List.range 19).all (fun j => decide (n=j+2 ∨ n%(j+2)≠0))

private theorem flag_ok {n : ℕ} (hn : n<441) : smallPrimeFlag n=true ↔ 7≤n ∧ n.Prime := by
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


private def primeCheck (i : ℕ) : Bool :=
  let p:=atPrime i
  decide (p<441 ∧ p≤421 ∧ p^4=240*weight i+1) && smallPrimeFlag p
set_option maxRecDepth 4000 in
private theorem primeTable : ∀ i∈range 79, primeCheck i=true := by decide +kernel
private theorem primeOK (i : ℕ) (hi : i<79) : (atPrime i).Prime ∧ 7≤atPrime i ∧ atPrime i≤421 ∧ (atPrime i)^4=240*weight i+1 := by
  have good := primeTable i (mem_range.mpr hi)
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq] at good
  have f := (flag_ok good.1.1).mp good.2
  exact ⟨f.2,f.1,good.1.2⟩
set_option maxRecDepth 4000 in
private theorem sortedTable : ∀ i∈range 78, atPrime i<atPrime (i+1) := by decide +kernel
private theorem injective {i j : ℕ} (hi : i<79) (hj : j<79) (same : atPrime i=atPrime j) : i=j := by
  have mono : StrictMono (fun t : Fin 79 => atPrime t.val) := Fin.strictMono_iff_lt_succ.mpr
    (fun t => sortedTable t.val (mem_range.mpr t.isLt))
  have eq : (⟨i,hi⟩ : Fin 79) = ⟨j,hj⟩ := mono.injective same
  exact congrArg Fin.val eq
private theorem trueRep {k q e : ℕ} (res : Reach weight (range 79) k q) (small : allowed e) :
    OMA.S_oeis_a121571.Rep (240*q+k+e) := by
  obtain ⟨s,sub,total⟩ := indexed_sum (N:=79) (C:=421) (by decide) primeOK
    (fun _ hi _ hj same => injective hi hj same) res small (by decide)
  exact ⟨s,fun p hp=>Nat.prime_of_mem_primesLE (sub hp),total⟩

private def publicWidth (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,193047592,212128782,236760139,260055827,285062583,319670158,349593503,388418762] : List ℕ)[r]?.getD 0
set_option maxRecDepth 10000 in
private theorem active : ∀ r ∈ range 240, decide (publicWidth r=0 ∨
    (145≤r ∧ r≤152 ∧ publicWidth r=width (r-145)))=true := by decide +kernel

theorem complete : OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H1 := by
  intro r q hr
  change 0 < publicWidth r → publicWidth r ≤ q → 240*q+r ≤ 340250525752 → OMA.S_oeis_a121571.Rep (240*q+r)
  intro nonempty lower upper
  have parts := of_decide_eq_true (active r (mem_range.mpr hr))
  rcases parts with empty | ⟨first, last, cut⟩
  · omega
  · have found := trueRep (reach (i:=r-145) (q:=q) (by omega) (by omega) (by omega)) (e:=97) (by decide)
    rw [show 240*q+r=240*q+(48+(r-145))+97 by omega]
    exact found
end FourthQuotientCount.DAG.Audit.NoeLowerTails


theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H1 := FourthQuotientCount.DAG.Audit.NoeLowerTails.complete

