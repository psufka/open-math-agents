import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import Mathlib.Tactic.Eval
/-!
# Sums of distinct prime fourth powers in the finite range of A121571

The quotient of a prime fourth power by 240 is used as a subset-sum weight.
Two fixed-cardinality intervals and their complements start the calculation.
For each new prime and cardinality, the intervals from skipping and taking
the prime are merged where they overlap or meet. The two widest intervals
are retained. Lean checks each transition and verifies coverage for all 240
residues after adjoining subsets of the small primes 2, 3 and 5.
-/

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

namespace FourthQuotientCount.DAG.Audit.Data.Central
abbrev wt := FourthQuotientCount.DAG.Audit.Data.weight
end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v1_1 := mixPlain 0 1 (wt 0)
theorem h1_1 : CellOK wt 1 1 v1_1 := cell_step_plain wt 0 0 0 1 (cell_empty wt 0 1) (cell_unit wt 0)
def v2_1 := mixPlain v1_1 1 (wt 1)
theorem h2_1 : CellOK wt 2 1 v2_1 := cell_step_plain wt 1 0 v1_1 1 h1_1 (cell_unit wt 1)
def v2_2 := mixPlain 0 v1_1 (wt 1)
theorem h2_2 : CellOK wt 2 2 v2_2 := cell_step_plain wt 1 1 0 v1_1 (cell_empty wt 1 2) h1_1
def v3_1 := mixPlain v2_1 1 (wt 2)
theorem h3_1 : CellOK wt 3 1 v3_1 := cell_step_plain wt 2 0 v2_1 1 h2_1 (cell_unit wt 2)
def v3_2 := mixPlain v2_2 v2_1 (wt 2)
theorem h3_2 : CellOK wt 3 2 v3_2 := cell_step_plain wt 2 1 v2_2 v2_1 h2_2 h2_1
def v3_3 := mixPlain 0 v2_2 (wt 2)
theorem h3_3 : CellOK wt 3 3 v3_3 := cell_step_plain wt 2 2 0 v2_2 (cell_empty wt 2 3) h2_2
def v4_1 := mixPlain v3_1 1 (wt 3)
theorem h4_1 : CellOK wt 4 1 v4_1 := cell_step_plain wt 3 0 v3_1 1 h3_1 (cell_unit wt 3)
def v4_2 := mixPlain v3_2 v3_1 (wt 3)
theorem h4_2 : CellOK wt 4 2 v4_2 := cell_step_plain wt 3 1 v3_2 v3_1 h3_2 h3_1
def v4_3 := mixPlain v3_3 v3_2 (wt 3)
theorem h4_3 : CellOK wt 4 3 v4_3 := cell_step_plain wt 3 2 v3_3 v3_2 h3_3 h3_2
def v4_4 := mixPlain 0 v3_3 (wt 3)
theorem h4_4 : CellOK wt 4 4 v4_4 := cell_step_plain wt 3 3 0 v3_3 (cell_empty wt 3 4) h3_3
def v5_1 := mixPlain v4_1 1 (wt 4)
theorem h5_1 : CellOK wt 5 1 v5_1 := cell_step_plain wt 4 0 v4_1 1 h4_1 (cell_unit wt 4)
def v5_2 := mixPlain v4_2 v4_1 (wt 4)
theorem h5_2 : CellOK wt 5 2 v5_2 := cell_step_plain wt 4 1 v4_2 v4_1 h4_2 h4_1
def v5_3 := mixPlain v4_3 v4_2 (wt 4)
theorem h5_3 : CellOK wt 5 3 v5_3 := cell_step_plain wt 4 2 v4_3 v4_2 h4_3 h4_2
def v5_4 := mixPlain v4_4 v4_3 (wt 4)
theorem h5_4 : CellOK wt 5 4 v5_4 := cell_step_plain wt 4 3 v4_4 v4_3 h4_4 h4_3
def v5_5 := mixPlain 0 v4_4 (wt 4)
theorem h5_5 : CellOK wt 5 5 v5_5 := cell_step_plain wt 4 4 0 v4_4 (cell_empty wt 4 5) h4_4
def v6_1 := mixPlain v5_1 1 (wt 5)
theorem h6_1 : CellOK wt 6 1 v6_1 := cell_step_plain wt 5 0 v5_1 1 h5_1 (cell_unit wt 5)
def v6_2 := mixPlain v5_2 v5_1 (wt 5)
theorem h6_2 : CellOK wt 6 2 v6_2 := cell_step_plain wt 5 1 v5_2 v5_1 h5_2 h5_1
def v6_3 := mixPlain v5_3 v5_2 (wt 5)
theorem h6_3 : CellOK wt 6 3 v6_3 := cell_step_plain wt 5 2 v5_3 v5_2 h5_3 h5_2
def v6_4 := mixPlain v5_4 v5_3 (wt 5)
theorem h6_4 : CellOK wt 6 4 v6_4 := cell_step_plain wt 5 3 v5_4 v5_3 h5_4 h5_3
def v6_5 := mixPlain v5_5 v5_4 (wt 5)
theorem h6_5 : CellOK wt 6 5 v6_5 := cell_step_plain wt 5 4 v5_5 v5_4 h5_5 h5_4
def v6_6 := mixPlain 0 v5_5 (wt 5)
theorem h6_6 : CellOK wt 6 6 v6_6 := cell_step_plain wt 5 5 0 v5_5 (cell_empty wt 5 6) h5_5
def v7_1 := mixPlain v6_1 1 (wt 6)
theorem h7_1 : CellOK wt 7 1 v7_1 := cell_step_plain wt 6 0 v6_1 1 h6_1 (cell_unit wt 6)
def v7_2 := mixPlain v6_2 v6_1 (wt 6)
theorem h7_2 : CellOK wt 7 2 v7_2 := cell_step_plain wt 6 1 v6_2 v6_1 h6_2 h6_1
def v7_3 := mixPlain v6_3 v6_2 (wt 6)
theorem h7_3 : CellOK wt 7 3 v7_3 := cell_step_plain wt 6 2 v6_3 v6_2 h6_3 h6_2
def v7_4 := mixPlain v6_4 v6_3 (wt 6)
theorem h7_4 : CellOK wt 7 4 v7_4 := cell_step_plain wt 6 3 v6_4 v6_3 h6_4 h6_3
def v7_5 := mixPlain v6_5 v6_4 (wt 6)
theorem h7_5 : CellOK wt 7 5 v7_5 := cell_step_plain wt 6 4 v6_5 v6_4 h6_5 h6_4
def v7_6 := mixPlain v6_6 v6_5 (wt 6)
theorem h7_6 : CellOK wt 7 6 v7_6 := cell_step_plain wt 6 5 v6_6 v6_5 h6_6 h6_5
def v7_7 := mixPlain 0 v6_6 (wt 6)
theorem h7_7 : CellOK wt 7 7 v7_7 := cell_step_plain wt 6 6 0 v6_6 (cell_empty wt 6 7) h6_6
def v8_1 := mixPlain v7_1 1 (wt 7)
theorem h8_1 : CellOK wt 8 1 v8_1 := cell_step_plain wt 7 0 v7_1 1 h7_1 (cell_unit wt 7)
def v8_2 := mixPlain v7_2 v7_1 (wt 7)
theorem h8_2 : CellOK wt 8 2 v8_2 := cell_step_plain wt 7 1 v7_2 v7_1 h7_2 h7_1
def v8_3 := mixPlain v7_3 v7_2 (wt 7)
theorem h8_3 : CellOK wt 8 3 v8_3 := cell_step_plain wt 7 2 v7_3 v7_2 h7_3 h7_2
def v8_4 := mixPlain v7_4 v7_3 (wt 7)
theorem h8_4 : CellOK wt 8 4 v8_4 := cell_step_plain wt 7 3 v7_4 v7_3 h7_4 h7_3
def v8_5 := mixPlain v7_5 v7_4 (wt 7)
theorem h8_5 : CellOK wt 8 5 v8_5 := cell_step_plain wt 7 4 v7_5 v7_4 h7_5 h7_4
def v8_6 := mixPlain v7_6 v7_5 (wt 7)
theorem h8_6 : CellOK wt 8 6 v8_6 := cell_step_plain wt 7 5 v7_6 v7_5 h7_6 h7_5
def v8_7 := mixPlain v7_7 v7_6 (wt 7)
theorem h8_7 : CellOK wt 8 7 v8_7 := cell_step_plain wt 7 6 v7_7 v7_6 h7_7 h7_6
def v8_8 := mixPlain 0 v7_7 (wt 7)
theorem h8_8 : CellOK wt 8 8 v8_8 := cell_step_plain wt 7 7 0 v7_7 (cell_empty wt 7 8) h7_7
def v9_1 := mixPlain v8_1 1 (wt 8)
theorem h9_1 : CellOK wt 9 1 v9_1 := cell_step_plain wt 8 0 v8_1 1 h8_1 (cell_unit wt 8)
def v9_2 := mixPlain v8_2 v8_1 (wt 8)
theorem h9_2 : CellOK wt 9 2 v9_2 := cell_step_plain wt 8 1 v8_2 v8_1 h8_2 h8_1
def v9_3 := mixPlain v8_3 v8_2 (wt 8)
theorem h9_3 : CellOK wt 9 3 v9_3 := cell_step_plain wt 8 2 v8_3 v8_2 h8_3 h8_2
def v9_4 := mixPlain v8_4 v8_3 (wt 8)
theorem h9_4 : CellOK wt 9 4 v9_4 := cell_step_plain wt 8 3 v8_4 v8_3 h8_4 h8_3
def v9_5 := mixPlain v8_5 v8_4 (wt 8)
theorem h9_5 : CellOK wt 9 5 v9_5 := cell_step_plain wt 8 4 v8_5 v8_4 h8_5 h8_4
def v9_6 := mixPlain v8_6 v8_5 (wt 8)
theorem h9_6 : CellOK wt 9 6 v9_6 := cell_step_plain wt 8 5 v8_6 v8_5 h8_6 h8_5
def v9_7 := mixPlain v8_7 v8_6 (wt 8)
theorem h9_7 : CellOK wt 9 7 v9_7 := cell_step_plain wt 8 6 v8_7 v8_6 h8_7 h8_6
def v9_8 := mixPlain v8_8 v8_7 (wt 8)
theorem h9_8 : CellOK wt 9 8 v9_8 := cell_step_plain wt 8 7 v8_8 v8_7 h8_8 h8_7
def v9_9 := mixPlain 0 v8_8 (wt 8)
theorem h9_9 : CellOK wt 9 9 v9_9 := cell_step_plain wt 8 8 0 v8_8 (cell_empty wt 8 9) h8_8
def v10_1 := mixPlain v9_1 1 (wt 9)
theorem h10_1 : CellOK wt 10 1 v10_1 := cell_step_plain wt 9 0 v9_1 1 h9_1 (cell_unit wt 9)
def v10_2 := mixPlain v9_2 v9_1 (wt 9)
theorem h10_2 : CellOK wt 10 2 v10_2 := cell_step_plain wt 9 1 v9_2 v9_1 h9_2 h9_1
def v10_3 := mixPlain v9_3 v9_2 (wt 9)
theorem h10_3 : CellOK wt 10 3 v10_3 := cell_step_plain wt 9 2 v9_3 v9_2 h9_3 h9_2
def v10_4 := mixPlain v9_4 v9_3 (wt 9)
theorem h10_4 : CellOK wt 10 4 v10_4 := cell_step_plain wt 9 3 v9_4 v9_3 h9_4 h9_3
def v10_5 := mixPlain v9_5 v9_4 (wt 9)
theorem h10_5 : CellOK wt 10 5 v10_5 := cell_step_plain wt 9 4 v9_5 v9_4 h9_5 h9_4
def v10_6 := mixPlain v9_6 v9_5 (wt 9)
theorem h10_6 : CellOK wt 10 6 v10_6 := cell_step_plain wt 9 5 v9_6 v9_5 h9_6 h9_5
def v10_7 := mixPlain v9_7 v9_6 (wt 9)
theorem h10_7 : CellOK wt 10 7 v10_7 := cell_step_plain wt 9 6 v9_7 v9_6 h9_7 h9_6
def v10_8 := mixPlain v9_8 v9_7 (wt 9)
theorem h10_8 : CellOK wt 10 8 v10_8 := cell_step_plain wt 9 7 v9_8 v9_7 h9_8 h9_7
def v10_9 := mixPlain v9_9 v9_8 (wt 9)
theorem h10_9 : CellOK wt 10 9 v10_9 := cell_step_plain wt 9 8 v9_9 v9_8 h9_9 h9_8
def v10_10 := mixPlain 0 v9_9 (wt 9)
theorem h10_10 : CellOK wt 10 10 v10_10 := cell_step_plain wt 9 9 0 v9_9 (cell_empty wt 9 10) h9_9
def v11_1 := mixPlain v10_1 1 (wt 10)
theorem h11_1 : CellOK wt 11 1 v11_1 := cell_step_plain wt 10 0 v10_1 1 h10_1 (cell_unit wt 10)
def v11_2 := mixPlain v10_2 v10_1 (wt 10)
theorem h11_2 : CellOK wt 11 2 v11_2 := cell_step_plain wt 10 1 v10_2 v10_1 h10_2 h10_1
def v11_3 := mixPlain v10_3 v10_2 (wt 10)
theorem h11_3 : CellOK wt 11 3 v11_3 := cell_step_plain wt 10 2 v10_3 v10_2 h10_3 h10_2
def v11_4 := mixPlain v10_4 v10_3 (wt 10)
theorem h11_4 : CellOK wt 11 4 v11_4 := cell_step_plain wt 10 3 v10_4 v10_3 h10_4 h10_3
def v11_5 := mixPlain v10_5 v10_4 (wt 10)
theorem h11_5 : CellOK wt 11 5 v11_5 := cell_step_plain wt 10 4 v10_5 v10_4 h10_5 h10_4
def v11_6 := mixPlain v10_6 v10_5 (wt 10)
theorem h11_6 : CellOK wt 11 6 v11_6 := cell_step_plain wt 10 5 v10_6 v10_5 h10_6 h10_5
def v11_7 := mixPlain v10_7 v10_6 (wt 10)
theorem h11_7 : CellOK wt 11 7 v11_7 := cell_step_plain wt 10 6 v10_7 v10_6 h10_7 h10_6
def v11_8 := mixPlain v10_8 v10_7 (wt 10)
theorem h11_8 : CellOK wt 11 8 v11_8 := cell_step_plain wt 10 7 v10_8 v10_7 h10_8 h10_7
def v11_9 := mixPlain v10_9 v10_8 (wt 10)
theorem h11_9 : CellOK wt 11 9 v11_9 := cell_step_plain wt 10 8 v10_9 v10_8 h10_9 h10_8
def v11_10 := mixPlain v10_10 v10_9 (wt 10)
theorem h11_10 : CellOK wt 11 10 v11_10 := cell_step_plain wt 10 9 v10_10 v10_9 h10_10 h10_9
def v11_11 := mixPlain 0 v10_10 (wt 10)
theorem h11_11 : CellOK wt 11 11 v11_11 := cell_step_plain wt 10 10 0 v10_10 (cell_empty wt 10 11) h10_10
def v12_1 := mixPlain v11_1 1 (wt 11)
theorem h12_1 : CellOK wt 12 1 v12_1 := cell_step_plain wt 11 0 v11_1 1 h11_1 (cell_unit wt 11)
def v12_2 := mixPlain v11_2 v11_1 (wt 11)
theorem h12_2 : CellOK wt 12 2 v12_2 := cell_step_plain wt 11 1 v11_2 v11_1 h11_2 h11_1
def v12_3 := mixPlain v11_3 v11_2 (wt 11)
theorem h12_3 : CellOK wt 12 3 v12_3 := cell_step_plain wt 11 2 v11_3 v11_2 h11_3 h11_2
def v12_4 := mixPlain v11_4 v11_3 (wt 11)
theorem h12_4 : CellOK wt 12 4 v12_4 := cell_step_plain wt 11 3 v11_4 v11_3 h11_4 h11_3
def v12_5 := mixPlain v11_5 v11_4 (wt 11)
theorem h12_5 : CellOK wt 12 5 v12_5 := cell_step_plain wt 11 4 v11_5 v11_4 h11_5 h11_4
def v12_6 := mixPlain v11_6 v11_5 (wt 11)
theorem h12_6 : CellOK wt 12 6 v12_6 := cell_step_plain wt 11 5 v11_6 v11_5 h11_6 h11_5
def v12_7 := mixPlain v11_7 v11_6 (wt 11)
theorem h12_7 : CellOK wt 12 7 v12_7 := cell_step_plain wt 11 6 v11_7 v11_6 h11_7 h11_6
def v12_8 := mixPlain v11_8 v11_7 (wt 11)
theorem h12_8 : CellOK wt 12 8 v12_8 := cell_step_plain wt 11 7 v11_8 v11_7 h11_8 h11_7
def v12_9 := mixPlain v11_9 v11_8 (wt 11)
theorem h12_9 : CellOK wt 12 9 v12_9 := cell_step_plain wt 11 8 v11_9 v11_8 h11_9 h11_8
def v12_10 := mixPlain v11_10 v11_9 (wt 11)
theorem h12_10 : CellOK wt 12 10 v12_10 := cell_step_plain wt 11 9 v11_10 v11_9 h11_10 h11_9
def v12_11 := mixPlain v11_11 v11_10 (wt 11)
theorem h12_11 : CellOK wt 12 11 v12_11 := cell_step_plain wt 11 10 v11_11 v11_10 h11_11 h11_10
def v13_1 := mixPlain v12_1 1 (wt 12)
theorem h13_1 : CellOK wt 13 1 v13_1 := cell_step_plain wt 12 0 v12_1 1 h12_1 (cell_unit wt 12)
def v13_2 := mixPlain v12_2 v12_1 (wt 12)
theorem h13_2 : CellOK wt 13 2 v13_2 := cell_step_plain wt 12 1 v12_2 v12_1 h12_2 h12_1
def v13_3 := mixPlain v12_3 v12_2 (wt 12)
theorem h13_3 : CellOK wt 13 3 v13_3 := cell_step_plain wt 12 2 v12_3 v12_2 h12_3 h12_2
def v13_4 := mixPlain v12_4 v12_3 (wt 12)
theorem h13_4 : CellOK wt 13 4 v13_4 := cell_step_plain wt 12 3 v12_4 v12_3 h12_4 h12_3
def v13_5 := mixPlain v12_5 v12_4 (wt 12)
theorem h13_5 : CellOK wt 13 5 v13_5 := cell_step_plain wt 12 4 v12_5 v12_4 h12_5 h12_4
def v13_6 := mixPlain v12_6 v12_5 (wt 12)
theorem h13_6 : CellOK wt 13 6 v13_6 := cell_step_plain wt 12 5 v12_6 v12_5 h12_6 h12_5
def v13_7 := mixPlain v12_7 v12_6 (wt 12)
theorem h13_7 : CellOK wt 13 7 v13_7 := cell_step_plain wt 12 6 v12_7 v12_6 h12_7 h12_6
def v13_8 := mixPlain v12_8 v12_7 (wt 12)
theorem h13_8 : CellOK wt 13 8 v13_8 := cell_step_plain wt 12 7 v12_8 v12_7 h12_8 h12_7
def v13_9 := mixPlain v12_9 v12_8 (wt 12)
theorem h13_9 : CellOK wt 13 9 v13_9 := cell_step_plain wt 12 8 v12_9 v12_8 h12_9 h12_8
def v13_10 := mixPlain v12_10 v12_9 (wt 12)
theorem h13_10 : CellOK wt 13 10 v13_10 := cell_step_plain wt 12 9 v12_10 v12_9 h12_10 h12_9
def v13_11 := mixPlain v12_11 v12_10 (wt 12)
theorem h13_11 : CellOK wt 13 11 v13_11 := cell_step_plain wt 12 10 v12_11 v12_10 h12_11 h12_10
def v14_1 := mixPlain v13_1 1 (wt 13)
theorem h14_1 : CellOK wt 14 1 v14_1 := cell_step_plain wt 13 0 v13_1 1 h13_1 (cell_unit wt 13)
def v14_2 := mixPlain v13_2 v13_1 (wt 13)
theorem h14_2 : CellOK wt 14 2 v14_2 := cell_step_plain wt 13 1 v13_2 v13_1 h13_2 h13_1
def v14_3 := mixPlain v13_3 v13_2 (wt 13)
theorem h14_3 : CellOK wt 14 3 v14_3 := cell_step_plain wt 13 2 v13_3 v13_2 h13_3 h13_2
def v14_4 := mixPlain v13_4 v13_3 (wt 13)
theorem h14_4 : CellOK wt 14 4 v14_4 := cell_step_plain wt 13 3 v13_4 v13_3 h13_4 h13_3
def v14_5 := mixPlain v13_5 v13_4 (wt 13)
theorem h14_5 : CellOK wt 14 5 v14_5 := cell_step_plain wt 13 4 v13_5 v13_4 h13_5 h13_4
def v14_6 := mixPlain v13_6 v13_5 (wt 13)
theorem h14_6 : CellOK wt 14 6 v14_6 := cell_step_plain wt 13 5 v13_6 v13_5 h13_6 h13_5
def v14_7 := mixPlain v13_7 v13_6 (wt 13)
theorem h14_7 : CellOK wt 14 7 v14_7 := cell_step_plain wt 13 6 v13_7 v13_6 h13_7 h13_6
def v14_8 := mixPlain v13_8 v13_7 (wt 13)
theorem h14_8 : CellOK wt 14 8 v14_8 := cell_step_plain wt 13 7 v13_8 v13_7 h13_8 h13_7
def v14_9 := mixPlain v13_9 v13_8 (wt 13)
theorem h14_9 : CellOK wt 14 9 v14_9 := cell_step_plain wt 13 8 v13_9 v13_8 h13_9 h13_8
def v14_10 := mixPlain v13_10 v13_9 (wt 13)
theorem h14_10 : CellOK wt 14 10 v14_10 := cell_step_plain wt 13 9 v13_10 v13_9 h13_10 h13_9
def v14_11 := mixPlain v13_11 v13_10 (wt 13)
theorem h14_11 : CellOK wt 14 11 v14_11 := cell_step_plain wt 13 10 v13_11 v13_10 h13_11 h13_10
def v15_1 := mixPlain v14_1 1 (wt 14)
theorem h15_1 : CellOK wt 15 1 v15_1 := cell_step_plain wt 14 0 v14_1 1 h14_1 (cell_unit wt 14)
def v15_2 := mixPlain v14_2 v14_1 (wt 14)
theorem h15_2 : CellOK wt 15 2 v15_2 := cell_step_plain wt 14 1 v14_2 v14_1 h14_2 h14_1
def v15_3 := mixPlain v14_3 v14_2 (wt 14)
theorem h15_3 : CellOK wt 15 3 v15_3 := cell_step_plain wt 14 2 v14_3 v14_2 h14_3 h14_2
def v15_4 := mixPlain v14_4 v14_3 (wt 14)
theorem h15_4 : CellOK wt 15 4 v15_4 := cell_step_plain wt 14 3 v14_4 v14_3 h14_4 h14_3
def v15_5 := mixPlain v14_5 v14_4 (wt 14)
theorem h15_5 : CellOK wt 15 5 v15_5 := cell_step_plain wt 14 4 v14_5 v14_4 h14_5 h14_4
def v15_6 := mixPlain v14_6 v14_5 (wt 14)
theorem h15_6 : CellOK wt 15 6 v15_6 := cell_step_plain wt 14 5 v14_6 v14_5 h14_6 h14_5
def v15_7 := mixPlain v14_7 v14_6 (wt 14)
theorem h15_7 : CellOK wt 15 7 v15_7 := cell_step_plain wt 14 6 v14_7 v14_6 h14_7 h14_6
def v15_8 := mixPlain v14_8 v14_7 (wt 14)
theorem h15_8 : CellOK wt 15 8 v15_8 := cell_step_plain wt 14 7 v14_8 v14_7 h14_8 h14_7
def v15_9 := mixPlain v14_9 v14_8 (wt 14)
theorem h15_9 : CellOK wt 15 9 v15_9 := cell_step_plain wt 14 8 v14_9 v14_8 h14_9 h14_8
def v15_10 := mixPlain v14_10 v14_9 (wt 14)
theorem h15_10 : CellOK wt 15 10 v15_10 := cell_step_plain wt 14 9 v14_10 v14_9 h14_10 h14_9
def v15_11 := mixPlain v14_11 v14_10 (wt 14)
theorem h15_11 : CellOK wt 15 11 v15_11 := cell_step_plain wt 14 10 v14_11 v14_10 h14_11 h14_10
def v16_1 := mixPlain v15_1 1 (wt 15)
theorem h16_1 : CellOK wt 16 1 v16_1 := cell_step_plain wt 15 0 v15_1 1 h15_1 (cell_unit wt 15)
def v16_2 := mixPlain v15_2 v15_1 (wt 15)
theorem h16_2 : CellOK wt 16 2 v16_2 := cell_step_plain wt 15 1 v15_2 v15_1 h15_2 h15_1
def v16_3 := mixPlain v15_3 v15_2 (wt 15)
theorem h16_3 : CellOK wt 16 3 v16_3 := cell_step_plain wt 15 2 v15_3 v15_2 h15_3 h15_2
def v16_4 := mixPlain v15_4 v15_3 (wt 15)
theorem h16_4 : CellOK wt 16 4 v16_4 := cell_step_plain wt 15 3 v15_4 v15_3 h15_4 h15_3
def v16_5 := mixPlain v15_5 v15_4 (wt 15)
theorem h16_5 : CellOK wt 16 5 v16_5 := cell_step_plain wt 15 4 v15_5 v15_4 h15_5 h15_4
def v16_6 := mixPlain v15_6 v15_5 (wt 15)
theorem h16_6 : CellOK wt 16 6 v16_6 := cell_step_plain wt 15 5 v15_6 v15_5 h15_6 h15_5
def v16_7 := mixPlain v15_7 v15_6 (wt 15)
theorem h16_7 : CellOK wt 16 7 v16_7 := cell_step_plain wt 15 6 v15_7 v15_6 h15_7 h15_6
def v16_8 := mixPlain v15_8 v15_7 (wt 15)
theorem h16_8 : CellOK wt 16 8 v16_8 := cell_step_plain wt 15 7 v15_8 v15_7 h15_8 h15_7
def v16_9 := mixPlain v15_9 v15_8 (wt 15)
theorem h16_9 : CellOK wt 16 9 v16_9 := cell_step_plain wt 15 8 v15_9 v15_8 h15_9 h15_8
def v16_10 := mixPlain v15_10 v15_9 (wt 15)
theorem h16_10 : CellOK wt 16 10 v16_10 := cell_step_plain wt 15 9 v15_10 v15_9 h15_10 h15_9
def v16_11 := mixPlain v15_11 v15_10 (wt 15)
theorem h16_11 : CellOK wt 16 11 v16_11 := cell_step_plain wt 15 10 v15_11 v15_10 h15_11 h15_10
def v17_1 := mixPlain v16_1 1 (wt 16)
theorem h17_1 : CellOK wt 17 1 v17_1 := cell_step_plain wt 16 0 v16_1 1 h16_1 (cell_unit wt 16)
def v17_2 := mixPlain v16_2 v16_1 (wt 16)
theorem h17_2 : CellOK wt 17 2 v17_2 := cell_step_plain wt 16 1 v16_2 v16_1 h16_2 h16_1
def v17_3 := mixPlain v16_3 v16_2 (wt 16)
theorem h17_3 : CellOK wt 17 3 v17_3 := cell_step_plain wt 16 2 v16_3 v16_2 h16_3 h16_2
def v17_4 := mixPlain v16_4 v16_3 (wt 16)
theorem h17_4 : CellOK wt 17 4 v17_4 := cell_step_plain wt 16 3 v16_4 v16_3 h16_4 h16_3
def v17_5 := mixPlain v16_5 v16_4 (wt 16)
theorem h17_5 : CellOK wt 17 5 v17_5 := cell_step_plain wt 16 4 v16_5 v16_4 h16_5 h16_4
def v17_6 := mixPlain v16_6 v16_5 (wt 16)
theorem h17_6 : CellOK wt 17 6 v17_6 := cell_step_plain wt 16 5 v16_6 v16_5 h16_6 h16_5
def v17_7 := mixPlain v16_7 v16_6 (wt 16)
theorem h17_7 : CellOK wt 17 7 v17_7 := cell_step_plain wt 16 6 v16_7 v16_6 h16_7 h16_6
def v17_8 := mixPlain v16_8 v16_7 (wt 16)
theorem h17_8 : CellOK wt 17 8 v17_8 := cell_step_plain wt 16 7 v16_8 v16_7 h16_8 h16_7
def v17_9 := mixPlain v16_9 v16_8 (wt 16)
theorem h17_9 : CellOK wt 17 9 v17_9 := cell_step_plain wt 16 8 v16_9 v16_8 h16_9 h16_8
def v17_10 := mixPlain v16_10 v16_9 (wt 16)
theorem h17_10 : CellOK wt 17 10 v17_10 := cell_step_plain wt 16 9 v16_10 v16_9 h16_10 h16_9
def v17_11 := mixPlain v16_11 v16_10 (wt 16)
theorem h17_11 : CellOK wt 17 11 v17_11 := cell_step_plain wt 16 10 v16_11 v16_10 h16_11 h16_10
def v18_1 := mixPlain v17_1 1 (wt 17)
theorem h18_1 : CellOK wt 18 1 v18_1 := cell_step_plain wt 17 0 v17_1 1 h17_1 (cell_unit wt 17)
def v18_2 := mixPlain v17_2 v17_1 (wt 17)
theorem h18_2 : CellOK wt 18 2 v18_2 := cell_step_plain wt 17 1 v17_2 v17_1 h17_2 h17_1
def v18_3 := mixPlain v17_3 v17_2 (wt 17)
theorem h18_3 : CellOK wt 18 3 v18_3 := cell_step_plain wt 17 2 v17_3 v17_2 h17_3 h17_2
def v18_4 := mixPlain v17_4 v17_3 (wt 17)
theorem h18_4 : CellOK wt 18 4 v18_4 := cell_step_plain wt 17 3 v17_4 v17_3 h17_4 h17_3
def v18_5 := mixPlain v17_5 v17_4 (wt 17)
theorem h18_5 : CellOK wt 18 5 v18_5 := cell_step_plain wt 17 4 v17_5 v17_4 h17_5 h17_4
def v18_6 := mixPlain v17_6 v17_5 (wt 17)
theorem h18_6 : CellOK wt 18 6 v18_6 := cell_step_plain wt 17 5 v17_6 v17_5 h17_6 h17_5
def v18_7 := mixPlain v17_7 v17_6 (wt 17)
theorem h18_7 : CellOK wt 18 7 v18_7 := cell_step_plain wt 17 6 v17_7 v17_6 h17_7 h17_6
def v18_8 := mixPlain v17_8 v17_7 (wt 17)
theorem h18_8 : CellOK wt 18 8 v18_8 := cell_step_plain wt 17 7 v17_8 v17_7 h17_8 h17_7
def v18_9 := mixPlain v17_9 v17_8 (wt 17)
theorem h18_9 : CellOK wt 18 9 v18_9 := cell_step_plain wt 17 8 v17_9 v17_8 h17_9 h17_8
def v18_10 := mixPlain v17_10 v17_9 (wt 17)
theorem h18_10 : CellOK wt 18 10 v18_10 := cell_step_plain wt 17 9 v17_10 v17_9 h17_10 h17_9
def v18_11 := mixPlain v17_11 v17_10 (wt 17)
theorem h18_11 : CellOK wt 18 11 v18_11 := cell_step_plain wt 17 10 v17_11 v17_10 h17_11 h17_10
def v19_1 := mixPlain v18_1 1 (wt 18)
theorem h19_1 : CellOK wt 19 1 v19_1 := cell_step_plain wt 18 0 v18_1 1 h18_1 (cell_unit wt 18)
def v19_2 := mixPlain v18_2 v18_1 (wt 18)
theorem h19_2 : CellOK wt 19 2 v19_2 := cell_step_plain wt 18 1 v18_2 v18_1 h18_2 h18_1
def v19_3 := mixPlain v18_3 v18_2 (wt 18)
theorem h19_3 : CellOK wt 19 3 v19_3 := cell_step_plain wt 18 2 v18_3 v18_2 h18_3 h18_2
def v19_4 := mixPlain v18_4 v18_3 (wt 18)
theorem h19_4 : CellOK wt 19 4 v19_4 := cell_step_plain wt 18 3 v18_4 v18_3 h18_4 h18_3
def v19_5 := mixPlain v18_5 v18_4 (wt 18)
theorem h19_5 : CellOK wt 19 5 v19_5 := cell_step_plain wt 18 4 v18_5 v18_4 h18_5 h18_4
def v19_6 := mixPlain v18_6 v18_5 (wt 18)
theorem h19_6 : CellOK wt 19 6 v19_6 := cell_step_plain wt 18 5 v18_6 v18_5 h18_6 h18_5
def v19_7 := mixPlain v18_7 v18_6 (wt 18)
theorem h19_7 : CellOK wt 19 7 v19_7 := cell_step_plain wt 18 6 v18_7 v18_6 h18_7 h18_6
def v19_8 := mixPlain v18_8 v18_7 (wt 18)
theorem h19_8 : CellOK wt 19 8 v19_8 := cell_step_plain wt 18 7 v18_8 v18_7 h18_8 h18_7
def v19_9 := mixPlain v18_9 v18_8 (wt 18)
theorem h19_9 : CellOK wt 19 9 v19_9 := cell_step_plain wt 18 8 v18_9 v18_8 h18_9 h18_8
def v19_10 := mixPlain v18_10 v18_9 (wt 18)
theorem h19_10 : CellOK wt 19 10 v19_10 := cell_step_plain wt 18 9 v18_10 v18_9 h18_10 h18_9
def v19_11 := mixPlain v18_11 v18_10 (wt 18)
theorem h19_11 : CellOK wt 19 11 v19_11 := cell_step_plain wt 18 10 v18_11 v18_10 h18_11 h18_10
def v20_1 := mixPlain v19_1 1 (wt 19)
theorem h20_1 : CellOK wt 20 1 v20_1 := cell_step_plain wt 19 0 v19_1 1 h19_1 (cell_unit wt 19)
def v20_2 := mixPlain v19_2 v19_1 (wt 19)
theorem h20_2 : CellOK wt 20 2 v20_2 := cell_step_plain wt 19 1 v19_2 v19_1 h19_2 h19_1
def v20_3 := mixPlain v19_3 v19_2 (wt 19)
theorem h20_3 : CellOK wt 20 3 v20_3 := cell_step_plain wt 19 2 v19_3 v19_2 h19_3 h19_2
def v20_4 := mixPlain v19_4 v19_3 (wt 19)
theorem h20_4 : CellOK wt 20 4 v20_4 := cell_step_plain wt 19 3 v19_4 v19_3 h19_4 h19_3
def v20_5 := mixPlain v19_5 v19_4 (wt 19)
theorem h20_5 : CellOK wt 20 5 v20_5 := cell_step_plain wt 19 4 v19_5 v19_4 h19_5 h19_4
def v20_6 := mixPlain v19_6 v19_5 (wt 19)
theorem h20_6 : CellOK wt 20 6 v20_6 := cell_step_plain wt 19 5 v19_6 v19_5 h19_6 h19_5
def v20_7 := mixPlain v19_7 v19_6 (wt 19)
theorem h20_7 : CellOK wt 20 7 v20_7 := cell_step_plain wt 19 6 v19_7 v19_6 h19_7 h19_6
def v20_8 := mixPlain v19_8 v19_7 (wt 19)
theorem h20_8 : CellOK wt 20 8 v20_8 := cell_step_plain wt 19 7 v19_8 v19_7 h19_8 h19_7
def v20_9 := mixPlain v19_9 v19_8 (wt 19)
theorem h20_9 : CellOK wt 20 9 v20_9 := cell_step_plain wt 19 8 v19_9 v19_8 h19_9 h19_8
def v20_10 := mixPlain v19_10 v19_9 (wt 19)
theorem h20_10 : CellOK wt 20 10 v20_10 := cell_step_plain wt 19 9 v19_10 v19_9 h19_10 h19_9
def v20_11 := mixPlain v19_11 v19_10 (wt 19)
theorem h20_11 : CellOK wt 20 11 v20_11 := cell_step_plain wt 19 10 v19_11 v19_10 h19_11 h19_10
def v21_1 := mixPlain v20_1 1 (wt 20)
theorem h21_1 : CellOK wt 21 1 v21_1 := cell_step_plain wt 20 0 v20_1 1 h20_1 (cell_unit wt 20)
def v21_2 := mixPlain v20_2 v20_1 (wt 20)
theorem h21_2 : CellOK wt 21 2 v21_2 := cell_step_plain wt 20 1 v20_2 v20_1 h20_2 h20_1
def v21_3 := mixPlain v20_3 v20_2 (wt 20)
theorem h21_3 : CellOK wt 21 3 v21_3 := cell_step_plain wt 20 2 v20_3 v20_2 h20_3 h20_2
def v21_4 := mixPlain v20_4 v20_3 (wt 20)
theorem h21_4 : CellOK wt 21 4 v21_4 := cell_step_plain wt 20 3 v20_4 v20_3 h20_4 h20_3
def v21_5 := mixPlain v20_5 v20_4 (wt 20)
theorem h21_5 : CellOK wt 21 5 v21_5 := cell_step_plain wt 20 4 v20_5 v20_4 h20_5 h20_4
def v21_6 := mixPlain v20_6 v20_5 (wt 20)
theorem h21_6 : CellOK wt 21 6 v21_6 := cell_step_plain wt 20 5 v20_6 v20_5 h20_6 h20_5
def v21_7 := mixPlain v20_7 v20_6 (wt 20)
theorem h21_7 : CellOK wt 21 7 v21_7 := cell_step_plain wt 20 6 v20_7 v20_6 h20_7 h20_6
def v21_8 := mixPlain v20_8 v20_7 (wt 20)
theorem h21_8 : CellOK wt 21 8 v21_8 := cell_step_plain wt 20 7 v20_8 v20_7 h20_8 h20_7
def v21_9 := mixPlain v20_9 v20_8 (wt 20)
theorem h21_9 : CellOK wt 21 9 v21_9 := cell_step_plain wt 20 8 v20_9 v20_8 h20_9 h20_8
def v21_10 := mixPlain v20_10 v20_9 (wt 20)
theorem h21_10 : CellOK wt 21 10 v21_10 := cell_step_plain wt 20 9 v20_10 v20_9 h20_10 h20_9
def v21_11 := mixPlain v20_11 v20_10 (wt 20)
theorem h21_11 : CellOK wt 21 11 v21_11 := cell_step_plain wt 20 10 v20_11 v20_10 h20_11 h20_10
def v22_1 := mixPlain v21_1 1 (wt 21)
theorem h22_1 : CellOK wt 22 1 v22_1 := cell_step_plain wt 21 0 v21_1 1 h21_1 (cell_unit wt 21)
def v22_2 := mixPlain v21_2 v21_1 (wt 21)
theorem h22_2 : CellOK wt 22 2 v22_2 := cell_step_plain wt 21 1 v21_2 v21_1 h21_2 h21_1
def v22_3 := mixPlain v21_3 v21_2 (wt 21)
theorem h22_3 : CellOK wt 22 3 v22_3 := cell_step_plain wt 21 2 v21_3 v21_2 h21_3 h21_2
def v22_4 := mixPlain v21_4 v21_3 (wt 21)
theorem h22_4 : CellOK wt 22 4 v22_4 := cell_step_plain wt 21 3 v21_4 v21_3 h21_4 h21_3
def v22_5 := mixPlain v21_5 v21_4 (wt 21)
theorem h22_5 : CellOK wt 22 5 v22_5 := cell_step_plain wt 21 4 v21_5 v21_4 h21_5 h21_4
def v22_6 := mixPlain v21_6 v21_5 (wt 21)
theorem h22_6 : CellOK wt 22 6 v22_6 := cell_step_plain wt 21 5 v21_6 v21_5 h21_6 h21_5
def v22_7 := mixPlain v21_7 v21_6 (wt 21)
theorem h22_7 : CellOK wt 22 7 v22_7 := cell_step_plain wt 21 6 v21_7 v21_6 h21_7 h21_6
def v22_8 := mixPlain v21_8 v21_7 (wt 21)
theorem h22_8 : CellOK wt 22 8 v22_8 := cell_step_plain wt 21 7 v21_8 v21_7 h21_8 h21_7
def v22_9 := mixPlain v21_9 v21_8 (wt 21)
theorem h22_9 : CellOK wt 22 9 v22_9 := cell_step_plain wt 21 8 v21_9 v21_8 h21_9 h21_8
def v22_10 := mixPlain v21_10 v21_9 (wt 21)
theorem h22_10 : CellOK wt 22 10 v22_10 := cell_step_plain wt 21 9 v21_10 v21_9 h21_10 h21_9
def v22_11 := mixPlain v21_11 v21_10 (wt 21)
theorem h22_11 : CellOK wt 22 11 v22_11 := cell_step_plain wt 21 10 v21_11 v21_10 h21_11 h21_10
def v23_1 : ℕ := eval% (mixPlain v22_1 1 (wt 22))
theorem h23_1 : CellOK wt 23 1 v23_1 := by
  have checked : v23_1 = mixPlain v22_1 1 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 0 v22_1 1 h22_1 (cell_unit wt 22)
def v23_2 : ℕ := eval% (mixPlain v22_2 v22_1 (wt 22))
theorem h23_2 : CellOK wt 23 2 v23_2 := by
  have checked : v23_2 = mixPlain v22_2 v22_1 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 1 v22_2 v22_1 h22_2 h22_1
def v23_3 : ℕ := eval% (mixPlain v22_3 v22_2 (wt 22))
theorem h23_3 : CellOK wt 23 3 v23_3 := by
  have checked : v23_3 = mixPlain v22_3 v22_2 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 2 v22_3 v22_2 h22_3 h22_2
def v23_4 : ℕ := eval% (mixPlain v22_4 v22_3 (wt 22))
theorem h23_4 : CellOK wt 23 4 v23_4 := by
  have checked : v23_4 = mixPlain v22_4 v22_3 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 3 v22_4 v22_3 h22_4 h22_3
def v23_5 : ℕ := eval% (mixPlain v22_5 v22_4 (wt 22))
theorem h23_5 : CellOK wt 23 5 v23_5 := by
  have checked : v23_5 = mixPlain v22_5 v22_4 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 4 v22_5 v22_4 h22_5 h22_4
def v23_6 : ℕ := eval% (mixPlain v22_6 v22_5 (wt 22))
theorem h23_6 : CellOK wt 23 6 v23_6 := by
  have checked : v23_6 = mixPlain v22_6 v22_5 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 5 v22_6 v22_5 h22_6 h22_5
def v23_7 : ℕ := eval% (mixPlain v22_7 v22_6 (wt 22))
theorem h23_7 : CellOK wt 23 7 v23_7 := by
  have checked : v23_7 = mixPlain v22_7 v22_6 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 6 v22_7 v22_6 h22_7 h22_6
def v23_8 : ℕ := eval% (mixPlain v22_8 v22_7 (wt 22))
theorem h23_8 : CellOK wt 23 8 v23_8 := by
  have checked : v23_8 = mixPlain v22_8 v22_7 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 7 v22_8 v22_7 h22_8 h22_7
def v23_9 : ℕ := eval% (mixPlain v22_9 v22_8 (wt 22))
theorem h23_9 : CellOK wt 23 9 v23_9 := by
  have checked : v23_9 = mixPlain v22_9 v22_8 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 8 v22_9 v22_8 h22_9 h22_8
def v23_10 : ℕ := eval% (mixPlain v22_10 v22_9 (wt 22))
theorem h23_10 : CellOK wt 23 10 v23_10 := by
  have checked : v23_10 = mixPlain v22_10 v22_9 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 9 v22_10 v22_9 h22_10 h22_9
def v23_11 : ℕ := eval% (mixPlain v22_11 v22_10 (wt 22))
theorem h23_11 : CellOK wt 23 11 v23_11 := by
  have checked : v23_11 = mixPlain v22_11 v22_10 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 10 v22_11 v22_10 h22_11 h22_10
def v24_1 := mixPlain v23_1 1 (wt 23)
theorem h24_1 : CellOK wt 24 1 v24_1 := cell_step_plain wt 23 0 v23_1 1 h23_1 (cell_unit wt 23)
def v24_2 := mixPlain v23_2 v23_1 (wt 23)
theorem h24_2 : CellOK wt 24 2 v24_2 := cell_step_plain wt 23 1 v23_2 v23_1 h23_2 h23_1
def v24_3 := mixPlain v23_3 v23_2 (wt 23)
theorem h24_3 : CellOK wt 24 3 v24_3 := cell_step_plain wt 23 2 v23_3 v23_2 h23_3 h23_2
def v24_4 := mixPlain v23_4 v23_3 (wt 23)
theorem h24_4 : CellOK wt 24 4 v24_4 := cell_step_plain wt 23 3 v23_4 v23_3 h23_4 h23_3
def v24_5 := mixPlain v23_5 v23_4 (wt 23)
theorem h24_5 : CellOK wt 24 5 v24_5 := cell_step_plain wt 23 4 v23_5 v23_4 h23_5 h23_4
def v24_6 := mixPlain v23_6 v23_5 (wt 23)
theorem h24_6 : CellOK wt 24 6 v24_6 := cell_step_plain wt 23 5 v23_6 v23_5 h23_6 h23_5
def v24_7 := mixPlain v23_7 v23_6 (wt 23)
theorem h24_7 : CellOK wt 24 7 v24_7 := cell_step_plain wt 23 6 v23_7 v23_6 h23_7 h23_6
def v24_8 := mixPlain v23_8 v23_7 (wt 23)
theorem h24_8 : CellOK wt 24 8 v24_8 := cell_step_plain wt 23 7 v23_8 v23_7 h23_8 h23_7
def v24_9 := mixPlain v23_9 v23_8 (wt 23)
theorem h24_9 : CellOK wt 24 9 v24_9 := cell_step_plain wt 23 8 v23_9 v23_8 h23_9 h23_8
def v24_10 := mixPlain v23_10 v23_9 (wt 23)
theorem h24_10 : CellOK wt 24 10 v24_10 := cell_step_plain wt 23 9 v23_10 v23_9 h23_10 h23_9
def v24_11 := mixPlain v23_11 v23_10 (wt 23)
theorem h24_11 : CellOK wt 24 11 v24_11 := cell_step_plain wt 23 10 v23_11 v23_10 h23_11 h23_10
def v25_1 := mixPlain v24_1 1 (wt 24)
theorem h25_1 : CellOK wt 25 1 v25_1 := cell_step_plain wt 24 0 v24_1 1 h24_1 (cell_unit wt 24)
def v25_2 := mixPlain v24_2 v24_1 (wt 24)
theorem h25_2 : CellOK wt 25 2 v25_2 := cell_step_plain wt 24 1 v24_2 v24_1 h24_2 h24_1
def v25_3 := mixPlain v24_3 v24_2 (wt 24)
theorem h25_3 : CellOK wt 25 3 v25_3 := cell_step_plain wt 24 2 v24_3 v24_2 h24_3 h24_2
def v25_4 := mixPlain v24_4 v24_3 (wt 24)
theorem h25_4 : CellOK wt 25 4 v25_4 := cell_step_plain wt 24 3 v24_4 v24_3 h24_4 h24_3
def v25_5 := mixPlain v24_5 v24_4 (wt 24)
theorem h25_5 : CellOK wt 25 5 v25_5 := cell_step_plain wt 24 4 v24_5 v24_4 h24_5 h24_4
def v25_6 := mixPlain v24_6 v24_5 (wt 24)
theorem h25_6 : CellOK wt 25 6 v25_6 := cell_step_plain wt 24 5 v24_6 v24_5 h24_6 h24_5
def v25_7 := mixPlain v24_7 v24_6 (wt 24)
theorem h25_7 : CellOK wt 25 7 v25_7 := cell_step_plain wt 24 6 v24_7 v24_6 h24_7 h24_6
def v25_8 := mixPlain v24_8 v24_7 (wt 24)
theorem h25_8 : CellOK wt 25 8 v25_8 := cell_step_plain wt 24 7 v24_8 v24_7 h24_8 h24_7
def v25_9 := mixPlain v24_9 v24_8 (wt 24)
theorem h25_9 : CellOK wt 25 9 v25_9 := cell_step_plain wt 24 8 v24_9 v24_8 h24_9 h24_8
def v25_10 := mixPlain v24_10 v24_9 (wt 24)
theorem h25_10 : CellOK wt 25 10 v25_10 := cell_step_plain wt 24 9 v24_10 v24_9 h24_10 h24_9
def v25_11 := mixPlain v24_11 v24_10 (wt 24)
theorem h25_11 : CellOK wt 25 11 v25_11 := cell_step_plain wt 24 10 v24_11 v24_10 h24_11 h24_10
def v26_1 := mixPlain v25_1 1 (wt 25)
theorem h26_1 : CellOK wt 26 1 v26_1 := cell_step_plain wt 25 0 v25_1 1 h25_1 (cell_unit wt 25)
def v26_2 := mixPlain v25_2 v25_1 (wt 25)
theorem h26_2 : CellOK wt 26 2 v26_2 := cell_step_plain wt 25 1 v25_2 v25_1 h25_2 h25_1
def v26_3 := mixPlain v25_3 v25_2 (wt 25)
theorem h26_3 : CellOK wt 26 3 v26_3 := cell_step_plain wt 25 2 v25_3 v25_2 h25_3 h25_2
def v26_4 := mixPlain v25_4 v25_3 (wt 25)
theorem h26_4 : CellOK wt 26 4 v26_4 := cell_step_plain wt 25 3 v25_4 v25_3 h25_4 h25_3
def v26_5 := mixPlain v25_5 v25_4 (wt 25)
theorem h26_5 : CellOK wt 26 5 v26_5 := cell_step_plain wt 25 4 v25_5 v25_4 h25_5 h25_4
def v26_6 := mixPlain v25_6 v25_5 (wt 25)
theorem h26_6 : CellOK wt 26 6 v26_6 := cell_step_plain wt 25 5 v25_6 v25_5 h25_6 h25_5
def v26_7 := mixPlain v25_7 v25_6 (wt 25)
theorem h26_7 : CellOK wt 26 7 v26_7 := cell_step_plain wt 25 6 v25_7 v25_6 h25_7 h25_6
def v26_8 := mixPlain v25_8 v25_7 (wt 25)
theorem h26_8 : CellOK wt 26 8 v26_8 := cell_step_plain wt 25 7 v25_8 v25_7 h25_8 h25_7
def v26_9 := mixPlain v25_9 v25_8 (wt 25)
theorem h26_9 : CellOK wt 26 9 v26_9 := cell_step_plain wt 25 8 v25_9 v25_8 h25_9 h25_8
def v26_10 := mixPlain v25_10 v25_9 (wt 25)
theorem h26_10 : CellOK wt 26 10 v26_10 := cell_step_plain wt 25 9 v25_10 v25_9 h25_10 h25_9
def v26_11 := mixPlain v25_11 v25_10 (wt 25)
theorem h26_11 : CellOK wt 26 11 v26_11 := cell_step_plain wt 25 10 v25_11 v25_10 h25_11 h25_10
def v27_1 := mixPlain v26_1 1 (wt 26)
theorem h27_1 : CellOK wt 27 1 v27_1 := cell_step_plain wt 26 0 v26_1 1 h26_1 (cell_unit wt 26)
def v27_2 := mixPlain v26_2 v26_1 (wt 26)
theorem h27_2 : CellOK wt 27 2 v27_2 := cell_step_plain wt 26 1 v26_2 v26_1 h26_2 h26_1
def v27_3 := mixPlain v26_3 v26_2 (wt 26)
theorem h27_3 : CellOK wt 27 3 v27_3 := cell_step_plain wt 26 2 v26_3 v26_2 h26_3 h26_2
def v27_4 := mixPlain v26_4 v26_3 (wt 26)
theorem h27_4 : CellOK wt 27 4 v27_4 := cell_step_plain wt 26 3 v26_4 v26_3 h26_4 h26_3
def v27_5 := mixPlain v26_5 v26_4 (wt 26)
theorem h27_5 : CellOK wt 27 5 v27_5 := cell_step_plain wt 26 4 v26_5 v26_4 h26_5 h26_4
def v27_6 := mixPlain v26_6 v26_5 (wt 26)
theorem h27_6 : CellOK wt 27 6 v27_6 := cell_step_plain wt 26 5 v26_6 v26_5 h26_6 h26_5
def v27_7 := mixPlain v26_7 v26_6 (wt 26)
theorem h27_7 : CellOK wt 27 7 v27_7 := cell_step_plain wt 26 6 v26_7 v26_6 h26_7 h26_6
def v27_8 := mixPlain v26_8 v26_7 (wt 26)
theorem h27_8 : CellOK wt 27 8 v27_8 := cell_step_plain wt 26 7 v26_8 v26_7 h26_8 h26_7
def v27_9 := mixPlain v26_9 v26_8 (wt 26)
theorem h27_9 : CellOK wt 27 9 v27_9 := cell_step_plain wt 26 8 v26_9 v26_8 h26_9 h26_8
def v27_10 := mixPlain v26_10 v26_9 (wt 26)
theorem h27_10 : CellOK wt 27 10 v27_10 := cell_step_plain wt 26 9 v26_10 v26_9 h26_10 h26_9
def v27_11 := mixPlain v26_11 v26_10 (wt 26)
theorem h27_11 : CellOK wt 27 11 v27_11 := cell_step_plain wt 26 10 v26_11 v26_10 h26_11 h26_10
def v28_1 := mixPlain v27_1 1 (wt 27)
theorem h28_1 : CellOK wt 28 1 v28_1 := cell_step_plain wt 27 0 v27_1 1 h27_1 (cell_unit wt 27)
def v28_2 := mixPlain v27_2 v27_1 (wt 27)
theorem h28_2 : CellOK wt 28 2 v28_2 := cell_step_plain wt 27 1 v27_2 v27_1 h27_2 h27_1
def v28_3 := mixPlain v27_3 v27_2 (wt 27)
theorem h28_3 : CellOK wt 28 3 v28_3 := cell_step_plain wt 27 2 v27_3 v27_2 h27_3 h27_2
def v28_4 := mixPlain v27_4 v27_3 (wt 27)
theorem h28_4 : CellOK wt 28 4 v28_4 := cell_step_plain wt 27 3 v27_4 v27_3 h27_4 h27_3
def v28_5 := mixPlain v27_5 v27_4 (wt 27)
theorem h28_5 : CellOK wt 28 5 v28_5 := cell_step_plain wt 27 4 v27_5 v27_4 h27_5 h27_4
def v28_6 := mixPlain v27_6 v27_5 (wt 27)
theorem h28_6 : CellOK wt 28 6 v28_6 := cell_step_plain wt 27 5 v27_6 v27_5 h27_6 h27_5
def v28_7 := mixPlain v27_7 v27_6 (wt 27)
theorem h28_7 : CellOK wt 28 7 v28_7 := cell_step_plain wt 27 6 v27_7 v27_6 h27_7 h27_6
def v28_8 := mixPlain v27_8 v27_7 (wt 27)
theorem h28_8 : CellOK wt 28 8 v28_8 := cell_step_plain wt 27 7 v27_8 v27_7 h27_8 h27_7
def v28_9 := mixPlain v27_9 v27_8 (wt 27)
theorem h28_9 : CellOK wt 28 9 v28_9 := cell_step_plain wt 27 8 v27_9 v27_8 h27_9 h27_8
def v28_10 := mixPlain v27_10 v27_9 (wt 27)
theorem h28_10 : CellOK wt 28 10 v28_10 := cell_step_plain wt 27 9 v27_10 v27_9 h27_10 h27_9
def v28_11 := mixPlain v27_11 v27_10 (wt 27)
theorem h28_11 : CellOK wt 28 11 v28_11 := cell_step_plain wt 27 10 v27_11 v27_10 h27_11 h27_10
def v29_1 := mixPlain v28_1 1 (wt 28)
theorem h29_1 : CellOK wt 29 1 v29_1 := cell_step_plain wt 28 0 v28_1 1 h28_1 (cell_unit wt 28)
def v29_2 := mixPlain v28_2 v28_1 (wt 28)
theorem h29_2 : CellOK wt 29 2 v29_2 := cell_step_plain wt 28 1 v28_2 v28_1 h28_2 h28_1
def v29_3 := mixPlain v28_3 v28_2 (wt 28)
theorem h29_3 : CellOK wt 29 3 v29_3 := cell_step_plain wt 28 2 v28_3 v28_2 h28_3 h28_2
def v29_4 := mixPlain v28_4 v28_3 (wt 28)
theorem h29_4 : CellOK wt 29 4 v29_4 := cell_step_plain wt 28 3 v28_4 v28_3 h28_4 h28_3
def v29_5 := mixPlain v28_5 v28_4 (wt 28)
theorem h29_5 : CellOK wt 29 5 v29_5 := cell_step_plain wt 28 4 v28_5 v28_4 h28_5 h28_4
def v29_6 := mixPlain v28_6 v28_5 (wt 28)
theorem h29_6 : CellOK wt 29 6 v29_6 := cell_step_plain wt 28 5 v28_6 v28_5 h28_6 h28_5
def v29_7 := mixPlain v28_7 v28_6 (wt 28)
theorem h29_7 : CellOK wt 29 7 v29_7 := cell_step_plain wt 28 6 v28_7 v28_6 h28_7 h28_6
def v29_8 := mixPlain v28_8 v28_7 (wt 28)
theorem h29_8 : CellOK wt 29 8 v29_8 := cell_step_plain wt 28 7 v28_8 v28_7 h28_8 h28_7
def v29_9 := mixPlain v28_9 v28_8 (wt 28)
theorem h29_9 : CellOK wt 29 9 v29_9 := cell_step_plain wt 28 8 v28_9 v28_8 h28_9 h28_8
def v29_10 := mixPlain v28_10 v28_9 (wt 28)
theorem h29_10 : CellOK wt 29 10 v29_10 := cell_step_plain wt 28 9 v28_10 v28_9 h28_10 h28_9
def v29_11 := mixPlain v28_11 v28_10 (wt 28)
theorem h29_11 : CellOK wt 29 11 v29_11 := cell_step_plain wt 28 10 v28_11 v28_10 h28_11 h28_10
def v30_1 : ℕ := eval% (mixPlain v29_1 1 (wt 29))
theorem h30_1 : CellOK wt 30 1 v30_1 := by
  have checked : v30_1 = mixPlain v29_1 1 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 0 v29_1 1 h29_1 (cell_unit wt 29)
def v30_2 : ℕ := eval% (mixPlain v29_2 v29_1 (wt 29))
theorem h30_2 : CellOK wt 30 2 v30_2 := by
  have checked : v30_2 = mixPlain v29_2 v29_1 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 1 v29_2 v29_1 h29_2 h29_1
def v30_3 : ℕ := eval% (mixPlain v29_3 v29_2 (wt 29))
theorem h30_3 : CellOK wt 30 3 v30_3 := by
  have checked : v30_3 = mixPlain v29_3 v29_2 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 2 v29_3 v29_2 h29_3 h29_2
def v30_4 : ℕ := eval% (mixPlain v29_4 v29_3 (wt 29))
theorem h30_4 : CellOK wt 30 4 v30_4 := by
  have checked : v30_4 = mixPlain v29_4 v29_3 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 3 v29_4 v29_3 h29_4 h29_3
def v30_5 : ℕ := eval% (mixPlain v29_5 v29_4 (wt 29))
theorem h30_5 : CellOK wt 30 5 v30_5 := by
  have checked : v30_5 = mixPlain v29_5 v29_4 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 4 v29_5 v29_4 h29_5 h29_4
def v30_6 : ℕ := eval% (mixPlain v29_6 v29_5 (wt 29))
theorem h30_6 : CellOK wt 30 6 v30_6 := by
  have checked : v30_6 = mixPlain v29_6 v29_5 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 5 v29_6 v29_5 h29_6 h29_5
def v30_7 : ℕ := eval% (mixPlain v29_7 v29_6 (wt 29))
theorem h30_7 : CellOK wt 30 7 v30_7 := by
  have checked : v30_7 = mixPlain v29_7 v29_6 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 6 v29_7 v29_6 h29_7 h29_6
def v30_8 : ℕ := eval% (mixPlain v29_8 v29_7 (wt 29))
theorem h30_8 : CellOK wt 30 8 v30_8 := by
  have checked : v30_8 = mixPlain v29_8 v29_7 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 7 v29_8 v29_7 h29_8 h29_7
def v30_9 : ℕ := eval% (mixPlain v29_9 v29_8 (wt 29))
theorem h30_9 : CellOK wt 30 9 v30_9 := by
  have checked : v30_9 = mixPlain v29_9 v29_8 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 8 v29_9 v29_8 h29_9 h29_8
def v30_10 : ℕ := eval% (mixPlain v29_10 v29_9 (wt 29))
theorem h30_10 : CellOK wt 30 10 v30_10 := by
  have checked : v30_10 = mixPlain v29_10 v29_9 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 9 v29_10 v29_9 h29_10 h29_9
def v30_11 : ℕ := eval% (mixPlain v29_11 v29_10 (wt 29))
theorem h30_11 : CellOK wt 30 11 v30_11 := by
  have checked : v30_11 = mixPlain v29_11 v29_10 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 10 v29_11 v29_10 h29_11 h29_10
def v31_1 := mixPlain v30_1 1 (wt 30)
theorem h31_1 : CellOK wt 31 1 v31_1 := cell_step_plain wt 30 0 v30_1 1 h30_1 (cell_unit wt 30)
def v31_2 := mixPlain v30_2 v30_1 (wt 30)
theorem h31_2 : CellOK wt 31 2 v31_2 := cell_step_plain wt 30 1 v30_2 v30_1 h30_2 h30_1
def v31_3 := mixPlain v30_3 v30_2 (wt 30)
theorem h31_3 : CellOK wt 31 3 v31_3 := cell_step_plain wt 30 2 v30_3 v30_2 h30_3 h30_2
def v31_4 := mixPlain v30_4 v30_3 (wt 30)
theorem h31_4 : CellOK wt 31 4 v31_4 := cell_step_plain wt 30 3 v30_4 v30_3 h30_4 h30_3
def v31_5 := mixPlain v30_5 v30_4 (wt 30)
theorem h31_5 : CellOK wt 31 5 v31_5 := cell_step_plain wt 30 4 v30_5 v30_4 h30_5 h30_4
def v31_6 := mixPlain v30_6 v30_5 (wt 30)
theorem h31_6 : CellOK wt 31 6 v31_6 := cell_step_plain wt 30 5 v30_6 v30_5 h30_6 h30_5
def v31_7 := mixPlain v30_7 v30_6 (wt 30)
theorem h31_7 : CellOK wt 31 7 v31_7 := cell_step_plain wt 30 6 v30_7 v30_6 h30_7 h30_6
def v31_8 := mixPlain v30_8 v30_7 (wt 30)
theorem h31_8 : CellOK wt 31 8 v31_8 := cell_step_plain wt 30 7 v30_8 v30_7 h30_8 h30_7
def v31_9 := mixPlain v30_9 v30_8 (wt 30)
theorem h31_9 : CellOK wt 31 9 v31_9 := cell_step_plain wt 30 8 v30_9 v30_8 h30_9 h30_8
def v31_10 := mixPlain v30_10 v30_9 (wt 30)
theorem h31_10 : CellOK wt 31 10 v31_10 := cell_step_plain wt 30 9 v30_10 v30_9 h30_10 h30_9
def v31_11 := mixPlain v30_11 v30_10 (wt 30)
theorem h31_11 : CellOK wt 31 11 v31_11 := cell_step_plain wt 30 10 v30_11 v30_10 h30_11 h30_10
def v32_1 := mixPlain v31_1 1 (wt 31)
theorem h32_1 : CellOK wt 32 1 v32_1 := cell_step_plain wt 31 0 v31_1 1 h31_1 (cell_unit wt 31)
def v32_2 := mixPlain v31_2 v31_1 (wt 31)
theorem h32_2 : CellOK wt 32 2 v32_2 := cell_step_plain wt 31 1 v31_2 v31_1 h31_2 h31_1
def v32_3 := mixPlain v31_3 v31_2 (wt 31)
theorem h32_3 : CellOK wt 32 3 v32_3 := cell_step_plain wt 31 2 v31_3 v31_2 h31_3 h31_2
def v32_4 := mixPlain v31_4 v31_3 (wt 31)
theorem h32_4 : CellOK wt 32 4 v32_4 := cell_step_plain wt 31 3 v31_4 v31_3 h31_4 h31_3
def v32_5 := mixPlain v31_5 v31_4 (wt 31)
theorem h32_5 : CellOK wt 32 5 v32_5 := cell_step_plain wt 31 4 v31_5 v31_4 h31_5 h31_4
def v32_6 := mixPlain v31_6 v31_5 (wt 31)
theorem h32_6 : CellOK wt 32 6 v32_6 := cell_step_plain wt 31 5 v31_6 v31_5 h31_6 h31_5
def v32_7 := mixPlain v31_7 v31_6 (wt 31)
theorem h32_7 : CellOK wt 32 7 v32_7 := cell_step_plain wt 31 6 v31_7 v31_6 h31_7 h31_6
def v32_8 := mixPlain v31_8 v31_7 (wt 31)
theorem h32_8 : CellOK wt 32 8 v32_8 := cell_step_plain wt 31 7 v31_8 v31_7 h31_8 h31_7
def v32_9 := mixPlain v31_9 v31_8 (wt 31)
theorem h32_9 : CellOK wt 32 9 v32_9 := cell_step_plain wt 31 8 v31_9 v31_8 h31_9 h31_8
def v32_10 := mixPlain v31_10 v31_9 (wt 31)
theorem h32_10 : CellOK wt 32 10 v32_10 := cell_step_plain wt 31 9 v31_10 v31_9 h31_10 h31_9
def v32_11 := mixPlain v31_11 v31_10 (wt 31)
theorem h32_11 : CellOK wt 32 11 v32_11 := cell_step_plain wt 31 10 v31_11 v31_10 h31_11 h31_10
def v33_1 := mixPlain v32_1 1 (wt 32)
theorem h33_1 : CellOK wt 33 1 v33_1 := cell_step_plain wt 32 0 v32_1 1 h32_1 (cell_unit wt 32)
def v33_2 := mixPlain v32_2 v32_1 (wt 32)
theorem h33_2 : CellOK wt 33 2 v33_2 := cell_step_plain wt 32 1 v32_2 v32_1 h32_2 h32_1
def v33_3 := mixPlain v32_3 v32_2 (wt 32)
theorem h33_3 : CellOK wt 33 3 v33_3 := cell_step_plain wt 32 2 v32_3 v32_2 h32_3 h32_2
def v33_4 := mixPlain v32_4 v32_3 (wt 32)
theorem h33_4 : CellOK wt 33 4 v33_4 := cell_step_plain wt 32 3 v32_4 v32_3 h32_4 h32_3
def v33_5 := mixPlain v32_5 v32_4 (wt 32)
theorem h33_5 : CellOK wt 33 5 v33_5 := cell_step_plain wt 32 4 v32_5 v32_4 h32_5 h32_4
def v33_6 := mixPlain v32_6 v32_5 (wt 32)
theorem h33_6 : CellOK wt 33 6 v33_6 := cell_step_plain wt 32 5 v32_6 v32_5 h32_6 h32_5
def v33_7 := mixPlain v32_7 v32_6 (wt 32)
theorem h33_7 : CellOK wt 33 7 v33_7 := cell_step_plain wt 32 6 v32_7 v32_6 h32_7 h32_6
def v33_8 := mixPlain v32_8 v32_7 (wt 32)
theorem h33_8 : CellOK wt 33 8 v33_8 := cell_step_plain wt 32 7 v32_8 v32_7 h32_8 h32_7
def v33_9 := mixPlain v32_9 v32_8 (wt 32)
theorem h33_9 : CellOK wt 33 9 v33_9 := cell_step_plain wt 32 8 v32_9 v32_8 h32_9 h32_8
def v33_10 := mixPlain v32_10 v32_9 (wt 32)
theorem h33_10 : CellOK wt 33 10 v33_10 := cell_step_plain wt 32 9 v32_10 v32_9 h32_10 h32_9
def v33_11 := mixPlain v32_11 v32_10 (wt 32)
theorem h33_11 : CellOK wt 33 11 v33_11 := cell_step_plain wt 32 10 v32_11 v32_10 h32_11 h32_10
def v34_1 := mixPlain v33_1 1 (wt 33)
theorem h34_1 : CellOK wt 34 1 v34_1 := cell_step_plain wt 33 0 v33_1 1 h33_1 (cell_unit wt 33)
def v34_2 := mixPlain v33_2 v33_1 (wt 33)
theorem h34_2 : CellOK wt 34 2 v34_2 := cell_step_plain wt 33 1 v33_2 v33_1 h33_2 h33_1
def v34_3 := mixPlain v33_3 v33_2 (wt 33)
theorem h34_3 : CellOK wt 34 3 v34_3 := cell_step_plain wt 33 2 v33_3 v33_2 h33_3 h33_2
def v34_4 := mixPlain v33_4 v33_3 (wt 33)
theorem h34_4 : CellOK wt 34 4 v34_4 := cell_step_plain wt 33 3 v33_4 v33_3 h33_4 h33_3
def v34_5 := mixPlain v33_5 v33_4 (wt 33)
theorem h34_5 : CellOK wt 34 5 v34_5 := cell_step_plain wt 33 4 v33_5 v33_4 h33_5 h33_4
def v34_6 := mixPlain v33_6 v33_5 (wt 33)
theorem h34_6 : CellOK wt 34 6 v34_6 := cell_step_plain wt 33 5 v33_6 v33_5 h33_6 h33_5
def v34_7 := mixPlain v33_7 v33_6 (wt 33)
theorem h34_7 : CellOK wt 34 7 v34_7 := cell_step_plain wt 33 6 v33_7 v33_6 h33_7 h33_6
def v34_8 := mixPlain v33_8 v33_7 (wt 33)
theorem h34_8 : CellOK wt 34 8 v34_8 := cell_step_plain wt 33 7 v33_8 v33_7 h33_8 h33_7
def v34_9 := mixPlain v33_9 v33_8 (wt 33)
theorem h34_9 : CellOK wt 34 9 v34_9 := cell_step_plain wt 33 8 v33_9 v33_8 h33_9 h33_8
def v34_10 := mixPlain v33_10 v33_9 (wt 33)
theorem h34_10 : CellOK wt 34 10 v34_10 := cell_step_plain wt 33 9 v33_10 v33_9 h33_10 h33_9
def v34_11 := mixPlain v33_11 v33_10 (wt 33)
theorem h34_11 : CellOK wt 34 11 v34_11 := cell_step_plain wt 33 10 v33_11 v33_10 h33_11 h33_10
def v35_1 := mixPlain v34_1 1 (wt 34)
theorem h35_1 : CellOK wt 35 1 v35_1 := cell_step_plain wt 34 0 v34_1 1 h34_1 (cell_unit wt 34)
def v35_2 := mixPlain v34_2 v34_1 (wt 34)
theorem h35_2 : CellOK wt 35 2 v35_2 := cell_step_plain wt 34 1 v34_2 v34_1 h34_2 h34_1
def v35_3 := mixPlain v34_3 v34_2 (wt 34)
theorem h35_3 : CellOK wt 35 3 v35_3 := cell_step_plain wt 34 2 v34_3 v34_2 h34_3 h34_2
def v35_4 := mixPlain v34_4 v34_3 (wt 34)
theorem h35_4 : CellOK wt 35 4 v35_4 := cell_step_plain wt 34 3 v34_4 v34_3 h34_4 h34_3
def v35_5 := mixPlain v34_5 v34_4 (wt 34)
theorem h35_5 : CellOK wt 35 5 v35_5 := cell_step_plain wt 34 4 v34_5 v34_4 h34_5 h34_4
def v35_6 := mixPlain v34_6 v34_5 (wt 34)
theorem h35_6 : CellOK wt 35 6 v35_6 := cell_step_plain wt 34 5 v34_6 v34_5 h34_6 h34_5
def v35_7 := mixPlain v34_7 v34_6 (wt 34)
theorem h35_7 : CellOK wt 35 7 v35_7 := cell_step_plain wt 34 6 v34_7 v34_6 h34_7 h34_6
def v35_8 := mixPlain v34_8 v34_7 (wt 34)
theorem h35_8 : CellOK wt 35 8 v35_8 := cell_step_plain wt 34 7 v34_8 v34_7 h34_8 h34_7
def v35_9 := mixPlain v34_9 v34_8 (wt 34)
theorem h35_9 : CellOK wt 35 9 v35_9 := cell_step_plain wt 34 8 v34_9 v34_8 h34_9 h34_8
def v35_10 := mixPlain v34_10 v34_9 (wt 34)
theorem h35_10 : CellOK wt 35 10 v35_10 := cell_step_plain wt 34 9 v34_10 v34_9 h34_10 h34_9
def v35_11 := mixPlain v34_11 v34_10 (wt 34)
theorem h35_11 : CellOK wt 35 11 v35_11 := cell_step_plain wt 34 10 v34_11 v34_10 h34_11 h34_10
def v36_1 : ℕ := eval% (mixPlain v35_1 1 (wt 35))
theorem h36_1 : CellOK wt 36 1 v36_1 := by
  have checked : v36_1 = mixPlain v35_1 1 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 0 v35_1 1 h35_1 (cell_unit wt 35)
def v36_2 : ℕ := eval% (mixPlain v35_2 v35_1 (wt 35))
theorem h36_2 : CellOK wt 36 2 v36_2 := by
  have checked : v36_2 = mixPlain v35_2 v35_1 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 1 v35_2 v35_1 h35_2 h35_1
def v36_3 : ℕ := eval% (mixPlain v35_3 v35_2 (wt 35))
theorem h36_3 : CellOK wt 36 3 v36_3 := by
  have checked : v36_3 = mixPlain v35_3 v35_2 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 2 v35_3 v35_2 h35_3 h35_2
def v36_4 : ℕ := eval% (mixPlain v35_4 v35_3 (wt 35))
theorem h36_4 : CellOK wt 36 4 v36_4 := by
  have checked : v36_4 = mixPlain v35_4 v35_3 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 3 v35_4 v35_3 h35_4 h35_3
def v36_5 : ℕ := eval% (mixPlain v35_5 v35_4 (wt 35))
theorem h36_5 : CellOK wt 36 5 v36_5 := by
  have checked : v36_5 = mixPlain v35_5 v35_4 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 4 v35_5 v35_4 h35_5 h35_4
def v36_6 : ℕ := eval% (mixPlain v35_6 v35_5 (wt 35))
theorem h36_6 : CellOK wt 36 6 v36_6 := by
  have checked : v36_6 = mixPlain v35_6 v35_5 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 5 v35_6 v35_5 h35_6 h35_5
def v36_7 : ℕ := eval% (mixPlain v35_7 v35_6 (wt 35))
theorem h36_7 : CellOK wt 36 7 v36_7 := by
  have checked : v36_7 = mixPlain v35_7 v35_6 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 6 v35_7 v35_6 h35_7 h35_6
def v36_8 : ℕ := eval% (mixPlain v35_8 v35_7 (wt 35))
theorem h36_8 : CellOK wt 36 8 v36_8 := by
  have checked : v36_8 = mixPlain v35_8 v35_7 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 7 v35_8 v35_7 h35_8 h35_7
def v36_9 : ℕ := eval% (mixPlain v35_9 v35_8 (wt 35))
theorem h36_9 : CellOK wt 36 9 v36_9 := by
  have checked : v36_9 = mixPlain v35_9 v35_8 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 8 v35_9 v35_8 h35_9 h35_8
def v36_10 : ℕ := eval% (mixPlain v35_10 v35_9 (wt 35))
theorem h36_10 : CellOK wt 36 10 v36_10 := by
  have checked : v36_10 = mixPlain v35_10 v35_9 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 9 v35_10 v35_9 h35_10 h35_9
def v36_11 : ℕ := eval% (mixPlain v35_11 v35_10 (wt 35))
theorem h36_11 : CellOK wt 36 11 v36_11 := by
  have checked : v36_11 = mixPlain v35_11 v35_10 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 10 v35_11 v35_10 h35_11 h35_10
def v37_1 := mixPlain v36_1 1 (wt 36)
theorem h37_1 : CellOK wt 37 1 v37_1 := cell_step_plain wt 36 0 v36_1 1 h36_1 (cell_unit wt 36)
def v37_2 := mixPlain v36_2 v36_1 (wt 36)
theorem h37_2 : CellOK wt 37 2 v37_2 := cell_step_plain wt 36 1 v36_2 v36_1 h36_2 h36_1
def v37_3 := mixPlain v36_3 v36_2 (wt 36)
theorem h37_3 : CellOK wt 37 3 v37_3 := cell_step_plain wt 36 2 v36_3 v36_2 h36_3 h36_2
def v37_4 := mixPlain v36_4 v36_3 (wt 36)
theorem h37_4 : CellOK wt 37 4 v37_4 := cell_step_plain wt 36 3 v36_4 v36_3 h36_4 h36_3
def v37_5 := mixPlain v36_5 v36_4 (wt 36)
theorem h37_5 : CellOK wt 37 5 v37_5 := cell_step_plain wt 36 4 v36_5 v36_4 h36_5 h36_4
def v37_6 := mixPlain v36_6 v36_5 (wt 36)
theorem h37_6 : CellOK wt 37 6 v37_6 := cell_step_plain wt 36 5 v36_6 v36_5 h36_6 h36_5
def v37_7 := mixPlain v36_7 v36_6 (wt 36)
theorem h37_7 : CellOK wt 37 7 v37_7 := cell_step_plain wt 36 6 v36_7 v36_6 h36_7 h36_6
def v37_8 := mixPlain v36_8 v36_7 (wt 36)
theorem h37_8 : CellOK wt 37 8 v37_8 := cell_step_plain wt 36 7 v36_8 v36_7 h36_8 h36_7
def v37_9 := mixPlain v36_9 v36_8 (wt 36)
theorem h37_9 : CellOK wt 37 9 v37_9 := cell_step_plain wt 36 8 v36_9 v36_8 h36_9 h36_8
def v37_10 := mixPlain v36_10 v36_9 (wt 36)
theorem h37_10 : CellOK wt 37 10 v37_10 := cell_step_plain wt 36 9 v36_10 v36_9 h36_10 h36_9
def v37_11 := mixPlain v36_11 v36_10 (wt 36)
theorem h37_11 : CellOK wt 37 11 v37_11 := cell_step_plain wt 36 10 v36_11 v36_10 h36_11 h36_10
def v38_1 := mixPlain v37_1 1 (wt 37)
theorem h38_1 : CellOK wt 38 1 v38_1 := cell_step_plain wt 37 0 v37_1 1 h37_1 (cell_unit wt 37)
def v38_2 := mixPlain v37_2 v37_1 (wt 37)
theorem h38_2 : CellOK wt 38 2 v38_2 := cell_step_plain wt 37 1 v37_2 v37_1 h37_2 h37_1
def v38_3 := mixPlain v37_3 v37_2 (wt 37)
theorem h38_3 : CellOK wt 38 3 v38_3 := cell_step_plain wt 37 2 v37_3 v37_2 h37_3 h37_2
def v38_4 := mixPlain v37_4 v37_3 (wt 37)
theorem h38_4 : CellOK wt 38 4 v38_4 := cell_step_plain wt 37 3 v37_4 v37_3 h37_4 h37_3
def v38_5 := mixPlain v37_5 v37_4 (wt 37)
theorem h38_5 : CellOK wt 38 5 v38_5 := cell_step_plain wt 37 4 v37_5 v37_4 h37_5 h37_4
def v38_6 := mixPlain v37_6 v37_5 (wt 37)
theorem h38_6 : CellOK wt 38 6 v38_6 := cell_step_plain wt 37 5 v37_6 v37_5 h37_6 h37_5
def v38_7 := mixPlain v37_7 v37_6 (wt 37)
theorem h38_7 : CellOK wt 38 7 v38_7 := cell_step_plain wt 37 6 v37_7 v37_6 h37_7 h37_6
def v38_8 := mixPlain v37_8 v37_7 (wt 37)
theorem h38_8 : CellOK wt 38 8 v38_8 := cell_step_plain wt 37 7 v37_8 v37_7 h37_8 h37_7
def v38_9 := mixPlain v37_9 v37_8 (wt 37)
theorem h38_9 : CellOK wt 38 9 v38_9 := cell_step_plain wt 37 8 v37_9 v37_8 h37_9 h37_8
def v38_10 := mixPlain v37_10 v37_9 (wt 37)
theorem h38_10 : CellOK wt 38 10 v38_10 := cell_step_plain wt 37 9 v37_10 v37_9 h37_10 h37_9
def v38_11 := mixPlain v37_11 v37_10 (wt 37)
theorem h38_11 : CellOK wt 38 11 v38_11 := cell_step_plain wt 37 10 v37_11 v37_10 h37_11 h37_10
def v39_1 := mixPlain v38_1 1 (wt 38)
theorem h39_1 : CellOK wt 39 1 v39_1 := cell_step_plain wt 38 0 v38_1 1 h38_1 (cell_unit wt 38)
def v39_2 := mixPlain v38_2 v38_1 (wt 38)
theorem h39_2 : CellOK wt 39 2 v39_2 := cell_step_plain wt 38 1 v38_2 v38_1 h38_2 h38_1
def v39_3 := mixPlain v38_3 v38_2 (wt 38)
theorem h39_3 : CellOK wt 39 3 v39_3 := cell_step_plain wt 38 2 v38_3 v38_2 h38_3 h38_2
def v39_4 := mixPlain v38_4 v38_3 (wt 38)
theorem h39_4 : CellOK wt 39 4 v39_4 := cell_step_plain wt 38 3 v38_4 v38_3 h38_4 h38_3
def v39_5 := mixPlain v38_5 v38_4 (wt 38)
theorem h39_5 : CellOK wt 39 5 v39_5 := cell_step_plain wt 38 4 v38_5 v38_4 h38_5 h38_4
def v39_6 := mixPlain v38_6 v38_5 (wt 38)
theorem h39_6 : CellOK wt 39 6 v39_6 := cell_step_plain wt 38 5 v38_6 v38_5 h38_6 h38_5
def v39_7 := mixPlain v38_7 v38_6 (wt 38)
theorem h39_7 : CellOK wt 39 7 v39_7 := cell_step_plain wt 38 6 v38_7 v38_6 h38_7 h38_6
def v39_8 := mixPlain v38_8 v38_7 (wt 38)
theorem h39_8 : CellOK wt 39 8 v39_8 := cell_step_plain wt 38 7 v38_8 v38_7 h38_8 h38_7
def v39_9 := mixPlain v38_9 v38_8 (wt 38)
theorem h39_9 : CellOK wt 39 9 v39_9 := cell_step_plain wt 38 8 v38_9 v38_8 h38_9 h38_8
def v39_10 := mixPlain v38_10 v38_9 (wt 38)
theorem h39_10 : CellOK wt 39 10 v39_10 := cell_step_plain wt 38 9 v38_10 v38_9 h38_10 h38_9
def v39_11 := mixPlain v38_11 v38_10 (wt 38)
theorem h39_11 : CellOK wt 39 11 v39_11 := cell_step_plain wt 38 10 v38_11 v38_10 h38_11 h38_10
def v40_1 : ℕ := eval% (mixPlain v39_1 1 (wt 39))
theorem h40_1 : CellOK wt 40 1 v40_1 := by
  have checked : v40_1 = mixPlain v39_1 1 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 0 v39_1 1 h39_1 (cell_unit wt 39)
def v40_2 : ℕ := eval% (mixPlain v39_2 v39_1 (wt 39))
theorem h40_2 : CellOK wt 40 2 v40_2 := by
  have checked : v40_2 = mixPlain v39_2 v39_1 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 1 v39_2 v39_1 h39_2 h39_1
def v40_3 : ℕ := eval% (mixPlain v39_3 v39_2 (wt 39))
theorem h40_3 : CellOK wt 40 3 v40_3 := by
  have checked : v40_3 = mixPlain v39_3 v39_2 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 2 v39_3 v39_2 h39_3 h39_2
def v40_4 : ℕ := eval% (mixPlain v39_4 v39_3 (wt 39))
theorem h40_4 : CellOK wt 40 4 v40_4 := by
  have checked : v40_4 = mixPlain v39_4 v39_3 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 3 v39_4 v39_3 h39_4 h39_3
def v40_5 : ℕ := eval% (mixPlain v39_5 v39_4 (wt 39))
theorem h40_5 : CellOK wt 40 5 v40_5 := by
  have checked : v40_5 = mixPlain v39_5 v39_4 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 4 v39_5 v39_4 h39_5 h39_4
def v40_6 : ℕ := eval% (mixPlain v39_6 v39_5 (wt 39))
theorem h40_6 : CellOK wt 40 6 v40_6 := by
  have checked : v40_6 = mixPlain v39_6 v39_5 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 5 v39_6 v39_5 h39_6 h39_5
def v40_7 : ℕ := eval% (mixPlain v39_7 v39_6 (wt 39))
theorem h40_7 : CellOK wt 40 7 v40_7 := by
  have checked : v40_7 = mixPlain v39_7 v39_6 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 6 v39_7 v39_6 h39_7 h39_6
def v40_8 : ℕ := eval% (mixPlain v39_8 v39_7 (wt 39))
theorem h40_8 : CellOK wt 40 8 v40_8 := by
  have checked : v40_8 = mixPlain v39_8 v39_7 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 7 v39_8 v39_7 h39_8 h39_7
def v40_9 : ℕ := eval% (mixPlain v39_9 v39_8 (wt 39))
theorem h40_9 : CellOK wt 40 9 v40_9 := by
  have checked : v40_9 = mixPlain v39_9 v39_8 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 8 v39_9 v39_8 h39_9 h39_8
def v40_10 : ℕ := eval% (mixPlain v39_10 v39_9 (wt 39))
theorem h40_10 : CellOK wt 40 10 v40_10 := by
  have checked : v40_10 = mixPlain v39_10 v39_9 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 9 v39_10 v39_9 h39_10 h39_9
def v40_11 : ℕ := eval% (mixPlain v39_11 v39_10 (wt 39))
theorem h40_11 : CellOK wt 40 11 v40_11 := by
  have checked : v40_11 = mixPlain v39_11 v39_10 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 10 v39_11 v39_10 h39_11 h39_10
def v41_1 := mixPlain v40_1 1 (wt 40)
theorem h41_1 : CellOK wt 41 1 v41_1 := cell_step_plain wt 40 0 v40_1 1 h40_1 (cell_unit wt 40)
def v41_2 := mixPlain v40_2 v40_1 (wt 40)
theorem h41_2 : CellOK wt 41 2 v41_2 := cell_step_plain wt 40 1 v40_2 v40_1 h40_2 h40_1
def v41_3 := mixPlain v40_3 v40_2 (wt 40)
theorem h41_3 : CellOK wt 41 3 v41_3 := cell_step_plain wt 40 2 v40_3 v40_2 h40_3 h40_2
def v41_4 := mixPlain v40_4 v40_3 (wt 40)
theorem h41_4 : CellOK wt 41 4 v41_4 := cell_step_plain wt 40 3 v40_4 v40_3 h40_4 h40_3
def v41_5 := mixPlain v40_5 v40_4 (wt 40)
theorem h41_5 : CellOK wt 41 5 v41_5 := cell_step_plain wt 40 4 v40_5 v40_4 h40_5 h40_4
def v41_6 := mixPlain v40_6 v40_5 (wt 40)
theorem h41_6 : CellOK wt 41 6 v41_6 := cell_step_plain wt 40 5 v40_6 v40_5 h40_6 h40_5
def v41_7 := mixPlain v40_7 v40_6 (wt 40)
theorem h41_7 : CellOK wt 41 7 v41_7 := cell_step_plain wt 40 6 v40_7 v40_6 h40_7 h40_6
def v41_8 := mixPlain v40_8 v40_7 (wt 40)
theorem h41_8 : CellOK wt 41 8 v41_8 := cell_step_plain wt 40 7 v40_8 v40_7 h40_8 h40_7
def v41_9 := mixPlain v40_9 v40_8 (wt 40)
theorem h41_9 : CellOK wt 41 9 v41_9 := cell_step_plain wt 40 8 v40_9 v40_8 h40_9 h40_8
def v41_10 := mixPlain v40_10 v40_9 (wt 40)
theorem h41_10 : CellOK wt 41 10 v41_10 := cell_step_plain wt 40 9 v40_10 v40_9 h40_10 h40_9
def v41_11 := mixPlain v40_11 v40_10 (wt 40)
theorem h41_11 : CellOK wt 41 11 v41_11 := cell_step_plain wt 40 10 v40_11 v40_10 h40_11 h40_10
def v42_1 : ℕ := eval% (mixPlain v41_1 1 (wt 41))
theorem h42_1 : CellOK wt 42 1 v42_1 := by
  have checked : v42_1 = mixPlain v41_1 1 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 0 v41_1 1 h41_1 (cell_unit wt 41)
def v42_2 : ℕ := eval% (mixPlain v41_2 v41_1 (wt 41))
theorem h42_2 : CellOK wt 42 2 v42_2 := by
  have checked : v42_2 = mixPlain v41_2 v41_1 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 1 v41_2 v41_1 h41_2 h41_1
def v42_3 : ℕ := eval% (mixPlain v41_3 v41_2 (wt 41))
theorem h42_3 : CellOK wt 42 3 v42_3 := by
  have checked : v42_3 = mixPlain v41_3 v41_2 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 2 v41_3 v41_2 h41_3 h41_2
def v42_4 : ℕ := eval% (mixPlain v41_4 v41_3 (wt 41))
theorem h42_4 : CellOK wt 42 4 v42_4 := by
  have checked : v42_4 = mixPlain v41_4 v41_3 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 3 v41_4 v41_3 h41_4 h41_3
def v42_5 : ℕ := eval% (mixPlain v41_5 v41_4 (wt 41))
theorem h42_5 : CellOK wt 42 5 v42_5 := by
  have checked : v42_5 = mixPlain v41_5 v41_4 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 4 v41_5 v41_4 h41_5 h41_4
def v42_6 : ℕ := eval% (mixPlain v41_6 v41_5 (wt 41))
theorem h42_6 : CellOK wt 42 6 v42_6 := by
  have checked : v42_6 = mixPlain v41_6 v41_5 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 5 v41_6 v41_5 h41_6 h41_5
def v42_7 : ℕ := eval% (mixPlain v41_7 v41_6 (wt 41))
theorem h42_7 : CellOK wt 42 7 v42_7 := by
  have checked : v42_7 = mixPlain v41_7 v41_6 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 6 v41_7 v41_6 h41_7 h41_6
def v42_8 : ℕ := eval% (mixPlain v41_8 v41_7 (wt 41))
theorem h42_8 : CellOK wt 42 8 v42_8 := by
  have checked : v42_8 = mixPlain v41_8 v41_7 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 7 v41_8 v41_7 h41_8 h41_7
def v42_9 : ℕ := eval% (mixPlain v41_9 v41_8 (wt 41))
theorem h42_9 : CellOK wt 42 9 v42_9 := by
  have checked : v42_9 = mixPlain v41_9 v41_8 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 8 v41_9 v41_8 h41_9 h41_8
def v42_10 : ℕ := eval% (mixPlain v41_10 v41_9 (wt 41))
theorem h42_10 : CellOK wt 42 10 v42_10 := by
  have checked : v42_10 = mixPlain v41_10 v41_9 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 9 v41_10 v41_9 h41_10 h41_9
def v42_11 : ℕ := eval% (mixPlain v41_11 v41_10 (wt 41))
theorem h42_11 : CellOK wt 42 11 v42_11 := by
  have checked : v42_11 = mixPlain v41_11 v41_10 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 10 v41_11 v41_10 h41_11 h41_10
def v43_1 := mixPlain v42_1 1 (wt 42)
theorem h43_1 : CellOK wt 43 1 v43_1 := cell_step_plain wt 42 0 v42_1 1 h42_1 (cell_unit wt 42)
def v43_2 := mixPlain v42_2 v42_1 (wt 42)
theorem h43_2 : CellOK wt 43 2 v43_2 := cell_step_plain wt 42 1 v42_2 v42_1 h42_2 h42_1
def v43_3 := mixPlain v42_3 v42_2 (wt 42)
theorem h43_3 : CellOK wt 43 3 v43_3 := cell_step_plain wt 42 2 v42_3 v42_2 h42_3 h42_2
def v43_4 := mixPlain v42_4 v42_3 (wt 42)
theorem h43_4 : CellOK wt 43 4 v43_4 := cell_step_plain wt 42 3 v42_4 v42_3 h42_4 h42_3
def v43_5 := mixPlain v42_5 v42_4 (wt 42)
theorem h43_5 : CellOK wt 43 5 v43_5 := cell_step_plain wt 42 4 v42_5 v42_4 h42_5 h42_4
def v43_6 := mixPlain v42_6 v42_5 (wt 42)
theorem h43_6 : CellOK wt 43 6 v43_6 := cell_step_plain wt 42 5 v42_6 v42_5 h42_6 h42_5
def v43_7 := mixPlain v42_7 v42_6 (wt 42)
theorem h43_7 : CellOK wt 43 7 v43_7 := cell_step_plain wt 42 6 v42_7 v42_6 h42_7 h42_6
def v43_8 := mixPlain v42_8 v42_7 (wt 42)
theorem h43_8 : CellOK wt 43 8 v43_8 := cell_step_plain wt 42 7 v42_8 v42_7 h42_8 h42_7
def v43_9 := mixPlain v42_9 v42_8 (wt 42)
theorem h43_9 : CellOK wt 43 9 v43_9 := cell_step_plain wt 42 8 v42_9 v42_8 h42_9 h42_8
def v43_10 := mixPlain v42_10 v42_9 (wt 42)
theorem h43_10 : CellOK wt 43 10 v43_10 := cell_step_plain wt 42 9 v42_10 v42_9 h42_10 h42_9
def v43_11 := mixPlain v42_11 v42_10 (wt 42)
theorem h43_11 : CellOK wt 43 11 v43_11 := cell_step_plain wt 42 10 v42_11 v42_10 h42_11 h42_10
def v44_1 : ℕ := eval% (mixPlain v43_1 1 (wt 43))
theorem h44_1 : CellOK wt 44 1 v44_1 := by
  have checked : v44_1 = mixPlain v43_1 1 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 0 v43_1 1 h43_1 (cell_unit wt 43)
def v44_2 : ℕ := eval% (mixPlain v43_2 v43_1 (wt 43))
theorem h44_2 : CellOK wt 44 2 v44_2 := by
  have checked : v44_2 = mixPlain v43_2 v43_1 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 1 v43_2 v43_1 h43_2 h43_1
def v44_3 : ℕ := eval% (mixPlain v43_3 v43_2 (wt 43))
theorem h44_3 : CellOK wt 44 3 v44_3 := by
  have checked : v44_3 = mixPlain v43_3 v43_2 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 2 v43_3 v43_2 h43_3 h43_2
def v44_4 : ℕ := eval% (mixPlain v43_4 v43_3 (wt 43))
theorem h44_4 : CellOK wt 44 4 v44_4 := by
  have checked : v44_4 = mixPlain v43_4 v43_3 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 3 v43_4 v43_3 h43_4 h43_3
def v44_5 : ℕ := eval% (mixPlain v43_5 v43_4 (wt 43))
theorem h44_5 : CellOK wt 44 5 v44_5 := by
  have checked : v44_5 = mixPlain v43_5 v43_4 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 4 v43_5 v43_4 h43_5 h43_4
def v44_6 : ℕ := eval% (mixPlain v43_6 v43_5 (wt 43))
theorem h44_6 : CellOK wt 44 6 v44_6 := by
  have checked : v44_6 = mixPlain v43_6 v43_5 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 5 v43_6 v43_5 h43_6 h43_5
def v44_7 : ℕ := eval% (mixPlain v43_7 v43_6 (wt 43))
theorem h44_7 : CellOK wt 44 7 v44_7 := by
  have checked : v44_7 = mixPlain v43_7 v43_6 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 6 v43_7 v43_6 h43_7 h43_6
def v44_8 : ℕ := eval% (mixPlain v43_8 v43_7 (wt 43))
theorem h44_8 : CellOK wt 44 8 v44_8 := by
  have checked : v44_8 = mixPlain v43_8 v43_7 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 7 v43_8 v43_7 h43_8 h43_7
def v44_9 : ℕ := eval% (mixPlain v43_9 v43_8 (wt 43))
theorem h44_9 : CellOK wt 44 9 v44_9 := by
  have checked : v44_9 = mixPlain v43_9 v43_8 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 8 v43_9 v43_8 h43_9 h43_8
def v44_10 : ℕ := eval% (mixPlain v43_10 v43_9 (wt 43))
theorem h44_10 : CellOK wt 44 10 v44_10 := by
  have checked : v44_10 = mixPlain v43_10 v43_9 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 9 v43_10 v43_9 h43_10 h43_9
def v44_11 : ℕ := eval% (mixPlain v43_11 v43_10 (wt 43))
theorem h44_11 : CellOK wt 44 11 v44_11 := by
  have checked : v44_11 = mixPlain v43_11 v43_10 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 10 v43_11 v43_10 h43_11 h43_10
def v45_1 := mixPlain v44_1 1 (wt 44)
theorem h45_1 : CellOK wt 45 1 v45_1 := cell_step_plain wt 44 0 v44_1 1 h44_1 (cell_unit wt 44)
def v45_2 := mixPlain v44_2 v44_1 (wt 44)
theorem h45_2 : CellOK wt 45 2 v45_2 := cell_step_plain wt 44 1 v44_2 v44_1 h44_2 h44_1
def v45_3 := mixPlain v44_3 v44_2 (wt 44)
theorem h45_3 : CellOK wt 45 3 v45_3 := cell_step_plain wt 44 2 v44_3 v44_2 h44_3 h44_2
def v45_4 := mixPlain v44_4 v44_3 (wt 44)
theorem h45_4 : CellOK wt 45 4 v45_4 := cell_step_plain wt 44 3 v44_4 v44_3 h44_4 h44_3
def v45_5 := mixPlain v44_5 v44_4 (wt 44)
theorem h45_5 : CellOK wt 45 5 v45_5 := cell_step_plain wt 44 4 v44_5 v44_4 h44_5 h44_4
def v45_6 := mixPlain v44_6 v44_5 (wt 44)
theorem h45_6 : CellOK wt 45 6 v45_6 := cell_step_plain wt 44 5 v44_6 v44_5 h44_6 h44_5
def v45_7 := mixPlain v44_7 v44_6 (wt 44)
theorem h45_7 : CellOK wt 45 7 v45_7 := cell_step_plain wt 44 6 v44_7 v44_6 h44_7 h44_6
def v45_8 := mixPlain v44_8 v44_7 (wt 44)
theorem h45_8 : CellOK wt 45 8 v45_8 := cell_step_plain wt 44 7 v44_8 v44_7 h44_8 h44_7
def v45_9 := mixPlain v44_9 v44_8 (wt 44)
theorem h45_9 : CellOK wt 45 9 v45_9 := cell_step_plain wt 44 8 v44_9 v44_8 h44_9 h44_8
def v45_10 := mixPlain v44_10 v44_9 (wt 44)
theorem h45_10 : CellOK wt 45 10 v45_10 := cell_step_plain wt 44 9 v44_10 v44_9 h44_10 h44_9
def v45_11 := mixPlain v44_11 v44_10 (wt 44)
theorem h45_11 : CellOK wt 45 11 v45_11 := cell_step_plain wt 44 10 v44_11 v44_10 h44_11 h44_10
def v46_1 : ℕ := eval% (mixPlain v45_1 1 (wt 45))
theorem h46_1 : CellOK wt 46 1 v46_1 := by
  have checked : v46_1 = mixPlain v45_1 1 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 0 v45_1 1 h45_1 (cell_unit wt 45)
def v46_2 : ℕ := eval% (mixPlain v45_2 v45_1 (wt 45))
theorem h46_2 : CellOK wt 46 2 v46_2 := by
  have checked : v46_2 = mixPlain v45_2 v45_1 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 1 v45_2 v45_1 h45_2 h45_1
def v46_3 : ℕ := eval% (mixPlain v45_3 v45_2 (wt 45))
theorem h46_3 : CellOK wt 46 3 v46_3 := by
  have checked : v46_3 = mixPlain v45_3 v45_2 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 2 v45_3 v45_2 h45_3 h45_2
def v46_4 : ℕ := eval% (mixPlain v45_4 v45_3 (wt 45))
theorem h46_4 : CellOK wt 46 4 v46_4 := by
  have checked : v46_4 = mixPlain v45_4 v45_3 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 3 v45_4 v45_3 h45_4 h45_3
def v46_5 : ℕ := eval% (mixPlain v45_5 v45_4 (wt 45))
theorem h46_5 : CellOK wt 46 5 v46_5 := by
  have checked : v46_5 = mixPlain v45_5 v45_4 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 4 v45_5 v45_4 h45_5 h45_4
def v46_6 : ℕ := eval% (mixPlain v45_6 v45_5 (wt 45))
theorem h46_6 : CellOK wt 46 6 v46_6 := by
  have checked : v46_6 = mixPlain v45_6 v45_5 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 5 v45_6 v45_5 h45_6 h45_5
def v46_7 : ℕ := eval% (mixPlain v45_7 v45_6 (wt 45))
theorem h46_7 : CellOK wt 46 7 v46_7 := by
  have checked : v46_7 = mixPlain v45_7 v45_6 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 6 v45_7 v45_6 h45_7 h45_6
def v46_8 : ℕ := eval% (mixPlain v45_8 v45_7 (wt 45))
theorem h46_8 : CellOK wt 46 8 v46_8 := by
  have checked : v46_8 = mixPlain v45_8 v45_7 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 7 v45_8 v45_7 h45_8 h45_7
def v46_9 : ℕ := eval% (mixPlain v45_9 v45_8 (wt 45))
theorem h46_9 : CellOK wt 46 9 v46_9 := by
  have checked : v46_9 = mixPlain v45_9 v45_8 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 8 v45_9 v45_8 h45_9 h45_8
def v46_10 : ℕ := eval% (mixPlain v45_10 v45_9 (wt 45))
theorem h46_10 : CellOK wt 46 10 v46_10 := by
  have checked : v46_10 = mixPlain v45_10 v45_9 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 9 v45_10 v45_9 h45_10 h45_9
def v46_11 : ℕ := eval% (mixPlain v45_11 v45_10 (wt 45))
theorem h46_11 : CellOK wt 46 11 v46_11 := by
  have checked : v46_11 = mixPlain v45_11 v45_10 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 10 v45_11 v45_10 h45_11 h45_10
def v47_1 := mixPlain v46_1 1 (wt 46)
theorem h47_1 : CellOK wt 47 1 v47_1 := cell_step_plain wt 46 0 v46_1 1 h46_1 (cell_unit wt 46)
def v47_2 := mixPlain v46_2 v46_1 (wt 46)
theorem h47_2 : CellOK wt 47 2 v47_2 := cell_step_plain wt 46 1 v46_2 v46_1 h46_2 h46_1
def v47_3 := mixPlain v46_3 v46_2 (wt 46)
theorem h47_3 : CellOK wt 47 3 v47_3 := cell_step_plain wt 46 2 v46_3 v46_2 h46_3 h46_2
def v47_4 := mixPlain v46_4 v46_3 (wt 46)
theorem h47_4 : CellOK wt 47 4 v47_4 := cell_step_plain wt 46 3 v46_4 v46_3 h46_4 h46_3
def v47_5 := mixPlain v46_5 v46_4 (wt 46)
theorem h47_5 : CellOK wt 47 5 v47_5 := cell_step_plain wt 46 4 v46_5 v46_4 h46_5 h46_4
def v47_6 := mixPlain v46_6 v46_5 (wt 46)
theorem h47_6 : CellOK wt 47 6 v47_6 := cell_step_plain wt 46 5 v46_6 v46_5 h46_6 h46_5
def v47_7 := mixPlain v46_7 v46_6 (wt 46)
theorem h47_7 : CellOK wt 47 7 v47_7 := cell_step_plain wt 46 6 v46_7 v46_6 h46_7 h46_6
def v47_8 := mixPlain v46_8 v46_7 (wt 46)
theorem h47_8 : CellOK wt 47 8 v47_8 := cell_step_plain wt 46 7 v46_8 v46_7 h46_8 h46_7
def v47_9 := mixPlain v46_9 v46_8 (wt 46)
theorem h47_9 : CellOK wt 47 9 v47_9 := cell_step_plain wt 46 8 v46_9 v46_8 h46_9 h46_8
def v47_10 := mixPlain v46_10 v46_9 (wt 46)
theorem h47_10 : CellOK wt 47 10 v47_10 := cell_step_plain wt 46 9 v46_10 v46_9 h46_10 h46_9
def v47_11 := mixPlain v46_11 v46_10 (wt 46)
theorem h47_11 : CellOK wt 47 11 v47_11 := cell_step_plain wt 46 10 v46_11 v46_10 h46_11 h46_10
def v48_1 : ℕ := eval% (mixPlain v47_1 1 (wt 47))
theorem h48_1 : CellOK wt 48 1 v48_1 := by
  have checked : v48_1 = mixPlain v47_1 1 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 0 v47_1 1 h47_1 (cell_unit wt 47)
def v48_2 : ℕ := eval% (mixPlain v47_2 v47_1 (wt 47))
theorem h48_2 : CellOK wt 48 2 v48_2 := by
  have checked : v48_2 = mixPlain v47_2 v47_1 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 1 v47_2 v47_1 h47_2 h47_1
def v48_3 : ℕ := eval% (mixPlain v47_3 v47_2 (wt 47))
theorem h48_3 : CellOK wt 48 3 v48_3 := by
  have checked : v48_3 = mixPlain v47_3 v47_2 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 2 v47_3 v47_2 h47_3 h47_2
def v48_4 : ℕ := eval% (mixPlain v47_4 v47_3 (wt 47))
theorem h48_4 : CellOK wt 48 4 v48_4 := by
  have checked : v48_4 = mixPlain v47_4 v47_3 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 3 v47_4 v47_3 h47_4 h47_3
def v48_5 : ℕ := eval% (mixPlain v47_5 v47_4 (wt 47))
theorem h48_5 : CellOK wt 48 5 v48_5 := by
  have checked : v48_5 = mixPlain v47_5 v47_4 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 4 v47_5 v47_4 h47_5 h47_4
def v48_6 : ℕ := eval% (mixPlain v47_6 v47_5 (wt 47))
theorem h48_6 : CellOK wt 48 6 v48_6 := by
  have checked : v48_6 = mixPlain v47_6 v47_5 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 5 v47_6 v47_5 h47_6 h47_5
def v48_7 : ℕ := eval% (mixPlain v47_7 v47_6 (wt 47))
theorem h48_7 : CellOK wt 48 7 v48_7 := by
  have checked : v48_7 = mixPlain v47_7 v47_6 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 6 v47_7 v47_6 h47_7 h47_6
def v48_8 : ℕ := eval% (mixPlain v47_8 v47_7 (wt 47))
theorem h48_8 : CellOK wt 48 8 v48_8 := by
  have checked : v48_8 = mixPlain v47_8 v47_7 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 7 v47_8 v47_7 h47_8 h47_7
def v48_9 : ℕ := eval% (mixPlain v47_9 v47_8 (wt 47))
theorem h48_9 : CellOK wt 48 9 v48_9 := by
  have checked : v48_9 = mixPlain v47_9 v47_8 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 8 v47_9 v47_8 h47_9 h47_8
def v48_10 : ℕ := eval% (mixPlain v47_10 v47_9 (wt 47))
theorem h48_10 : CellOK wt 48 10 v48_10 := by
  have checked : v48_10 = mixPlain v47_10 v47_9 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 9 v47_10 v47_9 h47_10 h47_9
def v48_11 : ℕ := eval% (mixPlain v47_11 v47_10 (wt 47))
theorem h48_11 : CellOK wt 48 11 v48_11 := by
  have checked : v48_11 = mixPlain v47_11 v47_10 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 10 v47_11 v47_10 h47_11 h47_10
def v49_1 := mixPlain v48_1 1 (wt 48)
theorem h49_1 : CellOK wt 49 1 v49_1 := cell_step_plain wt 48 0 v48_1 1 h48_1 (cell_unit wt 48)
def v49_2 := mixPlain v48_2 v48_1 (wt 48)
theorem h49_2 : CellOK wt 49 2 v49_2 := cell_step_plain wt 48 1 v48_2 v48_1 h48_2 h48_1
def v49_3 := mixPlain v48_3 v48_2 (wt 48)
theorem h49_3 : CellOK wt 49 3 v49_3 := cell_step_plain wt 48 2 v48_3 v48_2 h48_3 h48_2
def v49_4 := mixPlain v48_4 v48_3 (wt 48)
theorem h49_4 : CellOK wt 49 4 v49_4 := cell_step_plain wt 48 3 v48_4 v48_3 h48_4 h48_3
def v49_5 := mixPlain v48_5 v48_4 (wt 48)
theorem h49_5 : CellOK wt 49 5 v49_5 := cell_step_plain wt 48 4 v48_5 v48_4 h48_5 h48_4
def v49_6 := mixPlain v48_6 v48_5 (wt 48)
theorem h49_6 : CellOK wt 49 6 v49_6 := cell_step_plain wt 48 5 v48_6 v48_5 h48_6 h48_5
def v49_7 := mixPlain v48_7 v48_6 (wt 48)
theorem h49_7 : CellOK wt 49 7 v49_7 := cell_step_plain wt 48 6 v48_7 v48_6 h48_7 h48_6
def v49_8 := mixPlain v48_8 v48_7 (wt 48)
theorem h49_8 : CellOK wt 49 8 v49_8 := cell_step_plain wt 48 7 v48_8 v48_7 h48_8 h48_7
def v49_9 := mixPlain v48_9 v48_8 (wt 48)
theorem h49_9 : CellOK wt 49 9 v49_9 := cell_step_plain wt 48 8 v48_9 v48_8 h48_9 h48_8
def v49_10 := mixPlain v48_10 v48_9 (wt 48)
theorem h49_10 : CellOK wt 49 10 v49_10 := cell_step_plain wt 48 9 v48_10 v48_9 h48_10 h48_9
def v49_11 := mixPlain v48_11 v48_10 (wt 48)
theorem h49_11 : CellOK wt 49 11 v49_11 := cell_step_plain wt 48 10 v48_11 v48_10 h48_11 h48_10
def v50_1 : ℕ := eval% (mixPlain v49_1 1 (wt 49))
theorem h50_1 : CellOK wt 50 1 v50_1 := by
  have checked : v50_1 = mixPlain v49_1 1 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 0 v49_1 1 h49_1 (cell_unit wt 49)
def v50_2 : ℕ := eval% (mixPlain v49_2 v49_1 (wt 49))
theorem h50_2 : CellOK wt 50 2 v50_2 := by
  have checked : v50_2 = mixPlain v49_2 v49_1 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 1 v49_2 v49_1 h49_2 h49_1
def v50_3 : ℕ := eval% (mixPlain v49_3 v49_2 (wt 49))
theorem h50_3 : CellOK wt 50 3 v50_3 := by
  have checked : v50_3 = mixPlain v49_3 v49_2 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 2 v49_3 v49_2 h49_3 h49_2
def v50_4 : ℕ := eval% (mixPlain v49_4 v49_3 (wt 49))
theorem h50_4 : CellOK wt 50 4 v50_4 := by
  have checked : v50_4 = mixPlain v49_4 v49_3 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 3 v49_4 v49_3 h49_4 h49_3
def v50_5 : ℕ := eval% (mixPlain v49_5 v49_4 (wt 49))
theorem h50_5 : CellOK wt 50 5 v50_5 := by
  have checked : v50_5 = mixPlain v49_5 v49_4 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 4 v49_5 v49_4 h49_5 h49_4
def v50_6 : ℕ := eval% (mixPlain v49_6 v49_5 (wt 49))
theorem h50_6 : CellOK wt 50 6 v50_6 := by
  have checked : v50_6 = mixPlain v49_6 v49_5 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 5 v49_6 v49_5 h49_6 h49_5
def v50_7 : ℕ := eval% (mixPlain v49_7 v49_6 (wt 49))
theorem h50_7 : CellOK wt 50 7 v50_7 := by
  have checked : v50_7 = mixPlain v49_7 v49_6 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 6 v49_7 v49_6 h49_7 h49_6
def v50_8 : ℕ := eval% (mixPlain v49_8 v49_7 (wt 49))
theorem h50_8 : CellOK wt 50 8 v50_8 := by
  have checked : v50_8 = mixPlain v49_8 v49_7 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 7 v49_8 v49_7 h49_8 h49_7
def v50_9 : ℕ := eval% (mixPlain v49_9 v49_8 (wt 49))
theorem h50_9 : CellOK wt 50 9 v50_9 := by
  have checked : v50_9 = mixPlain v49_9 v49_8 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 8 v49_9 v49_8 h49_9 h49_8
def v50_10 : ℕ := eval% (mixPlain v49_10 v49_9 (wt 49))
theorem h50_10 : CellOK wt 50 10 v50_10 := by
  have checked : v50_10 = mixPlain v49_10 v49_9 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 9 v49_10 v49_9 h49_10 h49_9
def v50_11 : ℕ := eval% (mixPlain v49_11 v49_10 (wt 49))
theorem h50_11 : CellOK wt 50 11 v50_11 := by
  have checked : v50_11 = mixPlain v49_11 v49_10 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 10 v49_11 v49_10 h49_11 h49_10
def v51_1 := mixPlain v50_1 1 (wt 50)
theorem h51_1 : CellOK wt 51 1 v51_1 := cell_step_plain wt 50 0 v50_1 1 h50_1 (cell_unit wt 50)
def v51_2 := mixPlain v50_2 v50_1 (wt 50)
theorem h51_2 : CellOK wt 51 2 v51_2 := cell_step_plain wt 50 1 v50_2 v50_1 h50_2 h50_1
def v51_3 := mixPlain v50_3 v50_2 (wt 50)
theorem h51_3 : CellOK wt 51 3 v51_3 := cell_step_plain wt 50 2 v50_3 v50_2 h50_3 h50_2
def v51_4 := mixPlain v50_4 v50_3 (wt 50)
theorem h51_4 : CellOK wt 51 4 v51_4 := cell_step_plain wt 50 3 v50_4 v50_3 h50_4 h50_3
def v51_5 := mixPlain v50_5 v50_4 (wt 50)
theorem h51_5 : CellOK wt 51 5 v51_5 := cell_step_plain wt 50 4 v50_5 v50_4 h50_5 h50_4
def v51_6 := mixPlain v50_6 v50_5 (wt 50)
theorem h51_6 : CellOK wt 51 6 v51_6 := cell_step_plain wt 50 5 v50_6 v50_5 h50_6 h50_5
def v51_7 := mixPlain v50_7 v50_6 (wt 50)
theorem h51_7 : CellOK wt 51 7 v51_7 := cell_step_plain wt 50 6 v50_7 v50_6 h50_7 h50_6
def v51_8 := mixPlain v50_8 v50_7 (wt 50)
theorem h51_8 : CellOK wt 51 8 v51_8 := cell_step_plain wt 50 7 v50_8 v50_7 h50_8 h50_7
def v51_9 := mixPlain v50_9 v50_8 (wt 50)
theorem h51_9 : CellOK wt 51 9 v51_9 := cell_step_plain wt 50 8 v50_9 v50_8 h50_9 h50_8
def v51_10 := mixPlain v50_10 v50_9 (wt 50)
theorem h51_10 : CellOK wt 51 10 v51_10 := cell_step_plain wt 50 9 v50_10 v50_9 h50_10 h50_9
def v51_11 := mixPlain v50_11 v50_10 (wt 50)
theorem h51_11 : CellOK wt 51 11 v51_11 := cell_step_plain wt 50 10 v50_11 v50_10 h50_11 h50_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_51_11_1796974 : Good wt ⟨51,11,1796974,75850871⟩ := cell_band h51_11 (by decide +kernel)
def v52_1 : ℕ := eval% (mixPlain v51_1 1 (wt 51))
theorem h52_1 : CellOK wt 52 1 v52_1 := by
  have checked : v52_1 = mixPlain v51_1 1 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 0 v51_1 1 h51_1 (cell_unit wt 51)
def v52_2 : ℕ := eval% (mixPlain v51_2 v51_1 (wt 51))
theorem h52_2 : CellOK wt 52 2 v52_2 := by
  have checked : v52_2 = mixPlain v51_2 v51_1 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 1 v51_2 v51_1 h51_2 h51_1
def v52_3 : ℕ := eval% (mixPlain v51_3 v51_2 (wt 51))
theorem h52_3 : CellOK wt 52 3 v52_3 := by
  have checked : v52_3 = mixPlain v51_3 v51_2 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 2 v51_3 v51_2 h51_3 h51_2
def v52_4 : ℕ := eval% (mixPlain v51_4 v51_3 (wt 51))
theorem h52_4 : CellOK wt 52 4 v52_4 := by
  have checked : v52_4 = mixPlain v51_4 v51_3 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 3 v51_4 v51_3 h51_4 h51_3
def v52_5 : ℕ := eval% (mixPlain v51_5 v51_4 (wt 51))
theorem h52_5 : CellOK wt 52 5 v52_5 := by
  have checked : v52_5 = mixPlain v51_5 v51_4 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 4 v51_5 v51_4 h51_5 h51_4
def v52_6 : ℕ := eval% (mixPlain v51_6 v51_5 (wt 51))
theorem h52_6 : CellOK wt 52 6 v52_6 := by
  have checked : v52_6 = mixPlain v51_6 v51_5 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 5 v51_6 v51_5 h51_6 h51_5
def v52_7 : ℕ := eval% (mixPlain v51_7 v51_6 (wt 51))
theorem h52_7 : CellOK wt 52 7 v52_7 := by
  have checked : v52_7 = mixPlain v51_7 v51_6 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 6 v51_7 v51_6 h51_7 h51_6
def v52_8 : ℕ := eval% (mixPlain v51_8 v51_7 (wt 51))
theorem h52_8 : CellOK wt 52 8 v52_8 := by
  have checked : v52_8 = mixPlain v51_8 v51_7 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 7 v51_8 v51_7 h51_8 h51_7
def v52_9 : ℕ := eval% (mixPlain v51_9 v51_8 (wt 51))
theorem h52_9 : CellOK wt 52 9 v52_9 := by
  have checked : v52_9 = mixPlain v51_9 v51_8 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 8 v51_9 v51_8 h51_9 h51_8
def v52_10 : ℕ := eval% (mixPlain v51_10 v51_9 (wt 51))
theorem h52_10 : CellOK wt 52 10 v52_10 := by
  have checked : v52_10 = mixPlain v51_10 v51_9 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 9 v51_10 v51_9 h51_10 h51_9
def v52_11 : ℕ := eval% (mixPlain v51_11 v51_10 (wt 51))
theorem h52_11 : CellOK wt 52 11 v52_11 := by
  have checked : v52_11 = mixPlain v51_11 v51_10 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 10 v51_11 v51_10 h51_11 h51_10
def v53_1 := mixPlain v52_1 1 (wt 52)
theorem h53_1 : CellOK wt 53 1 v53_1 := cell_step_plain wt 52 0 v52_1 1 h52_1 (cell_unit wt 52)
def v53_2 := mixPlain v52_2 v52_1 (wt 52)
theorem h53_2 : CellOK wt 53 2 v53_2 := cell_step_plain wt 52 1 v52_2 v52_1 h52_2 h52_1
def v53_3 := mixPlain v52_3 v52_2 (wt 52)
theorem h53_3 : CellOK wt 53 3 v53_3 := cell_step_plain wt 52 2 v52_3 v52_2 h52_3 h52_2
def v53_4 := mixPlain v52_4 v52_3 (wt 52)
theorem h53_4 : CellOK wt 53 4 v53_4 := cell_step_plain wt 52 3 v52_4 v52_3 h52_4 h52_3
def v53_5 := mixPlain v52_5 v52_4 (wt 52)
theorem h53_5 : CellOK wt 53 5 v53_5 := cell_step_plain wt 52 4 v52_5 v52_4 h52_5 h52_4
def v53_6 := mixPlain v52_6 v52_5 (wt 52)
theorem h53_6 : CellOK wt 53 6 v53_6 := cell_step_plain wt 52 5 v52_6 v52_5 h52_6 h52_5
def v53_7 := mixPlain v52_7 v52_6 (wt 52)
theorem h53_7 : CellOK wt 53 7 v53_7 := cell_step_plain wt 52 6 v52_7 v52_6 h52_7 h52_6
def v53_8 := mixPlain v52_8 v52_7 (wt 52)
theorem h53_8 : CellOK wt 53 8 v53_8 := cell_step_plain wt 52 7 v52_8 v52_7 h52_8 h52_7
def v53_9 := mixPlain v52_9 v52_8 (wt 52)
theorem h53_9 : CellOK wt 53 9 v53_9 := cell_step_plain wt 52 8 v52_9 v52_8 h52_9 h52_8
def v53_10 := mixPlain v52_10 v52_9 (wt 52)
theorem h53_10 : CellOK wt 53 10 v53_10 := cell_step_plain wt 52 9 v52_10 v52_9 h52_10 h52_9
def v53_11 := mixPlain v52_11 v52_10 (wt 52)
theorem h53_11 : CellOK wt 53 11 v53_11 := cell_step_plain wt 52 10 v52_11 v52_10 h52_11 h52_10
def v54_1 : ℕ := eval% (mixPlain v53_1 1 (wt 53))
theorem h54_1 : CellOK wt 54 1 v54_1 := by
  have checked : v54_1 = mixPlain v53_1 1 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 0 v53_1 1 h53_1 (cell_unit wt 53)
def v54_2 : ℕ := eval% (mixPlain v53_2 v53_1 (wt 53))
theorem h54_2 : CellOK wt 54 2 v54_2 := by
  have checked : v54_2 = mixPlain v53_2 v53_1 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 1 v53_2 v53_1 h53_2 h53_1
def v54_3 : ℕ := eval% (mixPlain v53_3 v53_2 (wt 53))
theorem h54_3 : CellOK wt 54 3 v54_3 := by
  have checked : v54_3 = mixPlain v53_3 v53_2 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 2 v53_3 v53_2 h53_3 h53_2
def v54_4 : ℕ := eval% (mixPlain v53_4 v53_3 (wt 53))
theorem h54_4 : CellOK wt 54 4 v54_4 := by
  have checked : v54_4 = mixPlain v53_4 v53_3 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 3 v53_4 v53_3 h53_4 h53_3
def v54_5 : ℕ := eval% (mixPlain v53_5 v53_4 (wt 53))
theorem h54_5 : CellOK wt 54 5 v54_5 := by
  have checked : v54_5 = mixPlain v53_5 v53_4 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 4 v53_5 v53_4 h53_5 h53_4
def v54_6 : ℕ := eval% (mixPlain v53_6 v53_5 (wt 53))
theorem h54_6 : CellOK wt 54 6 v54_6 := by
  have checked : v54_6 = mixPlain v53_6 v53_5 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 5 v53_6 v53_5 h53_6 h53_5
def v54_7 : ℕ := eval% (mixPlain v53_7 v53_6 (wt 53))
theorem h54_7 : CellOK wt 54 7 v54_7 := by
  have checked : v54_7 = mixPlain v53_7 v53_6 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 6 v53_7 v53_6 h53_7 h53_6
def v54_8 : ℕ := eval% (mixPlain v53_8 v53_7 (wt 53))
theorem h54_8 : CellOK wt 54 8 v54_8 := by
  have checked : v54_8 = mixPlain v53_8 v53_7 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 7 v53_8 v53_7 h53_8 h53_7
def v54_9 : ℕ := eval% (mixPlain v53_9 v53_8 (wt 53))
theorem h54_9 : CellOK wt 54 9 v54_9 := by
  have checked : v54_9 = mixPlain v53_9 v53_8 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 8 v53_9 v53_8 h53_9 h53_8
def v54_10 : ℕ := eval% (mixPlain v53_10 v53_9 (wt 53))
theorem h54_10 : CellOK wt 54 10 v54_10 := by
  have checked : v54_10 = mixPlain v53_10 v53_9 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 9 v53_10 v53_9 h53_10 h53_9
def v54_11 : ℕ := eval% (mixPlain v53_11 v53_10 (wt 53))
theorem h54_11 : CellOK wt 54 11 v54_11 := by
  have checked : v54_11 = mixPlain v53_11 v53_10 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 10 v53_11 v53_10 h53_11 h53_10
def v55_1 := clip (mixPlain v54_1 0 (wt 54)) 19818667
theorem h55_1 : CellOK wt 55 1 v55_1 := cell_cut (cell_step_plain wt 54 0 v54_1 0 h54_1 (cell_empty wt 54 0)) 19818667
def v55_2 := mixPlain v54_2 v54_1 (wt 54)
theorem h55_2 : CellOK wt 55 2 v55_2 := cell_step_plain wt 54 1 v54_2 v54_1 h54_2 h54_1
def v55_3 := mixPlain v54_3 v54_2 (wt 54)
theorem h55_3 : CellOK wt 55 3 v55_3 := cell_step_plain wt 54 2 v54_3 v54_2 h54_3 h54_2
def v55_4 := mixPlain v54_4 v54_3 (wt 54)
theorem h55_4 : CellOK wt 55 4 v55_4 := cell_step_plain wt 54 3 v54_4 v54_3 h54_4 h54_3
def v55_5 := mixPlain v54_5 v54_4 (wt 54)
theorem h55_5 : CellOK wt 55 5 v55_5 := cell_step_plain wt 54 4 v54_5 v54_4 h54_5 h54_4
def v55_6 := mixPlain v54_6 v54_5 (wt 54)
theorem h55_6 : CellOK wt 55 6 v55_6 := cell_step_plain wt 54 5 v54_6 v54_5 h54_6 h54_5
def v55_7 := mixPlain v54_7 v54_6 (wt 54)
theorem h55_7 : CellOK wt 55 7 v55_7 := cell_step_plain wt 54 6 v54_7 v54_6 h54_7 h54_6
def v55_8 := mixPlain v54_8 v54_7 (wt 54)
theorem h55_8 : CellOK wt 55 8 v55_8 := cell_step_plain wt 54 7 v54_8 v54_7 h54_8 h54_7
def v55_9 := mixPlain v54_9 v54_8 (wt 54)
theorem h55_9 : CellOK wt 55 9 v55_9 := cell_step_plain wt 54 8 v54_9 v54_8 h54_9 h54_8
def v55_10 := mixPlain v54_10 v54_9 (wt 54)
theorem h55_10 : CellOK wt 55 10 v55_10 := cell_step_plain wt 54 9 v54_10 v54_9 h54_10 h54_9
def v55_11 := mixPlain v54_11 v54_10 (wt 54)
theorem h55_11 : CellOK wt 55 11 v55_11 := cell_step_plain wt 54 10 v54_11 v54_10 h54_11 h54_10
def v56_1 : ℕ := eval% (clip (mixPlain v55_1 0 (wt 55)) 4357894)
theorem h56_1 : CellOK wt 56 1 v56_1 := by
  have checked : v56_1 = clip (mixPlain v55_1 0 (wt 55)) 4357894 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 55 0 v55_1 0 h55_1 (cell_empty wt 55 0)) 4357894
def v56_2 : ℕ := eval% (clip (mixPlain v55_2 v55_1 (wt 55)) 44349248)
theorem h56_2 : CellOK wt 56 2 v56_2 := by
  have checked : v56_2 = clip (mixPlain v55_2 v55_1 (wt 55)) 44349248 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 55 1 v55_2 v55_1 h55_2 h55_1) 44349248
def v56_3 : ℕ := eval% (mixPlain v55_3 v55_2 (wt 55))
theorem h56_3 : CellOK wt 56 3 v56_3 := by
  have checked : v56_3 = mixPlain v55_3 v55_2 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 2 v55_3 v55_2 h55_3 h55_2
def v56_4 : ℕ := eval% (mixPlain v55_4 v55_3 (wt 55))
theorem h56_4 : CellOK wt 56 4 v56_4 := by
  have checked : v56_4 = mixPlain v55_4 v55_3 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 3 v55_4 v55_3 h55_4 h55_3
def v56_5 : ℕ := eval% (mixPlain v55_5 v55_4 (wt 55))
theorem h56_5 : CellOK wt 56 5 v56_5 := by
  have checked : v56_5 = mixPlain v55_5 v55_4 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 4 v55_5 v55_4 h55_5 h55_4
def v56_6 : ℕ := eval% (mixPlain v55_6 v55_5 (wt 55))
theorem h56_6 : CellOK wt 56 6 v56_6 := by
  have checked : v56_6 = mixPlain v55_6 v55_5 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 5 v55_6 v55_5 h55_6 h55_5
def v56_7 : ℕ := eval% (mixPlain v55_7 v55_6 (wt 55))
theorem h56_7 : CellOK wt 56 7 v56_7 := by
  have checked : v56_7 = mixPlain v55_7 v55_6 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 6 v55_7 v55_6 h55_7 h55_6
def v56_8 : ℕ := eval% (mixPlain v55_8 v55_7 (wt 55))
theorem h56_8 : CellOK wt 56 8 v56_8 := by
  have checked : v56_8 = mixPlain v55_8 v55_7 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 7 v55_8 v55_7 h55_8 h55_7
def v56_9 : ℕ := eval% (mixPlain v55_9 v55_8 (wt 55))
theorem h56_9 : CellOK wt 56 9 v56_9 := by
  have checked : v56_9 = mixPlain v55_9 v55_8 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 8 v55_9 v55_8 h55_9 h55_8
def v56_10 : ℕ := eval% (mixPlain v55_10 v55_9 (wt 55))
theorem h56_10 : CellOK wt 56 10 v56_10 := by
  have checked : v56_10 = mixPlain v55_10 v55_9 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 9 v55_10 v55_9 h55_10 h55_9
def v56_11 : ℕ := eval% (mixPlain v55_11 v55_10 (wt 55))
theorem h56_11 : CellOK wt 56 11 v56_11 := by
  have checked : v56_11 = mixPlain v55_11 v55_10 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 10 v55_11 v55_10 h55_11 h55_10
def v57_2 := clip (mixPlain v56_2 v56_1 (wt 56)) 30336392
theorem h57_2 : CellOK wt 57 2 v57_2 := cell_cut (cell_step_plain wt 56 1 v56_2 v56_1 h56_2 h56_1) 30336392
def v57_3 := clip (mixPlain v56_3 v56_2 (wt 56)) 70327746
theorem h57_3 : CellOK wt 57 3 v57_3 := cell_cut (cell_step_plain wt 56 2 v56_3 v56_2 h56_3 h56_2) 70327746
def v57_4 := mixPlain v56_4 v56_3 (wt 56)
theorem h57_4 : CellOK wt 57 4 v57_4 := cell_step_plain wt 56 3 v56_4 v56_3 h56_4 h56_3
def v57_5 := mixPlain v56_5 v56_4 (wt 56)
theorem h57_5 : CellOK wt 57 5 v57_5 := cell_step_plain wt 56 4 v56_5 v56_4 h56_5 h56_4
def v57_6 := mixPlain v56_6 v56_5 (wt 56)
theorem h57_6 : CellOK wt 57 6 v57_6 := cell_step_plain wt 56 5 v56_6 v56_5 h56_6 h56_5
def v57_7 := mixPlain v56_7 v56_6 (wt 56)
theorem h57_7 : CellOK wt 57 7 v57_7 := cell_step_plain wt 56 6 v56_7 v56_6 h56_7 h56_6
def v57_8 := mixPlain v56_8 v56_7 (wt 56)
theorem h57_8 : CellOK wt 57 8 v57_8 := cell_step_plain wt 56 7 v56_8 v56_7 h56_8 h56_7
def v57_9 := mixPlain v56_9 v56_8 (wt 56)
theorem h57_9 : CellOK wt 57 9 v57_9 := cell_step_plain wt 56 8 v56_9 v56_8 h56_9 h56_8
def v57_10 := mixPlain v56_10 v56_9 (wt 56)
theorem h57_10 : CellOK wt 57 10 v57_10 := cell_step_plain wt 56 9 v56_10 v56_9 h56_10 h56_9
def v57_11 := mixPlain v56_11 v56_10 (wt 56)
theorem h57_11 : CellOK wt 57 11 v57_11 := cell_step_plain wt 56 10 v56_11 v56_10 h56_11 h56_10
def v58_2 : ℕ := eval% (clip (mixPlain v57_2 0 (wt 57)) 14987262)
theorem h58_2 : CellOK wt 58 2 v58_2 := by
  have checked : v58_2 = clip (mixPlain v57_2 0 (wt 57)) 14987262 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 57 1 v57_2 0 h57_2 (cell_empty wt 57 1)) 14987262
def v58_3 : ℕ := eval% (clip (mixPlain v57_3 v57_2 (wt 57)) 57062425)
theorem h58_3 : CellOK wt 58 3 v58_3 := by
  have checked : v58_3 = clip (mixPlain v57_3 v57_2 (wt 57)) 57062425 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 57 2 v57_3 v57_2 h57_3 h57_2) 57062425
def v58_4 : ℕ := eval% (clip (mixPlain v57_4 v57_3 (wt 57)) 97053779)
theorem h58_4 : CellOK wt 58 4 v58_4 := by
  have checked : v58_4 = clip (mixPlain v57_4 v57_3 (wt 57)) 97053779 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 57 3 v57_4 v57_3 h57_4 h57_3) 97053779
def v58_5 : ℕ := eval% (mixPlain v57_5 v57_4 (wt 57))
theorem h58_5 : CellOK wt 58 5 v58_5 := by
  have checked : v58_5 = mixPlain v57_5 v57_4 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 4 v57_5 v57_4 h57_5 h57_4
def v58_6 : ℕ := eval% (mixPlain v57_6 v57_5 (wt 57))
theorem h58_6 : CellOK wt 58 6 v58_6 := by
  have checked : v58_6 = mixPlain v57_6 v57_5 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 5 v57_6 v57_5 h57_6 h57_5
def v58_7 : ℕ := eval% (mixPlain v57_7 v57_6 (wt 57))
theorem h58_7 : CellOK wt 58 7 v58_7 := by
  have checked : v58_7 = mixPlain v57_7 v57_6 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 6 v57_7 v57_6 h57_7 h57_6
def v58_8 : ℕ := eval% (mixPlain v57_8 v57_7 (wt 57))
theorem h58_8 : CellOK wt 58 8 v58_8 := by
  have checked : v58_8 = mixPlain v57_8 v57_7 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 7 v57_8 v57_7 h57_8 h57_7
def v58_9 : ℕ := eval% (mixPlain v57_9 v57_8 (wt 57))
theorem h58_9 : CellOK wt 58 9 v58_9 := by
  have checked : v58_9 = mixPlain v57_9 v57_8 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 8 v57_9 v57_8 h57_9 h57_8
def v58_10 : ℕ := eval% (mixPlain v57_10 v57_9 (wt 57))
theorem h58_10 : CellOK wt 58 10 v58_10 := by
  have checked : v58_10 = mixPlain v57_10 v57_9 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 9 v57_10 v57_9 h57_10 h57_9
def v58_11 : ℕ := eval% (mixPlain v57_11 v57_10 (wt 57))
theorem h58_11 : CellOK wt 58 11 v58_11 := by
  have checked : v58_11 = mixPlain v57_11 v57_10 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 10 v57_11 v57_10 h57_11 h57_10
def v59_3 := clip (mixPlain v58_3 v58_2 (wt 58)) 45695807
theorem h59_3 : CellOK wt 59 3 v59_3 := cell_cut (cell_step_plain wt 58 2 v58_3 v58_2 h58_3 h58_2) 45695807
def v59_4 := clip (mixPlain v58_4 v58_3 (wt 58)) 87770970
theorem h59_4 : CellOK wt 59 4 v59_4 := cell_cut (cell_step_plain wt 58 3 v58_4 v58_3 h58_4 h58_3) 87770970
def v59_5 := clip (mixPlain v58_5 v58_4 (wt 58)) 127762324
theorem h59_5 : CellOK wt 59 5 v59_5 := cell_cut (cell_step_plain wt 58 4 v58_5 v58_4 h58_5 h58_4) 127762324
def v59_6 := mixPlain v58_6 v58_5 (wt 58)
theorem h59_6 : CellOK wt 59 6 v59_6 := cell_step_plain wt 58 5 v58_6 v58_5 h58_6 h58_5
def v59_7 := mixPlain v58_7 v58_6 (wt 58)
theorem h59_7 : CellOK wt 59 7 v59_7 := cell_step_plain wt 58 6 v58_7 v58_6 h58_7 h58_6
def v59_8 := mixPlain v58_8 v58_7 (wt 58)
theorem h59_8 : CellOK wt 59 8 v59_8 := cell_step_plain wt 58 7 v58_8 v58_7 h58_8 h58_7
def v59_9 := mixPlain v58_9 v58_8 (wt 58)
theorem h59_9 : CellOK wt 59 9 v59_9 := cell_step_plain wt 58 8 v58_9 v58_8 h58_9 h58_8
def v59_10 := clip (mixPlain v58_10 v58_9 (wt 58)) 220000000
theorem h59_10 : CellOK wt 59 10 v59_10 := cell_cut (cell_step_plain wt 58 9 v58_10 v58_9 h58_10 h58_9) 220000000
def v59_11 := clip (mixPlain v58_11 v58_10 (wt 58)) 220000000
theorem h59_11 : CellOK wt 59 11 v59_11 := cell_cut (cell_step_plain wt 58 10 v58_11 v58_10 h58_11 h58_10) 220000000
def v60_3 : ℕ := eval% (clip (mixPlain v59_3 0 (wt 59)) 32692729)
theorem h60_3 : CellOK wt 60 3 v60_3 := by
  have checked : v60_3 = clip (mixPlain v59_3 0 (wt 59)) 32692729 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 2 v59_3 0 h59_3 (cell_empty wt 59 2)) 32692729
def v60_4 : ℕ := eval% (clip (mixPlain v59_4 v59_3 (wt 59)) 82707782)
theorem h60_4 : CellOK wt 60 4 v60_4 := by
  have checked : v60_4 = clip (mixPlain v59_4 v59_3 (wt 59)) 82707782 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 3 v59_4 v59_3 h59_4 h59_3) 82707782
def v60_5 : ℕ := eval% (clip (mixPlain v59_5 v59_4 (wt 59)) 124782945)
theorem h60_5 : CellOK wt 60 5 v60_5 := by
  have checked : v60_5 = clip (mixPlain v59_5 v59_4 (wt 59)) 124782945 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 4 v59_5 v59_4 h59_5 h59_4) 124782945
def v60_6 : ℕ := eval% (clip (mixPlain v59_6 v59_5 (wt 59)) 164774299)
theorem h60_6 : CellOK wt 60 6 v60_6 := by
  have checked : v60_6 = clip (mixPlain v59_6 v59_5 (wt 59)) 164774299 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 5 v59_6 v59_5 h59_6 h59_5) 164774299
def v60_7 : ℕ := eval% (mixPlain v59_7 v59_6 (wt 59))
theorem h60_7 : CellOK wt 60 7 v60_7 := by
  have checked : v60_7 = mixPlain v59_7 v59_6 (wt 59) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 59 6 v59_7 v59_6 h59_7 h59_6
def v60_8 : ℕ := eval% (mixPlain v59_8 v59_7 (wt 59))
theorem h60_8 : CellOK wt 60 8 v60_8 := by
  have checked : v60_8 = mixPlain v59_8 v59_7 (wt 59) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 59 7 v59_8 v59_7 h59_8 h59_7
def v60_9 : ℕ := eval% (clip (mixPlain v59_9 v59_8 (wt 59)) 220000000)
theorem h60_9 : CellOK wt 60 9 v60_9 := by
  have checked : v60_9 = clip (mixPlain v59_9 v59_8 (wt 59)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 8 v59_9 v59_8 h59_9 h59_8) 220000000
def v60_10 : ℕ := eval% (clip (mixPlain v59_10 v59_9 (wt 59)) 220000000)
theorem h60_10 : CellOK wt 60 10 v60_10 := by
  have checked : v60_10 = clip (mixPlain v59_10 v59_9 (wt 59)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 9 v59_10 v59_9 h59_10 h59_9) 220000000
def v60_11 : ℕ := eval% (clip (mixPlain v59_11 v59_10 (wt 59)) 220000000)
theorem h60_11 : CellOK wt 60 11 v60_11 := by
  have checked : v60_11 = clip (mixPlain v59_11 v59_10 (wt 59)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 10 v59_11 v59_10 h59_11 h59_10) 220000000
def v61_3 := clip (mixPlain v60_3 0 (wt 60)) 17930371
theorem h61_3 : CellOK wt 61 3 v61_3 := cell_cut (cell_step_plain wt 60 2 v60_3 0 h60_3 (cell_empty wt 60 2)) 17930371
def v61_4 := clip (mixPlain v60_4 v60_3 (wt 60)) 71671695
theorem h61_4 : CellOK wt 61 4 v61_4 := cell_cut (cell_step_plain wt 60 3 v60_4 v60_3 h60_4 h60_3) 71671695
def v61_5 := clip (mixPlain v60_5 v60_4 (wt 60)) 121686748
theorem h61_5 : CellOK wt 61 5 v61_5 := cell_cut (cell_step_plain wt 60 4 v60_5 v60_4 h60_5 h60_4) 121686748
def v61_6 := clip (mixPlain v60_6 v60_5 (wt 60)) 163761911
theorem h61_6 : CellOK wt 61 6 v61_6 := cell_cut (cell_step_plain wt 60 5 v60_6 v60_5 h60_6 h60_5) 163761911
def v61_7 := clip (mixPlain v60_7 v60_6 (wt 60)) 203753265
theorem h61_7 : CellOK wt 61 7 v61_7 := cell_cut (cell_step_plain wt 60 6 v60_7 v60_6 h60_7 h60_6) 203753265
def v61_8 := clip (mixPlain v60_8 v60_7 (wt 60)) 220000000
theorem h61_8 : CellOK wt 61 8 v61_8 := cell_cut (cell_step_plain wt 60 7 v60_8 v60_7 h60_8 h60_7) 220000000
def v61_9 := clip (mixPlain v60_9 v60_8 (wt 60)) 220000000
theorem h61_9 : CellOK wt 61 9 v61_9 := cell_cut (cell_step_plain wt 60 8 v60_9 v60_8 h60_9 h60_8) 220000000
def v61_10 := clip (mixPlain v60_10 v60_9 (wt 60)) 220000000
theorem h61_10 : CellOK wt 61 10 v61_10 := cell_cut (cell_step_plain wt 60 9 v60_10 v60_9 h60_10 h60_9) 220000000
def v61_11 := clip (mixPlain v60_11 v60_10 (wt 60)) 220000000
theorem h61_11 : CellOK wt 61 11 v61_11 := cell_cut (cell_step_plain wt 60 10 v60_11 v60_10 h60_11 h60_10) 220000000
def v62_4 : ℕ := eval% (clip (mixPlain v61_4 v61_3 (wt 61)) 57921725)
theorem h62_4 : CellOK wt 62 4 v62_4 := by
  have checked : v62_4 = clip (mixPlain v61_4 v61_3 (wt 61)) 57921725 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 3 v61_4 v61_3 h61_4 h61_3) 57921725
def v62_5 : ℕ := eval% (clip (mixPlain v61_5 v61_4 (wt 61)) 111663049)
theorem h62_5 : CellOK wt 62 5 v62_5 := by
  have checked : v62_5 = clip (mixPlain v61_5 v61_4 (wt 61)) 111663049 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 4 v61_5 v61_4 h61_5 h61_4) 111663049
def v62_6 : ℕ := eval% (clip (mixPlain v61_6 v61_5 (wt 61)) 161678102)
theorem h62_6 : CellOK wt 62 6 v62_6 := by
  have checked : v62_6 = clip (mixPlain v61_6 v61_5 (wt 61)) 161678102 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 5 v61_6 v61_5 h61_6 h61_5) 161678102
def v62_7 : ℕ := eval% (clip (mixPlain v61_7 v61_6 (wt 61)) 203753265)
theorem h62_7 : CellOK wt 62 7 v62_7 := by
  have checked : v62_7 = clip (mixPlain v61_7 v61_6 (wt 61)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 6 v61_7 v61_6 h61_7 h61_6) 203753265
def v62_8 : ℕ := eval% (clip (mixPlain v61_8 v61_7 (wt 61)) 220000000)
theorem h62_8 : CellOK wt 62 8 v62_8 := by
  have checked : v62_8 = clip (mixPlain v61_8 v61_7 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 7 v61_8 v61_7 h61_8 h61_7) 220000000
def v62_9 : ℕ := eval% (clip (mixPlain v61_9 v61_8 (wt 61)) 220000000)
theorem h62_9 : CellOK wt 62 9 v62_9 := by
  have checked : v62_9 = clip (mixPlain v61_9 v61_8 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 8 v61_9 v61_8 h61_9 h61_8) 220000000
def v62_10 : ℕ := eval% (clip (mixPlain v61_10 v61_9 (wt 61)) 220000000)
theorem h62_10 : CellOK wt 62 10 v62_10 := by
  have checked : v62_10 = clip (mixPlain v61_10 v61_9 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 9 v61_10 v61_9 h61_10 h61_9) 220000000
def v62_11 : ℕ := eval% (clip (mixPlain v61_11 v61_10 (wt 61)) 220000000)
theorem h62_11 : CellOK wt 62 11 v62_11 := by
  have checked : v62_11 = clip (mixPlain v61_11 v61_10 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 10 v61_11 v61_10 h61_11 h61_10) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_62_11_1796974 : Good wt ⟨62,11,1796974,202931593⟩ := cell_band h62_11 (by decide +kernel)
def v63_4 := clip (mixPlain v62_4 0 (wt 62)) 39587191
theorem h63_4 : CellOK wt 63 4 v63_4 := cell_cut (cell_step_plain wt 62 3 v62_4 0 h62_4 (cell_empty wt 62 3)) 39587191
def v63_5 := clip (mixPlain v62_5 v62_4 (wt 62)) 99996888
theorem h63_5 : CellOK wt 63 5 v63_5 := cell_cut (cell_step_plain wt 62 4 v62_5 v62_4 h62_5 h62_4) 99996888
def v63_6 := clip (mixPlain v62_6 v62_5 (wt 62)) 153738212
theorem h63_6 : CellOK wt 63 6 v63_6 := cell_cut (cell_step_plain wt 62 5 v62_6 v62_5 h62_6 h62_5) 153738212
def v63_7 := clip (mixPlain v62_7 v62_6 (wt 62)) 203753265
theorem h63_7 : CellOK wt 63 7 v63_7 := cell_cut (cell_step_plain wt 62 6 v62_7 v62_6 h62_7 h62_6) 203753265
def v63_8 := clip (mixPlain v62_8 v62_7 (wt 62)) 220000000
theorem h63_8 : CellOK wt 63 8 v63_8 := cell_cut (cell_step_plain wt 62 7 v62_8 v62_7 h62_8 h62_7) 220000000
def v63_9 := clip (mixPlain v62_9 v62_8 (wt 62)) 220000000
theorem h63_9 : CellOK wt 63 9 v63_9 := cell_cut (cell_step_plain wt 62 8 v62_9 v62_8 h62_9 h62_8) 220000000
def v63_10 := clip (mixPlain v62_10 v62_9 (wt 62)) 220000000
theorem h63_10 : CellOK wt 63 10 v63_10 := cell_cut (cell_step_plain wt 62 9 v62_10 v62_9 h62_10 h62_9) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_63_10_2094317 : Good wt ⟨63,10,2094317,185392425⟩ := cell_band h63_10 (by decide +kernel)
def v63_11 := clip (mixPlain v62_11 v62_10 (wt 62)) 220000000
theorem h63_11 : CellOK wt 63 11 v63_11 := cell_cut (cell_step_plain wt 62 10 v62_11 v62_10 h62_11 h62_10) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_63_11_1796974 : Good wt ⟨63,11,1796974,220000000⟩ := cell_band h63_11 (by decide +kernel)
def v64_4 : ℕ := eval% (clip (mixPlain v63_4 0 (wt 63)) 27787729)
theorem h64_4 : CellOK wt 64 4 v64_4 := by
  have checked : v64_4 = clip (mixPlain v63_4 0 (wt 63)) 27787729 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 3 v63_4 0 h63_4 (cell_empty wt 63 3)) 27787729
def v64_5 : ℕ := eval% (clip (mixPlain v63_5 v63_4 (wt 63)) 89602244)
theorem h64_5 : CellOK wt 64 5 v64_5 := by
  have checked : v64_5 = clip (mixPlain v63_5 v63_4 (wt 63)) 89602244 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 4 v63_5 v63_4 h63_5 h63_4) 89602244
def v64_6 : ℕ := eval% (clip (mixPlain v63_6 v63_5 (wt 63)) 150011941)
theorem h64_6 : CellOK wt 64 6 v64_6 := by
  have checked : v64_6 = clip (mixPlain v63_6 v63_5 (wt 63)) 150011941 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 5 v63_6 v63_5 h63_6 h63_5) 150011941
def v64_7 : ℕ := eval% (clip (mixPlain v63_7 v63_6 (wt 63)) 203753265)
theorem h64_7 : CellOK wt 64 7 v64_7 := by
  have checked : v64_7 = clip (mixPlain v63_7 v63_6 (wt 63)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 6 v63_7 v63_6 h63_7 h63_6) 203753265
def v64_8 : ℕ := eval% (clip (mixPlain v63_8 v63_7 (wt 63)) 220000000)
theorem h64_8 : CellOK wt 64 8 v64_8 := by
  have checked : v64_8 = clip (mixPlain v63_8 v63_7 (wt 63)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 7 v63_8 v63_7 h63_8 h63_7) 220000000
def v64_9 : ℕ := eval% (clip (mixPlain v63_9 v63_8 (wt 63)) 220000000)
theorem h64_9 : CellOK wt 64 9 v64_9 := by
  have checked : v64_9 = clip (mixPlain v63_9 v63_8 (wt 63)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 8 v63_9 v63_8 h63_9 h63_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_64_9_4125174 : Good wt ⟨64,9,4125174,166658874⟩ := cell_band h64_9 (by decide +kernel)
def v64_10 : ℕ := eval% (clip (mixPlain v63_10 v63_9 (wt 63)) 220000000)
theorem h64_10 : CellOK wt 64 10 v64_10 := by
  have checked : v64_10 = clip (mixPlain v63_10 v63_9 (wt 63)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 9 v63_10 v63_9 h63_10 h63_9) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_64_10_2094317 : Good wt ⟨64,10,2094317,205484133⟩ := cell_band h64_10 (by decide +kernel)
def v65_4 := clip (mixPlain v64_4 0 (wt 64)) 16831541
theorem h65_4 : CellOK wt 65 4 v65_4 := cell_cut (cell_step_plain wt 64 3 v64_4 0 h64_4 (cell_empty wt 64 3)) 16831541
def v65_5 := clip (mixPlain v64_5 v64_4 (wt 64)) 81529053
theorem h65_5 : CellOK wt 65 5 v65_5 := cell_cut (cell_step_plain wt 64 4 v64_5 v64_4 h64_5 h64_4) 81529053
def v65_6 := clip (mixPlain v64_6 v64_5 (wt 64)) 143343568
theorem h65_6 : CellOK wt 65 6 v65_6 := cell_cut (cell_step_plain wt 64 5 v64_6 v64_5 h64_6 h64_5) 143343568
def v65_7 := clip (mixPlain v64_7 v64_6 (wt 64)) 203753265
theorem h65_7 : CellOK wt 65 7 v65_7 := cell_cut (cell_step_plain wt 64 6 v64_7 v64_6 h64_7 h64_6) 203753265
def v65_8 := clip (mixPlain v64_8 v64_7 (wt 64)) 220000000
theorem h65_8 : CellOK wt 65 8 v65_8 := cell_cut (cell_step_plain wt 64 7 v64_8 v64_7 h64_8 h64_7) 220000000
def v65_9 := clip (mixPlain v64_9 v64_8 (wt 64)) 220000000
theorem h65_9 : CellOK wt 65 9 v65_9 := cell_cut (cell_step_plain wt 64 8 v64_9 v64_8 h64_9 h64_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_65_9_4125174 : Good wt ⟨65,9,4125174,179766350⟩ := cell_band h65_9 (by decide +kernel)
def v66_4 : ℕ := eval% (clip (mixPlain v65_4 0 (wt 65)) 8031604)
theorem h66_4 : CellOK wt 66 4 v66_4 := by
  have checked : v66_4 = clip (mixPlain v65_4 0 (wt 65)) 8031604 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 3 v65_4 0 h65_4 (cell_empty wt 65 3)) 8031604
def v66_5 : ℕ := eval% (clip (mixPlain v65_5 v65_4 (wt 65)) 77241238)
theorem h66_5 : CellOK wt 66 5 v66_5 := by
  have checked : v66_5 = clip (mixPlain v65_5 v65_4 (wt 65)) 77241238 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 4 v65_5 v65_4 h65_5 h65_4) 77241238
def v66_6 : ℕ := eval% (clip (mixPlain v65_6 v65_5 (wt 65)) 141938750)
theorem h66_6 : CellOK wt 66 6 v66_6 := by
  have checked : v66_6 = clip (mixPlain v65_6 v65_5 (wt 65)) 141938750 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 5 v65_6 v65_5 h65_6 h65_5) 141938750
def v66_7 : ℕ := eval% (clip (mixPlain v65_7 v65_6 (wt 65)) 203753265)
theorem h66_7 : CellOK wt 66 7 v66_7 := by
  have checked : v66_7 = clip (mixPlain v65_7 v65_6 (wt 65)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 6 v65_7 v65_6 h65_7 h65_6) 203753265
def v66_8 : ℕ := eval% (clip (mixPlain v65_8 v65_7 (wt 65)) 220000000)
theorem h66_8 : CellOK wt 66 8 v66_8 := by
  have checked : v66_8 = clip (mixPlain v65_8 v65_7 (wt 65)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 7 v65_8 v65_7 h65_8 h65_7) 220000000
def v66_9 : ℕ := eval% (clip (mixPlain v65_9 v65_8 (wt 65)) 220000000)
theorem h66_9 : CellOK wt 66 9 v66_9 := by
  have checked : v66_9 = clip (mixPlain v65_9 v65_8 (wt 65)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 8 v65_9 v65_8 h65_9 h65_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_66_9_4125174 : Good wt ⟨66,9,4125174,197260931⟩ := cell_band h66_9 (by decide +kernel)
def v67_5 := clip (mixPlain v66_5 v66_4 (wt 66)) 69846119
theorem h67_5 : CellOK wt 67 5 v67_5 := cell_cut (cell_step_plain wt 66 4 v66_5 v66_4 h66_5 h66_4) 69846119
def v67_6 := clip (mixPlain v66_6 v66_5 (wt 66)) 139055753
theorem h67_6 : CellOK wt 67 6 v67_6 := cell_cut (cell_step_plain wt 66 5 v66_6 v66_5 h66_6 h66_5) 139055753
def v67_7 := clip (mixPlain v66_7 v66_6 (wt 66)) 203753265
theorem h67_7 : CellOK wt 67 7 v67_7 := cell_cut (cell_step_plain wt 66 6 v66_7 v66_6 h66_7 h66_6) 203753265
def v67_8 := clip (mixPlain v66_8 v66_7 (wt 66)) 220000000
theorem h67_8 : CellOK wt 67 8 v67_8 := cell_cut (cell_step_plain wt 66 7 v66_8 v66_7 h66_8 h66_7) 220000000
def v67_9 := clip (mixPlain v66_9 v66_8 (wt 66)) 220000000
theorem h67_9 : CellOK wt 67 9 v67_9 := cell_cut (cell_step_plain wt 66 8 v66_9 v66_8 h66_9 h66_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_67_9_4125174 : Good wt ⟨67,9,4125174,215140409⟩ := cell_band h67_9 (by decide +kernel)
def v68_5 : ℕ := eval% (clip (mixPlain v67_5 0 (wt 67)) 58955603)
theorem h68_5 : CellOK wt 68 5 v68_5 := by
  have checked : v68_5 = clip (mixPlain v67_5 0 (wt 67)) 58955603 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 4 v67_5 0 h67_5 (cell_empty wt 67 4)) 58955603
def v68_6 : ℕ := eval% (clip (mixPlain v67_6 v67_5 (wt 67)) 134543631)
theorem h68_6 : CellOK wt 68 6 v68_6 := by
  have checked : v68_6 = clip (mixPlain v67_6 v67_5 (wt 67)) 134543631 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 5 v67_6 v67_5 h67_6 h67_5) 134543631
def v68_7 : ℕ := eval% (clip (mixPlain v67_7 v67_6 (wt 67)) 203753265)
theorem h68_7 : CellOK wt 68 7 v68_7 := by
  have checked : v68_7 = clip (mixPlain v67_7 v67_6 (wt 67)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 6 v67_7 v67_6 h67_7 h67_6) 203753265
def v68_8 : ℕ := eval% (clip (mixPlain v67_8 v67_7 (wt 67)) 220000000)
theorem h68_8 : CellOK wt 68 8 v68_8 := by
  have checked : v68_8 = clip (mixPlain v67_8 v67_7 (wt 67)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 7 v67_8 v67_7 h67_8 h67_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_68_8_15976560 : Good wt ⟨68,8,15976560,161551146⟩ := cell_band h68_8 (by decide +kernel)
def v68_9 : ℕ := eval% (clip (mixPlain v67_9 v67_8 (wt 67)) 220000000)
theorem h68_9 : CellOK wt 68 9 v68_9 := by
  have checked : v68_9 = clip (mixPlain v67_9 v67_8 (wt 67)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 8 v67_9 v67_8 h67_9 h67_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_68_9_4125174 : Good wt ⟨68,9,4125174,220000000⟩ := cell_band h68_9 (by decide +kernel)
def v69_5 := clip (mixPlain v68_5 0 (wt 68)) 47511576
theorem h69_5 : CellOK wt 69 5 v69_5 := cell_cut (cell_step_plain wt 68 4 v68_5 0 h68_5 (cell_empty wt 68 4)) 47511576
def v69_6 := clip (mixPlain v68_6 v68_5 (wt 68)) 128165237
theorem h69_6 : CellOK wt 69 6 v69_6 := cell_cut (cell_step_plain wt 68 5 v68_6 v68_5 h68_6 h68_5) 128165237
def v69_7 := clip (mixPlain v68_7 v68_6 (wt 68)) 203753265
theorem h69_7 : CellOK wt 69 7 v69_7 := cell_cut (cell_step_plain wt 68 6 v68_7 v68_6 h68_7 h68_6) 203753265
def v69_8 := clip (mixPlain v68_8 v68_7 (wt 68)) 220000000
theorem h69_8 : CellOK wt 69 8 v69_8 := cell_cut (cell_step_plain wt 68 7 v68_8 v68_7 h68_8 h68_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_69_8_15976560 : Good wt ⟨69,8,15976560,178358927⟩ := cell_band h69_8 (by decide +kernel)
def v70_6 : ℕ := eval% (clip (mixPlain v69_6 v69_5 (wt 69)) 123099604)
theorem h70_6 : CellOK wt 70 6 v70_6 := by
  have checked : v70_6 = clip (mixPlain v69_6 v69_5 (wt 69)) 123099604 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 5 v69_6 v69_5 h69_6 h69_5) 123099604
def v70_7 : ℕ := eval% (clip (mixPlain v69_7 v69_6 (wt 69)) 203753265)
theorem h70_7 : CellOK wt 70 7 v70_7 := by
  have checked : v70_7 = clip (mixPlain v69_7 v69_6 (wt 69)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 6 v69_7 v69_6 h69_7 h69_6) 203753265
def v70_8 : ℕ := eval% (clip (mixPlain v69_8 v69_7 (wt 69)) 220000000)
theorem h70_8 : CellOK wt 70 8 v70_8 := by
  have checked : v70_8 = clip (mixPlain v69_8 v69_7 (wt 69)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 7 v69_8 v69_7 h69_8 h69_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_70_8_15976560 : Good wt ⟨70,8,15976560,192015007⟩ := cell_band h70_8 (by decide +kernel)
def v71_7 := clip (mixPlain v70_7 v70_6 (wt 70)) 203753265
theorem h71_7 : CellOK wt 71 7 v71_7 := cell_cut (cell_step_plain wt 70 6 v70_7 v70_6 h70_7 h70_6) 203753265
def v71_8 := clip (mixPlain v70_8 v70_7 (wt 70)) 220000000
theorem h71_8 : CellOK wt 71 8 v71_8 := cell_cut (cell_step_plain wt 70 7 v70_8 v70_7 h70_8 h70_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_71_8_15976560 : Good wt ⟨71,8,15976560,207825684⟩ := cell_band h71_8 (by decide +kernel)
def v72_8 : ℕ := eval% (clip (mixPlain v71_8 v71_7 (wt 71)) 220000000)
theorem h72_8 : CellOK wt 72 8 v72_8 := by
  have checked : v72_8 = clip (mixPlain v71_8 v71_7 (wt 71)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 71 7 v71_8 v71_7 h71_8 h71_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_72_8_15976560 : Good wt ⟨72,8,15976560,220000000⟩ := cell_band h72_8 (by decide +kernel)
end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.PureTails
open Finset Data Broad
def starts : List Band := [⟨51,11,1796974,75850871⟩,
⟨62,11,1796974,202931593⟩,
⟨63,10,2094317,185392425⟩,
⟨63,11,1796974,220000000⟩,
⟨64,9,4125174,166658874⟩,
⟨64,10,2094317,205484133⟩,
⟨65,9,4125174,179766350⟩,
⟨66,9,4125174,197260931⟩,
⟨67,9,4125174,215140409⟩,
⟨68,8,15976560,161551146⟩,
⟨68,9,4125174,220000000⟩,
⟨69,8,15976560,178358927⟩,
⟨70,8,15976560,192015007⟩,
⟨71,8,15976560,207825684⟩,
⟨72,8,15976560,220000000⟩,
⟨51,40,80808448,154862345⟩,
⟨62,51,260055827,461190446⟩,
⟨63,53,319670158,502968266⟩,
⟨63,52,285062583,503265609⟩,
⟨64,55,388418762,550952462⟩,
⟨64,54,349593503,552983319⟩,
⟨65,56,429052610,604693786⟩,
⟨66,57,471967726,665103483⟩,
⟨67,58,515902763,726917998⟩,
⟨68,60,634189538,779764124⟩,
⟨68,59,575740684,791615510⟩,
⟨69,61,686591391,848973758⟩,
⟨70,62,748523339,924561786⟩,
⟨71,63,813366323,1005215447⟩,
⟨72,64,887161744,1091185184⟩]

theorem seeds_good : ∀ w∈starts, Good weight w := by
  intro w mem
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Data.Central.actual_51_11_1796974
  · exact Data.Central.actual_62_11_1796974
  · exact Data.Central.actual_63_10_2094317
  · exact Data.Central.actual_63_11_1796974
  · exact Data.Central.actual_64_9_4125174
  · exact Data.Central.actual_64_10_2094317
  · exact Data.Central.actual_65_9_4125174
  · exact Data.Central.actual_66_9_4125174
  · exact Data.Central.actual_67_9_4125174
  · exact Data.Central.actual_68_8_15976560
  · exact Data.Central.actual_68_9_4125174
  · exact Data.Central.actual_69_8_15976560
  · exact Data.Central.actual_70_8_15976560
  · exact Data.Central.actual_71_8_15976560
  · exact Data.Central.actual_72_8_15976560
  · have h : ⟨51,40,80808448,154862345⟩ = flip weight ⟨51,11,1796974,75850871⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_51_11_1796974
  · have h : ⟨62,51,260055827,461190446⟩ = flip weight ⟨62,11,1796974,202931593⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_62_11_1796974
  · have h : ⟨63,53,319670158,502968266⟩ = flip weight ⟨63,10,2094317,185392425⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_63_10_2094317
  · have h : ⟨63,52,285062583,503265609⟩ = flip weight ⟨63,11,1796974,220000000⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_63_11_1796974
  · have h : ⟨64,55,388418762,550952462⟩ = flip weight ⟨64,9,4125174,166658874⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_64_9_4125174
  · have h : ⟨64,54,349593503,552983319⟩ = flip weight ⟨64,10,2094317,205484133⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_64_10_2094317
  · have h : ⟨65,56,429052610,604693786⟩ = flip weight ⟨65,9,4125174,179766350⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_65_9_4125174
  · have h : ⟨66,57,471967726,665103483⟩ = flip weight ⟨66,9,4125174,197260931⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_66_9_4125174
  · have h : ⟨67,58,515902763,726917998⟩ = flip weight ⟨67,9,4125174,215140409⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_67_9_4125174
  · have h : ⟨68,60,634189538,779764124⟩ = flip weight ⟨68,8,15976560,161551146⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_68_8_15976560
  · have h : ⟨68,59,575740684,791615510⟩ = flip weight ⟨68,9,4125174,220000000⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_68_9_4125174
  · have h : ⟨69,61,686591391,848973758⟩ = flip weight ⟨69,8,15976560,178358927⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_69_8_15976560
  · have h : ⟨70,62,748523339,924561786⟩ = flip weight ⟨70,8,15976560,192015007⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_70_8_15976560
  · have h : ⟨71,63,813366323,1005215447⟩ = flip weight ⟨71,8,15976560,207825684⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_71_8_15976560
  · have h : ⟨72,64,887161744,1091185184⟩ = flip weight ⟨72,8,15976560,220000000⟩ := by decide +kernel
    rw [h]
    exact flip_good Data.Central.actual_72_8_15976560

def rows50 : Row := []
theorem checks50 : RowGood weight 50 rows50 := by
  intro k I h
  simp [rows50] at h
end FourthQuotientCount.DAG.Audit.PureTails

namespace FourthQuotientCount.DAG.Audit.PureTails
open Finset Data Broad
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
end FourthQuotientCount.DAG.Audit.PureTails

namespace FourthQuotientCount.DAG.Audit.PureTails
open Finset Data Broad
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
end FourthQuotientCount.DAG.Audit.PureTails

namespace FourthQuotientCount.DAG.Audit.PureTails
open Finset Data Broad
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
def rows80 : Row := eval% (advanceRow weight starts 79 rows79)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks80 : RowGood weight 80 rows80 :=
  (show rows80 = advanceRow weight starts 79 rows79 by decide +kernel).symm ▸ advanceRow_good seeds_good checks79
end FourthQuotientCount.DAG.Audit.PureTails

namespace FourthQuotientCount.DAG.Audit.PureTails
open Finset Data Broad
def rows81 : Row := eval% (advanceRow weight starts 80 rows80)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checks81 : RowGood weight 81 rows81 :=
  (show rows81=advanceRow weight starts 80 rows80 by decide +kernel).symm ▸ advanceRow_good seeds_good checks80
def width (i : ℕ) := ([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[i]?.getD 0
private def covered (i : ℕ) := (rows81[52+i]?.getD []).any (fun ab => decide (ab.1≤width i ∧ 1417710523≤ab.2))
set_option maxRecDepth 8000 in
private theorem table : ∀ i∈range 13, covered i=true := by decide +kernel

theorem reach {i q : ℕ} (hi : i<13) (lo : width i≤q) (upper : q≤1417710523) :
    Reach weight (range 81) (52+i) q := by
  obtain ⟨ab,hmem,h⟩ := List.any_eq_true.mp (table i (mem_range.mpr hi))
  have ok : ab.1≤width i ∧ 1417710523≤ab.2 := of_decide_eq_true h
  exact checks81 _ ab hmem q (by change ab.1≤q; omega) (by change q≤ab.2; omega)
end FourthQuotientCount.DAG.Audit.PureTails

namespace FourthQuotientCount.DAG.Audit.PureTails
open Finset Data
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
  decide (p<441 ∧ p≤433 ∧ p^4=240*weight i+1) && smallPrimeFlag p
set_option maxRecDepth 4000 in
private theorem primeTable : ∀ i∈range 81, primeCheck i=true := by decide +kernel
private theorem primeOK (i : ℕ) (hi : i<81) : (atPrime i).Prime ∧ 7≤atPrime i ∧ atPrime i≤433 ∧ (atPrime i)^4=240*weight i+1 := by
  have good := primeTable i (mem_range.mpr hi)
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq] at good
  have f := (flag_ok good.1.1).mp good.2
  exact ⟨f.2,f.1,good.1.2⟩
set_option maxRecDepth 4000 in
private theorem sortedTable : ∀ i∈range 80, atPrime i<atPrime (i+1) := by decide +kernel
private theorem injective {i j : ℕ} (hi : i<81) (hj : j<81) (same : atPrime i=atPrime j) : i=j := by
  have mono : StrictMono (fun t : Fin 81 => atPrime t.val) := Fin.strictMono_iff_lt_succ.mpr
    (fun t => sortedTable t.val (mem_range.mpr t.isLt))
  have eq : (⟨i,hi⟩ : Fin 81) = ⟨j,hj⟩ := mono.injective same
  exact congrArg Fin.val eq
private theorem trueRep {k q e : ℕ} (res : Reach weight (range 81) k q) (small : allowed e) :
    OMA.S_oeis_a121571.Rep (240*q+k+e) := by
  obtain ⟨s,sub,total⟩ := indexed_sum (N:=81) (C:=433) (by decide) primeOK
    (fun _ hi _ hj same => injective hi hj same) res small (by decide)
  exact ⟨s,fun p hp=>Nat.prime_of_mem_primesLE (sub hp),total⟩

theorem complete : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H1
  intro w i hi q
  constructor
  · intro lo up
    have lower : width i ≤ q := lo
    have found := trueRep (reach hi lower (by omega)) (e:=16) (by decide)
    rw [show 240*q+(68+i)=240*q+(52+i)+16 by omega]
    exact found
  · intro lo up
    have lower : width i+2 ≤ q := lo
    have found := trueRep (reach (i:=i) (q:=q-2) hi (by omega) (by omega)) (e:=641) (by decide)
    rw [show 240*q+(213+i)=240*(q-2)+(52+i)+641 by omega]
    exact found
end FourthQuotientCount.DAG.Audit.PureTails

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H1 := FourthQuotientCount.DAG.Audit.PureTails.complete
