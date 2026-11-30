import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Tactic.NormNum

namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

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

end FourthQuotientCount
namespace FourthQuotientCount
open Finset

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

def trim (v cap : ℕ) : ℕ := if v.log2 ≤ cap then v else v % (1 <<< (cap+1))

theorem trim_bit (v cap q : ℕ) (le : q ≤ cap) : (trim v cap).testBit q = v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, show q < cap+1 by omega]

def newCell (cap d : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => lookup old 0
  | k+1 => if d ≤ cap then lookup old (k+1) ||| ((trim (lookup old k) (cap-d)) <<< d)
            else lookup old (k+1)

def advance (C H d : ℕ) (old : List ℕ) : List ℕ :=
  (List.range (C+1)).map (newCell H d old)

def ExactRows (w : ℕ → ℕ) (P : Finset ℕ) (C H : ℕ) (old : List ℕ) : Prop :=
  ∀ k q, k ≤ C → q ≤ H → ((lookup old k).testBit q = true ↔ Reach w P k q)

theorem start_exact (w : ℕ → ℕ) (C H : ℕ) : ExactRows w ∅ C H [1] := by
  intro k q _ _
  cases k with
  | zero => simp [lookup,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k =>
    simp only [lookup, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨s,sub,sz,_⟩
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz

theorem advance_exact {w : ℕ → ℕ} {P : Finset ℕ} {C H p : ℕ} {old : List ℕ}
    (prev : ExactRows w P C H old) (fresh : p ∉ P) :
    ExactRows w (insert p P) C H (advance C H (w p) old) := by
  intro k q cardBound qBound
  have idx : k < C+1 := by omega
  have get : lookup (advance C H (w p) old) k = newCell H (w p) old k := by
    simp [advance, lookup, List.getElem?_range idx]
  rw [get]
  cases k with
  | zero =>
    change ((lookup old 0).testBit q = true ↔ _)
    rw [prev 0 q (Nat.zero_le _) qBound,empty_card,empty_card]
  | succ k =>
    rw [reach_step fresh]
    by_cases fits : w p ≤ H
    · simp only [newCell, if_pos fits, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      rw [prev (k+1) q cardBound qBound]
      by_cases reached : w p ≤ q
      · have smaller : q-w p ≤ H-w p := by omega
        rw [trim_bit _ _ _ smaller,prev k (q-w p) (by omega) (by omega)]
      · simp [reached]
    · have under : ¬ w p ≤ q := by omega
      simp [newCell, fits, under, prev (k+1) q cardBound qBound]

/-- Force each quotient bitmap to a numeral before reusing it in several rows. -/
def strictRows {α : Type} : List ℕ → (List ℕ → α) → α
  | [], done => done []
  | v::tail, done => match v with
    | 0 => strictRows tail (fun rest => done (0::rest))
    | pred+1 => strictRows tail (fun rest => done ((pred+1)::rest))

theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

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

def move (w : ℕ → ℕ) (b : Band) (n : ℕ) : Band :=
  if b.n < n then ⟨n,b.k+1,b.lo+w (n-1),b.hi+w (n-1)⟩ else empty

theorem move_good {w : ℕ → ℕ} {b : Band} (h : Good w b) (n : ℕ) : Good w (move w b n) := by
  unfold move
  split
  · rename_i ht
    intro q hq htop
    change b.lo+w (n-1) ≤ q at hq
    change q ≤ b.hi+w (n-1) at htop
    change Reach w (range n) (b.k+1) q
    obtain ⟨s,sub,card,sum⟩ := h (q-w (n-1)) (by omega) (by omega)
    have no : n-1 ∉ s := fun hp => by have := Finset.mem_range.mp (sub hp); omega
    refine ⟨insert (n-1) s, ?_, by rw [Finset.card_insert_of_notMem no,card], ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with eq | old
      · exact Finset.mem_range.mpr (by omega)
      · apply Finset.mem_range.mpr
        have := Finset.mem_range.mp (sub old)
        omega
    · rw [Finset.sum_insert no,sum]; omega
  · exact empty_good w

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

def join (a b : Band) : Band :=
  if a.k=b.k ∧ a.lo≤a.hi ∧ b.lo≤b.hi ∧ a.lo≤b.hi+1 ∧ b.lo≤a.hi+1 then
    ⟨max a.n b.n,a.k,min a.lo b.lo,max a.hi b.hi⟩ else empty

theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

theorem join_good {w : ℕ → ℕ} {a b : Band} (ha : Good w a) (hb : Good w b) : Good w (join a b) := by
  unfold join
  split
  · rename_i ok
    intro q hq ht
    change min a.lo b.lo ≤ q at hq
    change q ≤ max a.hi b.hi at ht
    change Reach w (range (max a.n b.n)) a.k q
    by_cases left : a.lo ≤ q ∧ q ≤ a.hi
    · exact on_larger_prefix (le_max_left _ _) (ha q left.1 left.2)
    · rw [ok.1]
      exact on_larger_prefix (le_max_right _ _) (hb q (by omega) (by omega))
  · exact empty_good w

inductive Op where
  | e (i : ℕ)
  | t (i n : ℕ)
  | f (i : ℕ)
  | u (i j : ℕ)

def findBand (a : Array Band) (i : ℕ) : Band := a[i]?.getD empty

def ArrayGood (w : ℕ → ℕ) (a : Array Band) := ∀ b ∈ a, Good w b

theorem find_good {w : ℕ → ℕ} {a : Array Band} (valid : ArrayGood w a) (i : ℕ) :
    Good w (findBand a i) := by
  cases eq : a[i]? with
  | none => simpa [findBand,eq] using empty_good w
  | some b => simpa [findBand,eq] using valid b (Array.mem_of_getElem? eq)

def perform (w : ℕ → ℕ) (seeds memo : Array Band) : Op → Band
  | .e i => findBand seeds i
  | .t i n => move w (findBand memo i) n
  | .f i => flip w (findBand memo i)
  | .u i j => join (findBand memo i) (findBand memo j)

theorem perform_good {w : ℕ → ℕ} {seeds memo : Array Band}
    (hs : ArrayGood w seeds) (hm : ArrayGood w memo) (op : Op) : Good w (perform w seeds memo op) := by
  cases op with
  | e i => exact find_good hs i
  | t i n => exact move_good (find_good hm i) n
  | f i => exact flip_good (find_good hm i)
  | u i j => exact join_good (find_good hm i) (find_good hm j)

def replay (w : ℕ → ℕ) (seeds : Array Band) (ops : List Op) (memo : Array Band) :=
  ops.foldl (fun m op => m.push (perform w seeds m op)) memo

theorem replay_good {w : ℕ → ℕ} {seeds : Array Band} (hs : ArrayGood w seeds) (ops : List Op)
    {memo : Array Band} (hm : ArrayGood w memo) : ArrayGood w (replay w seeds ops memo) := by
  induction ops generalizing memo with
  | nil => exact hm
  | cons op rest ih =>
    apply ih
    intro b hb
    rcases Array.mem_push.mp hb with old | rfl
    · exact hm b old
    · exact perform_good hs hm op

end FourthQuotientCount.DAG
namespace FourthQuotientCount.DAG
open Finset

structure Window where
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def testWindow (C H : ℕ) (table : List ℕ) (win : Window) :=
  decide (win.k ≤ C ∧ win.hi ≤ H) && fullMask (lookup table win.k) win.lo win.hi

def checkLeaves (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ → List (List Window) → Bool
  | _, _, [] => true
  | n, table, group :: tail => strictRows table fun table => group.all (testWindow C H table) &&
      checkLeaves w C H (n+1) (advance C H (w n) table) tail

def leafBands : ℕ → List (List Window) → List Band
  | _, [] => []
  | n, group::tail => group.map (fun v => ⟨n,v.k,v.lo,v.hi⟩) ++ leafBands (n+1) tail

theorem locally_checked {w : ℕ → ℕ} {C H n : ℕ} {table : List ℕ}
    (sound : ExactRows w (range n) C H table) (win : Window) (ok : testWindow C H table win = true) :
    Good w ⟨n,win.k,win.lo,win.hi⟩ := by
  simp only [testWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro q left right
  exact (sound win.k q ok.1.1 (right.trans ok.1.2)).mp (fullMask_sound ok.2 q left right)

theorem checked_leaves {w : ℕ → ℕ} {C H : ℕ} (groups : List (List Window))
    {n : ℕ} {table : List ℕ} (sound : ExactRows w (range n) C H table)
    (check : checkLeaves w C H n table groups = true) : ∀ b ∈ leafBands n groups, Good w b := by
  induction groups generalizing n table with
  | nil => simp [leafBands]
  | cons group rest ih =>
    simp only [checkLeaves,strictRows_eq,Bool.and_eq_true] at check
    intro b hb
    rw [leafBands,List.mem_append] at hb
    rcases hb with member | member
    · obtain ⟨win, hwin, rfl⟩ := List.mem_map.mp member
      exact locally_checked sound win (List.all_eq_true.mp check.1 win hwin)
    · have hnew : ExactRows w (range (n+1)) C H (advance C H (w n) table) := by
        rw [Finset.range_add_one]
        exact advance_exact sound (by simp)
      exact ih hnew check.2 b member

theorem from_start {w : ℕ → ℕ} {C H : ℕ} {groups : List (List Window)}
    (ok : checkLeaves w C H 0 [1] groups = true) : ∀ b ∈ leafBands 0 groups, Good w b :=
  checked_leaves groups (by simpa using start_exact w C H) ok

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

def translated (memo : Array Band) (pair : ℕ × ℕ) : Segment :=
  let b := findBand memo pair.1
  let z := (b.k+pair.2)/240
  (b.lo+z,b.hi+z)

def pairOK (memo : Array Band) (N r : ℕ) (pair : ℕ × ℕ) : Bool :=
  let b := findBand memo pair.1
  decide (b.n ≤ N ∧ allowed pair.2 ∧ (b.k+pair.2)%240 = r)

def checkResidue (memo : Array Band) (N U r start : ℕ) (pairs : List (ℕ × ℕ)) :=
  pairs.all (pairOK memo N r) &&
    intervalCheck (pairs.map (translated memo)) ((start+239-r)/240) ((U-r)/240)

theorem from_residue {w primes : ℕ → ℕ} {memo : Array Band} {N C r start U : ℕ}
    (sound : ArrayGood w memo) (smallEnough : 5 ≤ C)
    (pr : ∀ i < N, (primes i).Prime ∧ 7 ≤ primes i ∧ primes i ≤ C ∧ (primes i)^4 = 240*w i+1)
    (inj : ∀ i < N, ∀ j < N, primes i = primes j → i = j)
    (pairs : List (ℕ × ℕ)) (check : checkResidue memo N U r start pairs = true)
    (m : ℕ) (residue : m%240=r) (lo : start ≤ m) (hi : m ≤ U) : Supported C m := by
  simp only [checkResidue,Bool.and_eq_true] at check
  have all : ∀ I ∈ pairs.map (translated memo), ∀ x, I.1 ≤ x → x ≤ I.2 → Supported C (240*x+r) := by
    intro I hI x hx ht
    obtain ⟨⟨j,e⟩,member,rfl⟩ := List.mem_map.mp hI
    let b := findBand memo j
    have valid := List.all_eq_true.mp check.1 (j,e) member
    change decide (b.n ≤ N ∧ allowed e ∧ (b.k+e)%240=r) = true at valid
    obtain ⟨hn,he,modulus⟩ := of_decide_eq_true valid
    let z := (b.k+e)/240
    change b.lo+z ≤ x at hx
    change x ≤ b.hi+z at ht
    have rep := (find_good sound j) (x-z) (by change b.lo ≤ x-z; omega) (by change x-z ≤ b.hi; omega)
    have result := indexed_sum hn pr inj rep he smallEnough
    have eq : 240*x+r = 240*(x-z)+b.k+e := by dsimp [z] at *; omega
    rw [eq]
    exact result
  have covered := intervalCheck_sound all check.2 (m/240) (by omega) (by omega)
  have eq : 240*(m/240)+r=m := by omega
  rwa [eq] at covered

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG.Audit

open Finset

structure Entry where
  band : Band
  op : Op

/-- The prefix totals have their own small certificate. -/
def flipAt (total : ℕ → ℕ) (b : Band) : Band :=
  let s := total b.n
  if b.lo ≤ b.hi ∧ b.hi ≤ s then ⟨b.n,b.n-b.k,s-b.hi,s-b.lo⟩ else empty

def localCheck (w total : ℕ → ℕ) (seed : ℕ → Band) (row : ℕ → Entry) (cap i : ℕ) : Bool :=
  let b := (row i).band
  match (row i).op with
  | .e a => decide (b=seed a)
  | .t a n => decide (a < i ∧ b=move w (row a).band n)
  | .f a => decide (a < i ∧ (row a).band.n ≤ cap ∧ b=flipAt total (row a).band)
  | .u a c => decide (a < i ∧ c < i ∧ b=join (row a).band (row c).band)

theorem row_sound {w total : ℕ → ℕ} {seed : ℕ → Band} {row : ℕ → Entry} {cap size : ℕ}
    (base : ∀ a, Good w (seed a)) (sums : ∀ n ≤ cap,total n=∑ j ∈ range n,w j)
    (ok : ∀ i < size, localCheck w total seed row cap i=true) : ∀ i < size, Good w (row i).band := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have ck := ok i hi
    cases tag : (row i).op with
    | e a =>
      simp only [localCheck,tag,decide_eq_true_eq] at ck
      rw [ck]
      exact base a
    | t a n =>
      simp only [localCheck,tag,decide_eq_true_eq] at ck
      rw [ck.2]
      exact move_good (ih a ck.1 (ck.1.trans hi)) n
    | f a =>
      simp only [localCheck,tag,decide_eq_true_eq] at ck
      rw [ck.2.2]
      have same : flipAt total (row a).band = flip w (row a).band := by
        simp only [flipAt,flip,sums _ ck.2.1]
      rw [same]
      exact flip_good (ih a ck.1 (ck.1.trans hi))
    | u a c =>
      simp only [localCheck,tag,decide_eq_true_eq] at ck
      rw [ck.2.2]
      exact join_good (ih a ck.1 (ck.1.trans hi)) (ih c ck.2.1 (ck.2.1.trans hi))

def decode (z : ℕ) : Entry :=
  let n := z &&& 255
  let k := (z >>> 8) &&& 127
  let lo := (z >>> 15) &&& 8589934591
  let hi := (z >>> 48) &&& 68719476735
  let code := (z >>> 84) &&& 3
  let a := (z >>> 86) &&& 16383
  let c := (z >>> 100) &&& 16383
  let op := match code with | 0 => Op.e a | 1 => Op.t a c | 2 => Op.f a | _ => Op.u a c
  ⟨⟨n,k,lo,hi⟩,op⟩

def pageCheck (size : ℕ) (check : ℕ → Bool) (page : ℕ) : Bool :=
  (List.range 64).all fun offset =>
    let i := 64*page+offset
    if i < size then check i else true

theorem checked_pages {size : ℕ} {check : ℕ → Bool}
    (good : ∀ page < (size+63)/64, pageCheck size check page=true) : ∀ i < size, check i=true := by
  intro i hi
  have p := List.all_eq_true.mp (good (i/64) (by omega))
      (i%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 64*(i/64)+i%64=i := by omega
  simpa only [eq,if_pos hi] using p
end FourthQuotientCount.DAG.Audit

namespace FourthQuotientCount.DAG.Audit.Data
open Finset

def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
private def totals : Array ℕ := #[0,10,71,190,538,1081,2247,5194,9042,16851,28625,42870,63202,96079,146568,204259,288222,394104,512430,674722,872465,1133891,1502763,1936348,2405310,2951475,3539634,4218998,5302934,6530017,7997831,9553252,11606937,13773127,16304682,19245981,22486799,26219070,30496677,34968690,40513954,46295154,52570731,59105061,67363892,77667948,88731439,100190016,112470414,126065450,140121294,156659319,174836279,194771073,216588216,239061468,263592049,289570547,316296580,347005125,384017100,422996066,462987420,505062583,555077636,608818960,669228657,731043172,795740684,864950318,940538346,1021192007,1107161744,1196818672,1292227193,1395729680,1503467020,1620062574,1748486177,1879379394,2023159182,2169626370,2324382136,2484855761,2654201441,2835942711,3024130942,3215606226,3413784609,3633131161,3867502555,4109669424,4368008999,4634732141,4914411160,5221412062,5533154203,5890079902,6263105009,6664165184,7082787463,7519542401,7962470458,8424310954,8919010103,9434247683,9970656673,10514265683,11079910123,11668253212,12272103690,12883821823,13544372581,14247802565,14960052880,15690192442,16447795089,17233628368,18029044869,18883814365,19759087166,20665803779,21615754218,22621899813,23674767262,24788303410,25952232176,27155063299,28397763910,29667589320,30992994020,32361265505,33758686891,35215802859,36703473300,38301881459,39983091766,41767864180,43570351321,45463398278,47374959004]
def total (i : ℕ) := totals[i]?.getD 0
def seedArray : Array Band := #[⟨30,9,2724137,2724994⟩,
  ⟨30,10,1525846,1530917⟩,
  ⟨30,10,1691430,1704142⟩,
  ⟨30,10,1880990,1894420⟩,
  ⟨30,10,1894422,1912503⟩,
  ⟨30,10,1927091,1947385⟩,
  ⟨30,10,1967521,2020662⟩,
  ⟨30,10,2020664,2052045⟩,
  ⟨30,10,2052047,2084574⟩,
  ⟨30,10,2094317,2138576⟩,
  ⟨30,10,2138578,2164980⟩,
  ⟨30,10,2164982,2176702⟩,
  ⟨30,10,2176704,2219371⟩,
  ⟨30,10,2219373,2248735⟩,
  ⟨30,10,2269216,2333252⟩,
  ⟨30,10,2349110,2371237⟩,
  ⟨30,10,2371239,2402304⟩,
  ⟨30,10,2402306,2442279⟩,
  ⟨30,10,2442281,2481776⟩,
  ⟨30,10,2485116,2635030⟩,
  ⟨30,10,2635032,2664954⟩,
  ⟨30,10,2666064,2682845⟩,
  ⟨30,10,2682847,2701421⟩,
  ⟨30,10,2701423,2720703⟩,
  ⟨30,10,2720705,2728434⟩,
  ⟨30,10,2728436,2763808⟩,
  ⟨30,10,2763810,2771596⟩,
  ⟨30,10,2771598,2784725⟩,
  ⟨30,10,2795515,2875611⟩,
  ⟨30,10,2877237,2913659⟩,
  ⟨30,10,2913661,2933773⟩,
  ⟨30,10,2936697,2941869⟩,
  ⟨30,10,2965726,2998640⟩,
  ⟨30,10,2998642,3018126⟩,
  ⟨30,10,3018128,3030294⟩,
  ⟨30,10,3030296,3053669⟩,
  ⟨30,10,3053996,3078142⟩,
  ⟨30,10,3078144,3103268⟩,
  ⟨30,10,3103270,3121442⟩,
  ⟨30,10,3121444,3144396⟩,
  ⟨30,10,3219903,3227443⟩,
  ⟨30,10,3262696,3270942⟩,
  ⟨30,10,3278856,3291491⟩,
  ⟨30,10,3369916,3380558⟩,
  ⟨30,10,3548241,3552114⟩,
  ⟨30,11,1796974,3854249⟩,
  ⟨30,11,3854251,4126480⟩,
  ⟨30,11,4188519,4194488⟩,
  ⟨30,11,4215495,4225723⟩,
  ⟨30,11,4235849,4239410⟩,
  ⟨30,11,4250943,4266855⟩,
  ⟨30,11,4270146,4277463⟩,
  ⟨30,11,4278479,4285016⟩,
  ⟨30,11,4318923,4321069⟩,
  ⟨30,11,4321071,4328219⟩,
  ⟨30,11,4431561,4433538⟩,
  ⟨30,11,4467095,4470107⟩,
  ⟨30,11,4487494,4489731⟩,
  ⟨30,11,4489733,4492842⟩,
  ⟨30,12,1664574,4648883⟩,
  ⟨30,13,1625470,5189445⟩,
  ⟨30,14,1737921,5739714⟩,
  ⟨30,15,2020438,5977393⟩,
  ⟨43,11,1796974,30358099⟩,
  ⟨44,11,1796974,34583004⟩,
  ⟨45,11,1796974,39810330⟩,
  ⟨46,11,1796974,44440981⟩,
  ⟨47,11,1796974,50498699⟩,
  ⟨48,11,1796974,56131326⟩,
  ⟨49,11,1796974,61674023⟩,
  ⟨50,11,1796974,68253019⟩,
  ⟨51,11,1796974,75850871⟩,
  ⟨52,11,1796974,82183027⟩,
  ⟨53,11,1796974,93053469⟩,
  ⟨54,11,1796974,101673064⟩,
  ⟨55,11,1796974,111416070⟩,
  ⟨56,11,1796974,120291651⟩,
  ⟨57,11,1796974,132000894⟩,
  ⟨58,11,1796974,142523112⟩,
  ⟨59,11,1796974,153957533⟩,
  ⟨60,11,1796974,171888318⟩,
  ⟨61,11,1796974,186235927⟩,
  ⟨62,11,1796974,202931593⟩,
  ⟨63,10,2094317,185392425⟩,
  ⟨63,11,1796974,220000000⟩,
  ⟨64,9,4125174,166658874⟩,
  ⟨64,10,2094317,205484133⟩,
  ⟨65,9,4125174,179766350⟩,
  ⟨65,10,2094317,220000000⟩,
  ⟨66,9,4125174,197260931⟩,
  ⟨67,9,4125174,215140409⟩,
  ⟨68,8,15976560,161551146⟩,
  ⟨68,9,4125174,220000000⟩,
  ⟨69,8,15976560,178358927⟩,
  ⟨70,8,15976560,192015007⟩,
  ⟨71,8,15976560,207825684⟩,
  ⟨72,8,15976560,220000000⟩,
  ⟨77,7,124036681,124095598⟩,
  ⟨77,7,125453590,125523567⟩,
  ⟨78,7,133232712,133298035⟩,
  ⟨79,7,140188194,140271625⟩,
  ⟨79,7,153765302,153840559⟩,
  ⟨80,7,148386903,148498506⟩,
  ⟨80,7,159401163,159545031⟩,
  ⟨80,7,170722880,170816480⟩,
  ⟨81,7,152945821,153061129⟩,
  ⟨81,7,159398177,159564836⟩,
  ⟨81,7,170938304,171050009⟩,
  ⟨81,7,174655977,174767763⟩,
  ⟨82,7,161272451,161422716⟩,
  ⟨82,7,185863420,186020532⟩,
  ⟨83,7,166580643,166775013⟩,
  ⟨83,7,171692356,171879942⟩,
  ⟨83,7,172453014,172637153⟩,
  ⟨83,7,172692925,172956927⟩,
  ⟨83,7,192108880,192321480⟩,
  ⟨83,7,200160873,200357040⟩,
  ⟨83,7,203565429,203753265⟩]
def seed (i : ℕ) := findBand seedArray i
private def instructionPages : Array ℕ := #[0xb003ec02a00f700a403cc02700ef009803ac02400e7008c038c02100df0080036c01e00d70074034c01b00cf0068032c01800c7005c030c01500bf005002ec01200b70044009c01f00ad000001b000000d8007c028400000680000035001f00950000019000000d0007c022400000600000033001f007d0000017000000c8007c01c400000580000031001f00650000015000000c0007c01640000050000002f001f004d0000013000000b8007c010400000380038008c02100350030006c020002d0028004c01f0025000002d0007000f008000640050007007c004400000ec0008000c01f0005000003c000000f4,
0x7c07e400000a8008002b401f01ed00000290021005901e0077c0200095007c076400000a0008401340730117008c0724071010f0088070406f0107008406e406301b7018806cc06001af017c06ac05d01a7016c068c057019f0154066c04a01970120064c04600ff0080016401f018500000270020004d007c05e40000080008005c400000480168058c01f0165000001f000000e80080056400000440144054c050014f0138052c04d012f0000039001f013d000001e000000e0007c04c400000740000037002001250000010001f011d000001c00200041011000fc022010d010800dc0210105010000bc02000fd,
0x2cc0bec0a502f702900bcc08e021f008802b40210185008802540210299008801f402102d500000240022007102b80b2c0ad02c702b00b0c0aa02bf02a00a7c02102710080061402102ad0000021002002a500000260021017900800a6400000940088013409d028f026c0a2c09a028702600a0c097027f025809ec095023f008009c4000008c008404f40200265000002200210131008005e4021011d024c094c0920243008004c401f0245000002b0020011d008401c402200410230074c024022d0228072c02302250220070c022021d0208086c081021701e8084c079020f01d406ec021006501fc080c07d01f3,
0x9c0fe40fd03cb00980fc40fb03c300940fa40f703e703d80f8c0f503bb0090013402300ad009005c40f3033300980f240f1032b00940f040ef032300900ee40df03b703780ecc0dd03af03700eac0db03a703680e8c0d9039f03600e6c0d7039703580e4c0d5038f03500e2c0cf038703380e0c0cd031b008c02540220185008c01f402202a5008c01c40220299008c019402202d5008c01640220271008c01340d2034f03440d0c022013d008407e40220131008c05c4022011d008c04940cb023700940ca40c9022f00900c840c70227008c0c640bb031702e80c4c0b9030f02e00c2c0b7030702d80c0c0b402ff,
0x4e813ec13904f704e0130c0260411009401f40260405009401c402604dd00000090135040300a0134413303fb009c132413103f30098130412304bf048812ec12104b7048012cc11f04af047812ac11d04a70470128c11b049f0468126c1050497040c124c10203eb009401640240185009401340240179009405c4024013d009405640240131009404941100467043c118c10e045f0434116c10c0457042c114c10a044f0424112c1080447041c106c024011d008c0a6402400ad008c0b540240095008c0994024007d008c0ab40240071008c05e4024006500941044000002c009001640250405000000a00ff03d3,
0x5a817ec16305f7058817cc15205ef051817ac1500507009c0254026013d009c01f40260131009c0194026011d009c01340260065009c05c40260059009c056416d05b3009801340250271009c010416705a70598168c1650593009409940260171009405e40260159009c145415c0587050c160c15b057f056415ec1580577055c154c0260125009815a4000003c009404c402600410558155c025011d009007e4026054d000000d0027054500000070027053d0000006014d04db00a414c414b04d300a014a414705270510148c14204cb009c14640260515000000c0026050d009404f4027050504f0140c13b04ff,
0xa01be4000000c00a41bc4028012500a81ba402906e500a0013402b06dd06cc1b6c1b106d706c01b4c1ae06a700a41b24028056900a81a5402906bd00a0145402a063106b0192c02b06ad06a8190c02a06a506981a8c195069f064c18ec02906950690197c19e068f06741a2c19c0687066c1a0c19a067f0664198c0260185009c04f402602a5009c04c402602d5009c0474026017900a01964000000800a0194402702ad00a418c4191053b00a8190418f053300a418e418d052b00a018c4179062f05e018ac177062705d8188c175061f05d0186c173061705c8184c171060f05c0182c16f060705b8180c16b05ff,
0x7e41b9c028007d00a405c4028006500a40564028005900a4049402907dd00a005e402a07d507b41f4c1cb07cf07b01f2c1c307c707ac1f0c1bc07bf07a81eec1e907a300a41534029051500a4104402904dd00a00104029054500a41e64028009500a81e441df078f06bc1e2c1de078707741e0c1dc076b00a414f4029071500a01014029076d0000004002804dd00a81d841d3075f07441d6c1d00757073c1d4c1ce073700a01d240000020009c06140280545009c0a64028053d009c09c4029072d00a005c402a0725071c1c8c1c60653009c0994028071500000050029070d00a0056402a070507001bfc0270179,
0x8b023ec22908f708ac204c02a015908e023ac23708e708d8235c029013100a00a94029011d00a009c402a004108c4232c23008bf00a402b402802ad00a4025402a054d00a401f402a051500a814f402a08a5088c228c222089f0884226c2200897087c224c21e087700a401c4028013d00a40194028013100a40164028011d00a4013402b086d07d421ac219079300a82184000000400ac18c421506b700b02144211084f06ec212c1b806af00ac2104205083f07e020ec1f60837079c20cc1e5082f06e820ac1d908270730208c1ca081f0710206c1c206f700a820441fe080f07f4202c1fc080707ec200c1fa07ff,
0xd027e427d09df00cc27c427b09d700c827a4000011409e0272c03309dd09d8270c03209d509d026ec03109cd0000044027109af00c8270426f09a700c426e426d099f00c026c4000010c09a8264c03109a509a0262c030099d0998260c02f099500000420263097700c02624261096f00bc260425f096700b825e400001040970256c02f096d0968254c02e09650960252c02d095d00000400255093f00b82544253093700b42524251092f00b0250400000fc0938216c02d09350930214c02c092d091824ac22a09270870248c210091f085c1b7c02b091508f0244c23b090f08d0242c233090708b8240c22d08ff,
0xaf82b8c03d0af50af02b6c03c0aed0ae82b4c03b0ae5000004e02b70ac700f02b642b50abf00ec2b442b30ab700e82b2400001340ac02aac03b0abd0ab82a8c03a0ab50ab02a6c0390aad000004c02a90a8f00e82a842a70a8700e42a642a50a7f00e02a44000012c0a8829cc0390a850a8029ac0380a7d0a78298c0370a75000004a029b0a5700e029a42990a4f00dc29842970a4700d8296400001240a5028ec0370a4d0a4828cc0360a450a4028ac0350a3d0000048028d0a1f00d828c428b0a1700d428a42890a0f00d02884000011c0a18280c0350a150a1027ec0340a0d0a0827cc0330a050000046027f09e7,
0x1142fe42fd0bcb01102fc42fb0bc3010c2fa42f90bbb01082f842f70bd701042f640000154000005802f30baf01102f242f10ba7010c2f042ef0b9f01082ee42ed0b9701042ec400001580ba82e2c0430ba50ba02e0c0420b9d0b982dec0410b950b902dcc0400b8d000005302e10b6f01082e042df0b6701042de42dd0b5f01002dc400001500b682d4c0410b650b602d2c0400b5d0b582d0c03f0b55000005202d30b3701002d242d10b2f00fc2d042cf0b2700f82ce400001440b302c6c03f0b2d0b282c4c03e0b250b202c2c03d0b1d000005002c50aff00f82c442c30af700f42c242c10aef00f02c04000013c,
0x12033e433d0cc7011c33c433b0cbf011833a400001740ce032cc04a0cdd0cd832ac0490cd50cd0328c0480ccd0cc8326c0470cc50cc0324c0460cbd0cb8322c0450cb5000005b032b0c87012432a43290c7f012032843270c77011c32643250c6f011832443230c670114322400001700c80316c0480c7d0c78314c0470c750c70312c0460c6d0c68310c0450c650c6030ec0440c5d000005a03150c2f011c31443130c27011831243110c1f0114310430f0c17011030e430d0c0f010c30c400001640c28300c0460c250c202fec0450c1d0c182fcc0440c150c102fac0430c0d0c082f8c0420c05000005702ff0bd3,
0xdf8373c04d0df50df0371c04c0ded0de836fc04b0d850de036dc04f0ddd0dd836bc04e0dd50dd0369c04d0dcd0dc8367c04c0dc50dc0365c04b0dbd0db8363c04a0d850db0360c04e0dad0da835ec04d0da50da035cc04c0d9d0d9835ac04b0d950d90358c04a0d8d0d88356c0490d850000060035f0d4f013435e435d0d47013035c435b0d3f012c35a43590d37012835843570d2f012435643550d2701203544000017c0d48346c04c0d450d40344c04b0d3d0d38342c04a0d350d30340c0490d2d0d2833ec0480d250d2033cc0470d1d000005e03450ce7012c34443430cdf012834243410cd70124340433f0ccf,
0xef83b3c0540ef50ef03b1c0530eed0ee83afc0520ee50ee03adc0510edd0ed83abc0500d850ed03a9c0540ecd0ec83a7c0530ec50ec03a5c0520ebd0eb83a3c0510eb50eb03a1c0500ead0ea839fc04f0d850ea039dc0530e9d0e9839bc0520e950e90399c0510e8d0e88397c0500e850e80395c04f0e7d0e78393c04e0d850e70391c0520e6d0e6838fc0510e650e6038dc0500e5d0e5838bc04f0e550e50389c04e0e4d0e48387c04d0d850e40385c0510e3d0e38383c0500e350e30381c04f0e2d0e2837fc04e0e250e2037dc04d0e1d0e1837bc04c0d850e10379c0500e0d0e08377c04f0e050e00375c04e0dfd,
0x1543fe40540ff5014c3fc40520fed000006900590fe50fe03edc0580fdd0fd83ebc0570fd50fd03e9c0560fcd0fc83e7c0550d850fc03e5c0590fbd0fb83e3c0580fb50fb03e1c0570fad0fa83dfc0560fa50fa03ddc0550f9d0f983dbc0540d850f903d9c0580f8d0f883d7c0570f850f803d5c0560f7d0f783d3c0550f750f703d1c0540f6d0f683cfc0530d850f603cdc0570f5d0f583cbc0560f550f503c9c0550f4d0f483c7c0540f450f403c5c0530f3d0f383c3c0520d850f303c1c0560f2d0f283bfc0550f250f203bdc0540f1d0f183bbc0530f150f103b9c0520f0d0f083b7c0510d850f003b5c0550efd,
0x10f8433c05a0d8510f0431c05e10ed10e842fc05d10e510e042dc05c10dd10d842bc05b10d510d0429c05a10cd10c8427c0590d8510c0425c05d10bd10b8423c05c10b510b0421c05b10ad10a841fc05a10a510a041dc059109d109841bc0580d851090419c05c108d1088417c05b10851080415c05a107d1078413c05910751070411c058106d106840fc0570d85106040dc05b105d105840bc05a105510503f9c059104d10483f7c058104510403f5c057103d10383f3c0560d8510303f1c05a102d102440ac3fa0fbf1020401c058101d015c40640561015014c4044052100d01444024000019c015c40040560ffd,
0x11a045dc05f11f511f0470c05e11ed017047a447911cf0160478447711d70158476400001940150474400001c4015c472405511c5000006f005d11bd017046e446d11af016046c405511a5015c46a405611a500000720060119d119845bc05f11951190459c05e118d1188457c05d0d851180455c061117d1178453c06011751170451c05f116d116844fc05e1165116044dc05d115d115844bc05c0d851150449c060114d1148447c05f11451140445c05e113d1138443c05d11351130441c05c112d112843fc05b0d85112043dc05f111d111843bc05e11151110439c05d110d1108437c05c11051100435c05b10fd,
0x18836144bd12cb01984bc44bb12c301944ba44b912bb01904b844b712b3018c4b644b512ab01884b444b312a3018436144b1129b01944b044af129301904ae44ad128b018c4ac44ab128301884aa44a9127b01844a844a71273018036144a5126b01904a444a31263018c4a244a1125b01884a0449f1253018449e449d124b018049c449b121b017c36144991213018c4984497120b01884964495120301844944493119f018049244901247121c465c48f123b017447a405a1235016048c448b1227015848a400001b80154488400001cc017c4864485118f01783614483118701884824481117f0184480447e11ff,
0x13f44fec4db134301904fc44fb1387018c4fa44f813e713b84ecc4f713c301784f644f513d301743fb44f313c701704f2400001b401644e4405f13bd0164469406113b50150469405f13ad13a84e3c4e913a3016447444e7139701584e6400001d4015c4e4400001d001704e24000018c01884e04060137d13784dcc05d13750000066005b11a501984da44d9133b01944d844d71333019036144d5132b01a04d444d31323019c4d244d1131b01984d044cf131301944ce44cd130b01904cc44cb1303018c36144c912fb019c4c844c712f301984c644c512eb01944c444c312e301904c244c112db018c4c044bf12d3,
0x14f8533c06b14f514f0531c06a14ed14e852fc0690d8514e052dc06d14dd14d852bc06c14d514d0529c06b14cd14c8527c06a14c514c0525c06914bd14b8523c0680d8514b0521c06c14ad14a851fc06b14a514a051dc06a149d149851bc06914951490519c068148d1488517c0670d851480515c06b147d1478513c06a14751470511c069146d146850fc0681465146050dc067145d1458507c0660d851450505c06a144d1448503c06914451440501c068143d14384ffc0671435142c50cc508136b13f050ac0641425017c48c4066141d14184d8c0650d8514104d6c069140d14084d4c068140514004d2c06713fd,
0x19c57e405a11a501a048c406e15ed15e8563c06d15e515e0553c06c0d8515d8551c07015d515d054fc06f15cd15c854dc06e15c515b8570c56b15bf159054bc06d15b501b056c406213ad01b056a406a15a515a0567c06711b11598565c063137d019855d406d158d1584562c55415271580558c068157d1578559c0671575157055bc0541399016055a400001b001984eb406a155d1558555c06313ad019048c406c154d1548547c06b0d851540545c06f153d1538543c06e15351530541c06d152d152853fc06c1525152053dc06b151d151853bc06a0d851510539c06e150d1508537c06d15051500535c06c14fd,
0x16f45bec5bb16c301b85bc406d13ad01c45ba45b916bb01c036145b716b301d05b645b516ab01cc5b445b316a301c85b245b1169b01c45b045af169301c05ae45ad168b01bc36145ab168301cc5aa45a9167b01c85a845a7167301c45a645a5166b01c05a445a3166301bc5a245a1165701b8361459f164f01c859e459d164701c459c459b163f01c059a4599163701bc598458a165f165857bc06e16551650579c06d0d851648577c07116451640575c070163d1638573c06f1635162c58cc57c15c701b058a406b1625162057dc58715ff0190586458416171608581c05e160d000006b005c12210178580400001a0,
0x17f85f3c07717f517f05f1c07617ed17e85efc07517e517e05e1c0740d8517d85dfc07817d517d05ddc07717cd17c85dbc07617c517c05d9c07517bd17b45eec5e2175f17b05eac07317ad01b848c407217a517a05e7c06e13ad01bc5e645e5178f01705e440000188015c4884074178517805d5c0730d8517785d3c077177517705d1c076176d17685cfc075176517605cdc074175d17585cbc073175517505c9c0720d8517485c7c076174517405c5c075173d17385c3c074173517305c1c073172d17285bfc072172517205bac0710d8517185b8c075171517105b6c074170d17085b4c073170517005b2c07216fd,
0x18f8632c07b18f518f0630c07a18ed18e862ec07918e51804638c63718ab01e0361463518a301f06344633189b01ec6324631189301e8630462f188b01e462e462c18b718ac61dc077180501e062a4629186f01dc3614627186701ec6264625185f01e86244623185701e462246201887187860fc077187d01d860140781875187060dc077186d186860bc0760d851860609c07a185d1858607c0791855184c614c61017ff01dc6124076184501d46014078183d18385fdc077183518305fbc076182d18285f9c0750d8518205f7c079181d1814606c60017d701dc6044076180d01d46024074180501c44eb407817fd,
0x19f8673c08219f519f0671c08119ed19e866fc08019e519e066dc07f19dd19d866bc07e19d519d0669c07d0d8519c8667c08119c519c0665c08019bd19b8663c07f19b519b0661c07e19ad19a865fc07d19a519a065dc07c0d85199865bc08019951990659c07f198d1988657c07e19851980655c07d197d1978653c07c19751970651c07b0d85196864fc07f1965196064dc07e195d195864bc07d19551950649c07c194d1948647c07b19451940645c07a0d851938643c07e19351930641c07d192d192863fc07c1925192063dc07b191d191863bc07a19151910639c0790d851908636c07d19051900634c07c18fd,
0x1af86b3c0871af51af06b1c0861aed1ae86afc0851ae51ae06adc0841add1ad86abc0831ad51ad06a9c0820d851ac86a7c0861ac51ac06a5c0851abd1ab86a3c0841ab51ab06a1c0831aad1aa869fc0821aa51aa069dc0810d851a9869bc0851a951a90699c0841a8d1a88697c0831a851a80695c0821a7d1a7868fc0811a751a7068dc0800d851a6868bc0841a651a60689c0831a5d1a58687c0821a551a4c694c6901a170200692407e1a4501f44df40811a3d1a38683c0801a351a30681c07f0d851a2867fc0831a251a2067dc0821a1d1a1867bc0811a151a10679c0801a0d1a08677c07f1a051a00675c07e0d85,
0x1bf86f3c08b1bf51bf06f1c08a1bed1be86efc0891be51be06edc0881bdd1bd86ebc0870d851bd06e9c08b1bcd1bc86e7c08a1bc51bc06e5c0891bbd1bb86e3c0881bb51bb06e1c0871bad1ba86dfc0860d851ba06ddc08a1b9d1b986dbc0891b951b906d9c0881b8d1b886d7c0871b851b806d5c0861b7d1b786d3c0850d851b706cbc0891b6d1b686c9c0881b651b606c7c0871b5d1b586c5c0861b551b506c3c0851b4d1b446d2c6cc1b0701e86d046cf1b3701ac6ce4000018401a046940840d851b286bfc0881b251b206bdc0871b1d1b186bbc0861b151b106b9c0851b0d1b086b7c0841b051b006b5c0830d85,
0xf42b8473d1cf300f02b1473b1ceb00ec2aa47391ce300e82a347371cdb00e429c47351cd300e029547331ccb00dc28e47311cc300d8287472f1cbb00d4280472d1cb300d0279472b1cab00cc27247291ca300c826b47271c9b00c426447251c9300c025d47231c8b00bc25647211c8300b824f471f1c7b00b4216471d1c7300b01ad471b1c6b00ac19247191c6300a814e47171c5b00a413647151c5300a010047131c4b009c0f447111c4300980cc470f1c3b009408d470d1c330090074470b1c2b008c04547091c23008800f47071c1b008400847051c13008000347031c0b007c000400000f81c006f5c08c1bfd,
0x15077e40531df5014877c400001a8016c40d47791de301683f147771ddb01643e547751dd301603d947731dcb015c3cd47711dc301583c1476f1dbb01543b5476d1db301503a9476b1dab014c39d47691da3014839147671d9b014438547651d93014037947631d8b013c36d47611d830138360475f1d7b0134353475d1d730130346475b1d6b012c33947591d63012832c47571d5b012432147551d53012031647531d4b011c30b47511d430118300474f1d3b01142f4474d1d3301102eb474b1d2b010c2e247491d2301082db47471d1b01042d447451d1301002cd47431d0b00fc2c647411d0300f82bf473f1cfb,
0x1e05df47bd1ef301dc5d347bb1eeb01d85c747b91ee301d45b847b71edb01d05ac47b51ed301cc5a047b31ecb01c859347b11ec301c457747af1ebb01c055147ad1eb301bc54547ab1eab01b853947a91ea301b452d47a71e9b01b052147a51e9301ac51547a31e8b01a850547a11e8301a44d6479f1e7b01a04ca479d1e73019c4be479b1e6b01984b247991e6301944a647971e5b019049a47951e53018c48447931e4b018846147911e430184455478f1e3b0180449478d1e33017c43d478b1e2b017843147891e23017442547871e1b017041947841e171dec77ac05a1e0d016478240581e05015c78040561dfd,
0x1ff87fdc08c1bd51ff07fbc08b1ba51fe87f9c08a1b751fe07f7c0891b2d1fd87f5c0881afd1fd07f3c0871acd1fc87f1c0861a9d1fc07efc0851a6d1fb87edc0841a2d1fb07ebc08319fd1fa87e9c08219cd1fa07e7c081199d1f987e5c080196d1f907e3c07f193d1f887e1c07e190d1f807dfc07d18d91f787ddc07c18a11f707dbc07b18651f687d9c07a18251f607d7c07917dd1f507d6c7c51f571efc7bec0781f4d01dc7d240761f4501d47d040731f3d1f387c6c0711f351f307cbc06a161901b47ca47c91f1f01707c84000019001604e4407217ad01dc7c440761f0d01d47c240741f0501cc7c040721805,
0xf8740483d20f300f473e483b20eb00f073c483920e300ec73a483720db00e8738483520d300e4736483320cb00e0734483120c300dc732482f20bb00d8730482d20b300d472e482b20ab00d072c482920a300cc72a4827209b00c87284825209300c47264823208b00c07244821208300bc722481f207b00b8720481d207300b471e481b206b00b071c4819206300ac71a4817205b00a87184815205300a47164813204b00a071448112043009c712480f203b0098710480d2033009470e480b202b009070c48092023008c70a4807201b00887084805201300847064803200b008070448012003007c70240000002,
0x17878a487d21f30174788487b21eb0170786487921e3016c77a487721db0168778487521d30164776487321cb0160774487121c3015c772486f21bb0158770486d21b3015476e486b21ab015076c486921a3014c76a4867219b01487684865219301447664863218b014076448612183013c762485f217b0138760485d2173013475e485b216b013075c48592163012c75a4857215b01287584855215301247564853214b012075448512143011c752484f213b0118750484d2133011474e484b212b011074c48492123010c74a4847211b01087484845211301047464843210b01007444841210300fc742483f20fb,
0x1f87e148bd22f301f47df48bb22eb01f07dd48b922e301ec7db48b722db01e87d948b522d301e47d748b322cb01e07be48b122c301dc7bc48af22bb01d87ba48ad22b301d47b848ab22ab01d07b648a922a301cc7b448a7229b01c87b248a5229301c47b048a3228b01c07ae48a1228301bc7ac489f227b01b87aa489d227301b47a8489b226b01b07a64899226301ac7a44897225b01a87a24895225301a47a04893224b01a079e48912243019c79c488f223b019879a488d22330194798488b222b019079648892223018c7944887221b01887924885221301847904883220b018078e48812203017c78c487f21fb,
0x23f88fdc02f208123f08fbc02e207923e88f9c02d207123e08f7c02c206923d88f5c02b206123d08f3c02a205923c88f1c029205123c08efc028204923b88edc027204123b08ebc026203923a88e9c025203123a08e7c024202923988e5c023202123908e3c022201923888e1c021201123808dfc020200923788ddc01f2001000000188db236b02307fd48d92363022c7fb48d7235b02287f948d5235302247f748d3234b02207f548d12343021c7f348cf233b02187f148cd233302147ef48cb232b02107ed48c92323020c7eb48c7231b02087e948c5231302047e748c3230b02007e548c1230301fc7e348bf22fb,
0x24f893dc04f218124f093bc04e217924e8939c04d217124e0937c04c216924d8935c04b216124d0933c04a215924c8931c049215124c092fc048214924b892dc047214124b092bc046213924a8929c045213124a0927c04421292498925c04321212490923c04221192488921c0412111248091fc0402109247891dc03f2101247091bc03e20f92468919c03d20f12460917c03c20e92458915c03b20e12450913c03a20d92448911c03920d1244090fc03820c9243890dc03720c1243090bc03620b92428909c03520b12420907c03420a92418905c03320a12410903c03220992408901c031209124008ffc0302089,
0x25f897dc06f228125f097bc06e227925e8979c06d227125e0977c06c226925d8975c06b226125d0973c06a225925c8971c069225125c096fc068224925b896dc067224125b096bc066223925a8969c065223125a0967c06422292598965c06322212590963c06222192588961c0612211258095fc0602209257895dc05f2201257095bc05e21f92568959c05d21f12560957c05c21e92558955c05b21e12550953c05a21d92548951c05921d1254094fc05821c9253894dc05721c1253094bc05621b92528949c05521b12520947c05421a92518945c05321a12510943c05221992508941c0512191250093fc0502189,
0x848e149bd26f300808df49bb26eb007c8dd4000001226e09b7c08c236926d89b5c08b236126d09b3c08a235926c89b1c089235126c09afc088234926b89adc087234126b09abc086233926a89a9c085233126a09a7c084232926989a5c083232126909a3c082231926889a1c0812311268099fc0802309267899dc07f2301267099bc07e22f92668999c07d22f12660997c07c22e92658995c07b22e12650993c07a22d92648991c07922d1264098fc07822c9263898dc07722c1263098bc07622b92628989c07522b12620987c07422a92618985c07322a12610983c07222992608981c0712291260097fc0702289,
0x10492149fd27f3010091f49fb27eb00fc91d49f927e300f891b49f727db00f491949f527d300f091749f327cb00ec91549f127c300e891349ef27bb00e491149ed27b300e090f49eb27ab00dc90d49e927a300d890b49e7279b00d490949e5279300d090749e3278b00cc90549e1278300c890349df277b00c490149dd277300c08ff49db276b00bc8fd49d9276300b88fb49d7275b00b48f949d5275300b08f749d3274b00ac8f549d1274300a88f349cf273b00a48f149cd273300a08ef49cb272b009c8ed49c9272300988eb49c7271b00948e949c5271300908e749c3270b008c8e549c1270300888e349bf26fb,
0x1849614a3d28f3018095f4a3b28eb017c95d4a3928e3017895b4a3728db01749594a3528d301709574a3328cb016c9554a3128c301689534a2f28bb01649514a2d28b3016094f4a2b28ab015c94d4a2928a3015894b4a27289b01549494a25289301509474a23288b014c9454a21288301489434a1f287b01449414a1d2873014093f4a1b286b013c93d4a192863013893b4a17285b01349394a15285301309374a13284b012c9354a11284301289334a0f283b01249314a0d2833012092f4a0b282b011c92d4a092823011892b4a07281b01149294a05281301109274a03280b010c9254a012803010892349ff27fb,
0x2049a14a7d29f3020099f4a7b29eb01fc99d4a7929e301f899b4a7729db01f49994a7529d301f09974a7329cb01ec9954a7129c301e89934a6f29bb01e49914a6d29b301e098f4a6b29ab01dc98d4a6929a301d898b4a67299b01d49894a65299301d09874a63298b01cc9854a61298301c89834a5f297b01c49814a5d297301c097f4a5b296b01bc97d4a59296301b897b4a57295b01b49794a55295301b09774a53294b01ac9754a51294301a89734a4f293b01a49714a4d293301a096f4a4b292b019c96d4a492923019896b4a47291b01949694a45291301909674a43290b018c9654a41290301889634a3f28fb,
0x2af8abdc03227812af0abbc03127792ae8ab9c03027712ae0ab7c02f27692ad8ab5c02e27612ad0ab3c02d27592ac8ab1c02c27512ac0aafc02b27492ab8aadc02a27412ab0aabc02927392aa8aa9c02827312aa0aa7c02727292a98aa5c02627212a90aa3c02527192a88aa1c02427112a80a9fc02327092a78a9dc02227012a70a9bc02126f92a68a99c02026f12a60a97c01f26e900000098a952a5302309b74a932a4b022c9b54a912a4302289b34a8f2a3b02249b14a8d2a3302209af4a8b2a2b021c9ad4a892a2302189ab4a872a1b02149a94a852a1302109a74a832a0b020c9a54a812a0302089a34a7f29fb,
0x2bf8afdc05228812bf0afbc05128792be8af9c05028712be0af7c04f28692bd8af5c04e28612bd0af3c04d28592bc8af1c04c28512bc0aefc04b28492bb8aedc04a28412bb0aebc04928392ba8ae9c04828312ba0ae7c04728292b98ae5c04628212b90ae3c04528192b88ae1c04428112b80adfc04328092b78addc04228012b70adbc04127f92b68ad9c04027f12b60ad7c03f27e92b58ad5c03e27e12b50ad3c03d27d92b48ad1c03c27d12b40acfc03b27c92b38acdc03a27c12b30acbc03927b92b28ac9c03827b12b20ac7c03727a92b18ac5c03627a12b10ac3c03527992b08ac1c03427912b00abfc0332789,
0x2cf8b3dc07229812cf0b3bc07129792ce8b39c07029712ce0b37c06f29692cd8b35c06e29612cd0b33c06d29592cc8b31c06c29512cc0b2fc06b29492cb8b2dc06a29412cb0b2bc06929392ca8b29c06829312ca0b27c06729292c98b25c06629212c90b23c06529192c88b21c06429112c80b1fc06329092c78b1dc06229012c70b1bc06128f92c68b19c06028f12c60b17c05f28e92c58b15c05e28e12c50b13c05d28d92c48b11c05c28d12c40b0fc05b28c92c38b0dc05a28c12c30b0bc05928b92c28b09c05828b12c20b07c05728a92c18b05c05628a12c10b03c05528992c08b01c05428912c00affc0532889,
0x7cb7e400000860000022801f2ded000002480000096007cb784000009e0000028801f2dd5000002a800000ae2dc8b71c08c2a512dc0b6fc08b2a492db8b6dc08a2a412db0b6bc0892a392da8b69c0882a312da0b67c0872a292d98b65c0862a212d90b63c0852a192d88b61c0842a112d80b5fc0832a092d78b5dc0822a012d70b5bc08129f92d68b59c08029f12d60b57c07f29e92d58b55c07e29e12d50b53c07d29d92d48b51c07c29d12d40b4fc07b29c92d38b4dc07a29c12d30b4bc07929b92d28b49c07829b12d20b47c07729a92d18b45c07629a12d10b43c07529992d08b41c07429912d00b3fc0732989,
0x2ef8bbdc02d2acd2ef0bbbc02c2ac52ee8bb9c02b2abd2ee0bb7c02a2ab52ed8bb5c0292aad2ed0bb3c0282aa52ec8bb1c0272a9d2ec0bafc0262a952eb8badc0252a8d2eb0babc0242a852ea8ba9c0232a7d2ea0ba7c0222a752e98ba5c0212a6d2e90ba3c0202a652e40ba2cb8f2e872e38ba0cb8c2e7f2e2cb9ecb892e772e20b9ccb862e6f2e14b9acb832e672e08b98cb802e5f2dfcb96cb7d2e572df0b94cb7a2e4f2de4b92cb772e472dd8b74c01f2a5d0000010801f2e3500000128000004e007cb8a400000560000016801f2e1d000001880000066007cb844000006e000001c801f2e05000001e8000007e,
0x2ff8bfdc04d2bcd2ff0bfbc04c2bc52fe8bf9c04b2bbd2fe0bf7c04a2bb52fd8bf5c0492bad2fd0bf3c0482ba52fc8bf1c0472b9d2fc0befc0462b952fb8bedc0452b8d2fb0bebc0442b852fa8be9c0432b7d2fa0be7c0422b752f98be5c0412b6d2f90be3c0402b652f88be1c03f2b5d2f80bdfc03e2b552f78bddc03d2b4d2f70bdbc03c2b452f68bd9c03b2b3d2f60bd7c03a2b352f58bd5c0392b2d2f50bd3c0382b252f48bd1c0372b1d2f40bcfc0362b152f38bcdc0352b0d2f30bcbc0342b052f28bc9c0332afd2f20bc7c0322af52f18bc5c0312aed2f10bc3c0302ae52f08bc1c02f2add2f00bbfc02e2ad5,
0x30f8c3dc06d2ccd30f0c3bc06c2cc530e8c39c06b2cbd30e0c37c06a2cb530d8c35c0692cad30d0c33c0682ca530c8c31c0672c9d30c0c2fc0662c9530b8c2dc0652c8d30b0c2bc0642c8530a8c29c0632c7d30a0c27c0622c753098c25c0612c6d3090c23c0602c653088c21c05f2c5d3080c1fc05e2c553078c1dc05d2c4d3070c1bc05c2c453068c19c05b2c3d3060c17c05a2c353058c15c0592c2d3050c13c0582c253048c11c0572c1d3040c0fc0562c153038c0dc0552c0d3030c0bc0542c053028c09c0532bfd3020c07c0522bf53018c05c0512bed3010c03c0502be53008c01c04f2bdd3000bffc04e2bd5,
0x61801f2e2531f0c7bc08c2dc531e8c79c08b2dbd31e0c77c08a2db531d8c75c0892dad31d0c73c0882da531c8c71c0872d9d31c0c6fc0862d9531b8c6dc0852d8d31b0c6bc0842d8531a8c69c0832d7d31a0c67c0822d753198c65c0812d6d3190c63c0802d653188c61c07f2d5d3180c5fc07e2d553178c5dc07d2d4d3170c5bc07c2d453168c59c07b2d3d3160c57c07a2d353158c55c0792d2d3150c53c0782d253148c51c0772d1d3140c4fc0762d153138c4dc0752d0d3130c4bc0742d053128c49c0732cfd3120c47c0722cf53118c45c0712ced3110c43c0702ce53108c41c06f2cdd3100c3fc06e2cd5,
0xacbb94cbd32f300a8bb74cbb32eb00a4bb54cb932e300a0bb34cb732db009cbb14cb532d30098baf4cb332cb0094bad4cb132c30090bab4caf32bb008cba94cad32b30088ba74cab32ab0084ba54c9f32a73278ca8cc9d329f326cca6cc9932973230ca4cc8a328f3214ca2cc8332873204ca0cc8031fb0080ba3401f2e3d0080c9c4000011e007cc9a400001260080c984c94325f3248c96cc913257323cc8ec01f324d000004b80000132007cc904000013a000004f801f32350000051801f322d0000056802032253220c86c01f321d000005880000166007cc84400001720080c824000017a007cb8c402031fd,
0x12cbf94cfd33f30128bf74cfb33eb0124bf54cf933e30120bf34cf733db011cbf14cf533d30118bef4cf333cb0114bed4cf133c30110beb4cef33bb010cbe94ced33b30108be74ceb33ab0104be54ce933a30100be34ce7339b00fcbe14ce5339300f8bdf4ce3338b00f4bdd4ce1338300f0bdb4cdf337b00ecbd94cdd337300e8bd74cdb336b00e4bd54cd9336300e0bd34cd7335b00dcbd14cd5335300d8bcf4cd3334b00d4bcd4cd1334300d0bcb4ccf333b00ccbc94ccd333300c8bc74ccb332b00c4bc54cc9332300c0bc34cc7331b00bcbc14cc5331300b8bbf4cc3330b00b4bbd4cc1330300b0bbb4cbf32fb,
0x1acc394d3d34f301a8c374d3b34eb01a4c354d3934e301a0c334d3734db019cc314d3534d30198c2f4d3334cb0194c2d4d3134c30190c2b4d2f34bb018cc294d2d34b30188c274d2b34ab0184c254d2934a30180c234d27349b017cc214d2534930178c1f4d23348b0174c1d4d2134830170c1b4d1f347b016cc194d1d34730168c174d1b346b0164c154d1934630160c134d17345b015cc114d1534530158c0f4d13344b0154c0d4d1134430150c0b4d0f343b014cc094d0d34330148c074d0b342b0144c054d0934230140c034d07341b013cc014d0534130138bff4d03340b0134bfd4d0134030130bfb4cff33fb,
0x22cc794d7d35f30228c774d7b35eb0224c754d7935e30220c734d7735db021cc714d7535d30218c6f4d7335cb0214c6d4d7135c30210c6b4d6f35bb020cc694d6d35b30208c674d6b35ab0204c654d6935a30200c634d67359b01fcc614d65359301f8c5f4d63358b01f4c5d4d61358301f0c5b4d5f357b01ecc594d5d357301e8c574d5b356b01e4c554d59356301e0c534d57355b01dcc514d55355301d8c4f4d53354b01d4c4d4d51354301d0c4b4d4f353b01ccc494d4d353301c8c474d4b352b01c4c454d49352301c0c434d47351b01bcc414d45351301b8c3f4d43350b01b4c3d4d41350301b0c3b4d3f34fb,
0x36f8dbdc034334136f0dbbc033333936e8db9c032333136e0db7c031332936d8db5c030332136d0db3c02f331936c8db1c02e331136c0dafc02d330936b8dadc02c330136b0dabc02b32f936a8da9c02a32f136a0da7c02932e93698da5c02832e13690da3c02732d93688da1c02632d13680d9fc02532c93678d9dc02432c13670d9bc02332b93668d99c02232b13650d98cd93365f3648d96cd8d36573630d84c02132a90080c81402136453640d8ec020363d0000076801f2de90080c7e4021362d3624d8acd87361b0080d88400001ee007cb7440203615000007e8020360d007cb864d8136030230c7b4d7f35fb,
0x37f8dfdc054344137f0dfbc053343937e8df9c052343137e0df7c051342937d8df5c050342137d0df3c04f341937c8df1c04e341137c0defc04d340937b8dedc04c340137b0debc04b33f937a8de9c04a33f137a0de7c04933e93798de5c04833e13790de3c04733d93788de1c04633d13780ddfc04533c93778dddc04433c13770ddbc04333b93768dd9c04233b13760dd7c04133a93758dd5c04033a13750dd3c03f33993748dd1c03e33913740dcfc03d33893738dcdc03c33813730dcbc03b33793728dc9c03a33713720dc7c03933693718dc5c03833613710dc3c03733593708dc1c03633513700dbfc0353349,
0x38f8e3dc074354138f0e3bc073353938e8e39c072353138e0e37c071352938d8e35c070352138d0e33c06f351938c8e31c06e351138c0e2fc06d350938b8e2dc06c350138b0e2bc06b34f938a8e29c06a34f138a0e27c06934e93898e25c06834e13890e23c06734d93888e21c06634d13880e1fc06534c93878e1dc06434c13870e1bc06334b93868e19c06234b13860e17c06134a93858e15c06034a13850e13c05f34993848e11c05e34913840e0fc05d34893838e0dc05c34813830e0bc05b34793828e09c05a34713820e07c05934693818e05c05834613810e03c05734593808e01c05634513800dffc0553449,
0x7ce7e400002d60084e7c402039ed007cb80402239e50080e78401f39dd00000a6802139d50080d8e402239cd0080e72401f31fd0084e704020361d39b8e6dc08c360139b0e6bc08b35f939a8e69c08a35f139a0e67c08935e93998e65c08835e13990e63c08735d93988e61c08635d13980e5fc08535c93978e5dc08435c13970e5bc08335b93968e59c08235b13960e57c08135a93958e55c08035a13950e53c07f35993948e51c07e35913940e4fc07d35893938e4dc07c35813930e4bc07b35793928e49c07a35713920e47c07935693918e45c07835613910e43c07735593908e41c07635513900e3fc0753549,
0x3a60ebece973af73a10ebcce813aef39f4ebace7a3ae739d8eb8ce7439c70088d9940213ad50080c9e40223acd3a0ceb2ceac3ac73a9ceb0cea53abf3a90eaecea23ab73a7ce9dc0213aad3a98eaacea93a8f0080ea8400002460080ea6401f32710084e8f40203a8d007cc9240213a85007cea0400002660080e9e401f323d0084e9c4e863a6f0080e9a40003a66000002c0021364d0088e964e913a573a40e94ce8e3a4f3a2ce92ce883a1f0084e7840203a3d007cc8240213a35007ce8c400002a60080e8a401f3a2500000ab802139c90080e86401f3a15000009c80213a0d0080e82401f2e0d0088e80402039fd,
0x104dd74efd3bf30100dd54efb3beb00fcdd34ef93be300f8dd14ef73bdb00f4dcf4ef53bd300f0dcd4ef33bcb00ecdcb4ef13bc300e8dc94eef3bbb00e4dc74eed3bb300e0dc54eeb3bab00dcdc34ee93ba300d8dc14ee73b9b00d4dbf4ee53b9300d0dbd4ee33b8b00ccdbb4ee13b8300c8db94edf3b7b00c4db74edd3b7300c0db54edb3b6b00bcdb34ed93b6300b8db14ed73b5b00b4daf4ed53b5300b0dad4ed33b4b00acdab4ed13b4300a8da94ecf3b3b00a4da74ecd3b3300a0da54ecb3b2b009cda34ec93b230098da14ec73b1b0094d9f4ec53b130090d9d4ec33b0b008cd9b4eb73b073ad8ec0ceb43aff,
0x184e174f3d3cf30180e154f3b3ceb017ce134f393ce30178e114f373cdb0174e0f4f353cd30170e0d4f333ccb016ce0b4f313cc30168e094f2f3cbb0164e074f2d3cb30160e054f2b3cab015ce034f293ca30158e014f273c9b0154dff4f253c930150dfd4f233c8b014cdfb4f213c830148df94f1f3c7b0144df74f1d3c730140df54f1b3c6b013cdf34f193c630138df14f173c5b0134def4f153c530130ded4f133c4b012cdeb4f113c430128de94f0f3c3b0124de74f0d3c330120de54f0b3c2b011cde34f093c230118de14f073c1b0114ddf4f053c130110ddd4f033c0b010cddb4f013c030108dd94eff3bfb,
0x204e574f7d3df30200e554f7b3deb01fce534f793de301f8e514f773ddb01f4e4f4f753dd301f0e4d4f733dcb01ece4b4f713dc301e8e494f6f3dbb01e4e474f6d3db301e0e454f6b3dab01dce434f693da301d8e414f673d9b01d4e3f4f653d9301d0e3d4f633d8b01cce3b4f613d8301c8e394f5f3d7b01c4e374f5d3d7301c0e354f5b3d6b01bce334f593d6301b8e314f573d5b01b4e2f4f553d5301b0e2d4f533d4b01ace2b4f513d4301a8e294f4f3d3b01a4e274f4d3d3301a0e254f4b3d2b019ce234f493d230198e214f473d1b0194e1f4f453d130190e1d4f433d0b018ce1b4f413d030188e194f3f3cfb,
0x3e80fbecf9e3ef73e74fbccf9a3eef3e64f97c0233b090088fb840213edd0080c9b40233ed50084ea740223ecd0084fb240203215008cfb04fae3ebf3eb4faac0213a910088fac40203ead007cd8540213a7d0088e9840233e9d0084e8740223e950084d8d40233e8d0084e8040223e850084d8440233e7d0084e7940223a11008cf9c40213e6d0080e8d402239f5008cf98402139cd0088e764f953e530230e6d4f933e4b022ce6b4f913e430228e694f8f3e3b0224e674f8d3e330220e654f8b3e2b021ce634f893e230218e614f873e1b0214e5f4f853e130210e5d4f833e0b020ce5b4f813e030208e594f7f3dfb,
0x3ff8ffdc03e3be13ff0ffbc03d3bd93fe8ff9c03c3bd13fe0ff7c03b3bc93fd8ff5c03a3bc13fd0ff3c0393bb93fc8ff1c0383bb13fc0fefc0373ba93fb8fedc0363ba13fb0febc0353b993fa8fe9c0343b913fa0fe7c0333b893f98fe5c0323b813f90fe3c0313b793f88fe1c0303b713f80fdfc02f3b693f78fddc02e3b613f70fdbc02d3b593f68fd9c02c3b513f60fd7c02b3b493f58fd5c02a3b413f50fd3c0293b393f48fd1c0283b313f40fcfc0273b293f38fcdc0263b213f30fcbc0253b193f28fc9c0243b113ee8fc8cfb93f1f3ed8fc6cfb43f173ec4fc4cfa93f0f3ea0fc2cfa63f073e90fc0cfa23eff,
0x40f903dc05e3ce140f103bc05d3cd940e9039c05c3cd140e1037c05b3cc940d9035c05a3cc140d1033c0593cb940c9031c0583cb140c102fc0573ca940b902dc0563ca140b102bc0553c9940a9029c0543c9140a1027c0533c894099025c0523c814091023c0513c794089021c0503c71408101fc04f3c69407901dc04e3c61407101bc04d3c594069019c04c3c514061017c04b3c494059015c04a3c414051013c0493c394049011c0483c31404100fc0473c29403900dc0463c21403100bc0453c194029009c0443c114021007c0433c094019005c0423c014011003c0413bf94009001c0403bf14000fffc03f3be9,
0x41f907dc07e3de141f107bc07d3dd941e9079c07c3dd141e1077c07b3dc941d9075c07a3dc141d1073c0793db941c9071c0783db141c106fc0773da941b906dc0763da141b106bc0753d9941a9069c0743d9141a1067c0733d894199065c0723d814191063c0713d794189061c0703d71418105fc06f3d69417905dc06e3d61417105bc06d3d594169059c06c3d514161057c06b3d494159055c06a3d414151053c0693d394149051c0683d31414104fc0673d29413904dc0663d21413104bc0653d194129049c0643d114121047c0633d094119045c0623d014111043c0613cf94109041c0603cf1410103fc05f3ce9,
0x42f90bdc0323f9542f10bbc0313f8d42e90b9c0303f8542e10b7c02f3f7d42d90b5c02e3f7542d10b3c02d3f6d42c90b1c02c3f6542c10afc02b3f5d42b90adc02a3f5542b10abc0293f4d42a90a9c0283f4542a10a7c0273f3d42990a5c0263f3542910a3c0253f2d42810a2d09f4287427909cc0243f25008cfb4402442750088e7140233ea54269099c08c3e514261097c08b3e494259095c08a3e414251093c0893e394249091c0883e31424108fc0873e29423908dc0863e21423108bc0853e194229089c0843e114221087c0833e094219085c0823e014211083c0813df94209081c0803df1420107fc07f3de9,
0x43f90fdc052409543f10fbc051408d43e90f9c050408543e10f7c04f407d43d90f5c04e407543d10f3c04d406d43c90f1c04c406543c10efc04b405d43b90edc04a405543b10ebc049404d43a90e9c048404543a10e7c047403d43990e5c046403543910e3c045402d43890e1c044402543810dfc043401d43790ddc042401543710dbc041400d43690d9c040400543610d7c03f3ffd43590d5c03e3ff543510d3c03d3fed43490d1c03c3fe543410cfc03b3fdd43390cdc03a3fd543310cbc0393fcd43290c9c0383fc543210c7c0373fbd43190c5c0363fb543110c3c0353fad43090c1c0343fa543010bfc0333f9d,
0x44f913dc072419544f113bc071418d44e9139c070418544e1137c06f417d44d9135c06e417544d1133c06d416d44c9131c06c416544c112fc06b415d44b912dc06a415544b112bc069414d44a9129c068414544a1127c067413d4499125c06641354491123c065412d4489121c0644125448111fc063411d447911dc0624115447111bc061410d4469119c06041054461117c05f40fd4459115c05e40f54451113c05d40ed4449111c05c40e5444110fc05b40dd443910dc05a40d5443110bc05940cd4429109c05840c54421107c05740bd4419105c05640b54411103c05540ad4409101c05440a544010ffc053409d,
0x88faa4024427d009517c402345ed008917a40213a41009109c402545dd008d17640223e61009117440233e9945c9171c08c426545c116fc08b425d45b916dc08a425545b116bc089424d45a9169c088424545a1167c087423d4599165c08642354591163c085422d4589161c0844225458115fc083421d457915dc0824215457115bc081420d4569159c08042054561157c07f41fd4559155c07e41f54551153c07d41ed4549151c07c41e5454114fc07b41dd453914dc07a41d5453114bc07941cd4529149c07841c54521147c07741bd4519145c07641b54511143c07541ad4509141c07441a5450113fc073419d,
0x46191bed18146f745f91bcd17d46ef45e51bad17845d700950a3402446dd008d1b6402246d500851b4402046cd007d1b2400004060095174402446bd008d1ae402246b500851ac402046ad007d1aa4000041200951a8519e469f46751a6d19c4697466d1a4d198468f465d1a2d193468746491a0d190467f463d18dc0233e89009117b40233e79009119a402246650084e8b40233e69009119640224655008519440203a85008cf97402446450088fa340234275009118e40223e7d008d18c40223ed5009118a40233ee500951884023461d0088fae40244615008d1844022460d0085182402032310095180402345fd,
0x1090dd51fd47f301050db51fb47eb01010d951f947e300fd0d751f747db00f90d551f547d300f50d351f347cb00f10d151f147c300ed0cf51ef47bb00e90cd51ed47b300e50cb51eb47ab00e10c951e947a300dd0c751e7479b00d90c551e5479300d50c351e3478b00d10c151e1478300cd0bf51df477b00c90bd51dd477300c50bb51db476b00c10b951d9476300bd0b751d7475b00b90b551d5475300b50b351d3474b00b10b151d1474300ad0af51cf473b00a90ad51cd473300a50ab51cb472b00a10a951c94723009d0a751c7471b00990a551b9471746e11c4d1b1470f46c11c2d1a94707462d1c0d18946ff,
0x18911d523d48f3018511b523b48eb0181119523948e3017d117523748db0179115523548d30175113523348cb0171111523148c3016d10f522f48bb016910d522d48b3016510b522b48ab0161109522948a3015d1075227489b01591055225489301551035223488b015110152214883014d0ff521f487b01490fd521d487301450fb521b486b01410f952194863013d0f75217485b01390f55215485301350f35213484b01310f152114843012d0ef520f483b01290ed520d483301250eb520b482b01210e952094823011d0e75207481b01190e55205481301150e35203480b01110e152014803010d0df51ff47fb,
0x20915d527d49f3020515b527b49eb0201159527949e301fd157527749db01f9155527549d301f5153527349cb01f1151527149c301ed14f526f49bb01e914d526d49b301e514b526b49ab01e1149526949a301dd1475267499b01d91455265499301d51435263498b01d11415261498301cd13f525f497b01c913d525d497301c513b525b496b01c11395259496301bd1375257495b01b91355255495301b51335253494b01b11315251494301ad12f524f493b01a912d524d493301a512b524b492b01a112952494923019d1275247491b01991255245491301951235243490b019112152414903018d11f523f48fb,
0xb11d252bd4af300ad1d052bb4aeb00a91ce52b94ae300a51cc52b74adb00a11ca52b34ad74ac92b4d29e4a73009d1c852ad4ac74ab12b0d2a44abf4a892aed2a14a7f00991c640254aad00912aa40234aa500892a840214a9d00812a6401f4a95000013780264a8d009119c402546e100992a04024466100951b040274a75009118040254a6d009129a40234a65008929840214a5d0081296401f4a55000014592934a4b023117152914a43022d16f528f4a3b022916d528d4a33022516b528b4a2b022116952894a23021d16752874a1b021916552854a13021516352834a0b021116152814a03020d15f527f49fb,
0x13121252fd4bf3012d21052fb4beb012920e52f94be3012520c52f74bdb012120a52f54bd3011d20852f34bcb011920652f14bc3011520452ef4bbb011120252ed4bb3010d20052eb4bab01091fe52e94ba301051fc52e74b9b01011fa52e54b9300fd1f852e34b8b00f91f652e14b8300f51f452df4b7b00f11f252dd4b7300ed1f052db4b6b00e91ee52d94b6300e51ec52d74b5b00e11ea52d54b5300dd1e852d34b4b00d91e652d14b4300d51e452cf4b3b00d11e252cd4b3300cd1e052cb4b2b00c91de52c94b2300c51dc52c74b1b00c11da52c54b1300bd1d852c34b0b00b91d652c14b0300b51d452bf4afb,
0x1b1252533d4cf301ad250533b4ceb01a924e53394ce301a524c53374cdb01a124a53354cd3019d24853334ccb019924653314cc30195244532f4cbb0191242532d4cb3018d240532b4cab018923e53294ca3018523c53274c9b018123a53254c93017d23853234c8b017923653214c830175234531f4c7b0171232531d4c73016d230531b4c6b016922e53194c63016522c53174c5b016122a53154c53015d22853134c4b015922653114c430155224530f4c3b0151222530d4c33014d220530b4c2b014921e53094c23014521c53074c1b014121a53054c13013d21853034c0b013921653014c03013521452ff4bfb,
0x231292537d4df3022d290537b4deb022928e53794de3022528c53774ddb022128a53754dd3021d28853734dcb021928653714dc30215284536f4dbb0211282536d4db3020d280536b4dab020927e53694da3020527c53674d9b020127a53654d9301fd27853634d8b01f927653614d8301f5274535f4d7b01f1272535d4d7301ed270535b4d6b01e926e53594d6301e526c53574d5b01e126a53554d5301dd26853534d4b01d926653514d4301d5264534f4d3b01d1262534d4d3301cd260534b4d2b01c925e53494d2301c525c53474d1b01c125a53454d1301bd25853434d0b01b925653414d0301b5254533f4cfb,
0x993be53bd4e3b00953bc40234eed00893ba40213eb1009938840254edd00913b640234ed500893b440214ecd00813b2401f4ec5000015a80264a75009518b40264a71009d3ac53984eaf4ea53aad3944e9f00993a8402445f100993a640244e95008d19640264e8d00953a240244e85008d3a040223ad9009d39e539d4e47009939c40244e6d008d39a40223e9d009939840254619009d396402545d50099394402545f9009d38c40264e45009517940274e3d009538e40244635009938c40254e2d009119e40274e25009538840244621009938640254a81009d38440254a75009938240254e050091193537f4dfb,
0x4ff93fdc02c4af94ff13fbc02b4af14fe93f9c02a4ae94fe13f7c0294ae14fd93f5c0284ad94f893f4d3e14fcf4f613f2d3d74fc74f393f0d3ae4fbf4eb53eed3a44fb74e7d3ecd3994faf4e5d3ead3954fa74e4d3e8d3924f9f4e413e6d38d4f974e293e4d3874f8f4e15383c0274ac900993e040254f7d00913de40234f7500893dc40214f6d00813da401f4f65000014f80274a7100993d640254f5500913d440234f4d00893d240214f4500813d0401f4f3d000015180274f354f1d3ccd3bf4f2f4e8d3cad3b94f274ee13c8d3b04ebf00953c640244f15008d3c440224f0d00853c240204f05007d3c04000054e,
0x50f943dc04c4bf950f143bc04b4bf150e9439c04a4be950e1437c0494be150d9435c0484bd950d1433c0474bd150c9431c0464bc950c142fc0454bc150b942dc0444bb950b142bc0434bb150a9429c0424ba950a1427c0414ba15099425c0404b995091423c03f4b915089421c03e4b89508141fc03d4b81507941dc03c4b79507141bc03b4b715069419c03a4b695061417c0394b615059415c0384b595051413c0374b515049411c0364b49504140fc0354b41503940dc0344b39503140bc0334b315029409c0324b295021407c0314b215019405c0304b195011403c02f4b115009401c02e4b0950013ffc02d4b01,
0x51f947dc06c4cf951f147bc06b4cf151e9479c06a4ce951e1477c0694ce151d9475c0684cd951d1473c0674cd151c9471c0664cc951c146fc0654cc151b946dc0644cb951b146bc0634cb151a9469c0624ca951a1467c0614ca15199465c0604c995191463c05f4c915189461c05e4c89518145fc05d4c81517945dc05c4c79517145bc05b4c715169459c05a4c695161457c0594c615159455c0584c595151453c0574c515149451c0564c49514144fc0554c41513944dc0544c39513144bc0534c315129449c0524c295121447c0514c215119445c0504c195111443c04f4c115109441c04e4c09510143fc04d4c01,
0x52f94bdc08c4df952f14bbc08b4df152e94b9c08a4de952e14b7c0894de152d94b5c0884dd952d14b3c0874dd152c94b1c0864dc952c14afc0854dc152b94adc0844db952b14abc0834db152a94a9c0824da952a14a7c0814da152994a5c0804d9952914a3c07f4d9152894a1c07e4d89528149fc07d4d81527949dc07c4d79527149bc07b4d715269499c07a4d695261497c0794d615259495c0784d595251493c0774d515249491c0764d49524148fc0754d41523948dc0744d39523148bc0734d315229489c0724d295221487c0714d215219485c0704d195211483c06f4d115209481c06e4d09520147fc06d4d01,
0x53f94fdc02e500553f14fbc02d4ffd53e94f9c02c4ff553e14f7c02b4fed53d94f5c02a4fe553c94f4d4f153cf53c14ebc0294fdd00a13f5402953bd00994ee402553b500914ec4023466953a94e0c02753a500994e84025539d00914e64023539500894e44021538d00814e2401f538500001968028537d53654ded4d7537753594dcd4d2536f53454dad4cc532f009d4d840254ea1009938f4027535500954d44024534d008d19140264e25009d4d04025533d00914ce402353350088f9c40264e11009d4ca54c9531f00954c8402445dd00994c64025531500914c44023530d00814c2401f530500014c080000000,
0x54f953dc04e510554f153bc04d50fd54e9539c04c50f554e1537c04b50ed54d9535c04a50e554d1533c04950dd54c9531c04850d554c152fc04750cd54b952dc04650c554b152bc04550bd54a9529c04450b554a1527c04350ad5499525c04250a55491523c041509d5489521c0405095548151fc03f508d547951dc03e5085547151bc03d507d5469519c03c50755461517c03b506d5459515c03a50655451513c039505d5449511c0385055544150fc037504d543950dc0365045543150bc035503d5429509c03450355421507c033502d5419505c03250255411503c031501d5409501c030501554014ffc02f500d,
0x55f957dc06e520555f157bc06d51fd55e9579c06c51f555e1577c06b51ed55d9575c06a51e555d1573c06951dd55c9571c06851d555c156fc06751cd55b956dc06651c555b156bc06551bd55a9569c06451b555a1567c06351ad5599565c06251a55591563c061519d5589561c0605195558155fc05f518d557955dc05e5185557155bc05d517d5569559c05c51755561557c05b516d5559555c05a51655551553c059515d5549551c0585155554154fc057514d553954dc0565145553154bc055513d5529549c05451355521547c053512d5519545c05251255511543c051511d5509541c0505115550153fc04f510d,
0xa15be40274e5500a55bc40274e1d56e95b9c08c52f556e15b7c08b52ed56d95b5c08a52e556d15b3c08952dd56c95b1c08852d556c15afc08752cd56b95adc08652c556b15abc08552bd56a95a9c08452b556a15a7c08352ad56995a5c08252a556915a3c081529d56895a1c0805295568159fc07f528d567959dc07e5285567159bc07d527d5669599c07c52755661597c07b526d5659595c07a52655651593c079525d5649591c0785255564158fc077524d563958dc0765245563158bc075523d5629589c07452355621587c073522d5619585c07252255611583c071521d5609581c0705215560157fc06f520d,
0x992a2402857f5009d5fc402657ed00955fa402457e5008d5f8402257dd00855f6402057d5007d5f44000071600a55d9402857c5009d3e1402a57bd009d38355e657b757915ecd5e257af577d5ead5de57a7576d5e8d5da579f57615d7c0285795009d3d74029578d009d3a440285785009d5e040264ab100a55c840285775009d5dc40264a7d00a55c240285765009d3ae402956f900a15d64027575500993c7402a574d009d5d240265361572d5d0d5c9573f57195ced5c3573757055ccd5bf56f700a55ca40274e4900a15c84027571d00993af40295715009d5c440264e5900a15c240274e6500a55c040274e35,
0x9563e402458f5008d63c402258ed008563a402058e5007d638400006fa00a15d2402a570900a5634563258cf57f5631c02853bd00a1630402658bd00953a6402a56f900a562c562758af57c562ad62458a75795628d61f587700a162640265895009539c4028588d00996224025588500916204023463900a161e40265325009d61c4026586d009561a40245865008d6184022585d008561640205855007d6144000074a00a95ca560d58475831610d601583f57f960ed5f357cb00a55e14028582d009d60a4026582500956084024581d008d6064022581500856044020580d007d6024000076e00a5600402757fd,
0x59f967dc03e547559f167bc03d546d59e9679c03c546559e1677c03b545d59d9675c03a545559d1673c039544d59c9671c038544559c166fc037543d59b966dc036543559b166bc035542d59a9669c034542559a1667c033541d5999665c03254155991663c031540d5989661c0305405598165fc02f53fd597965dc02e53f5597165bc02d53ed5969659c02c53e55961657c02b53dd5921656d64759575919654d645594f5911652d643594758d9650d635593f58b964ed62d5937584d64cd612592f57c164ad5ee592757515d1c02a53d500a54f1402a576500a54eb402a572100a5642564158df009d640402658fd,
0x5af96bdc05e55755af16bbc05d556d5ae96b9c05c55655ae16b7c05b555d5ad96b5c05a55555ad16b3c059554d5ac96b1c05855455ac16afc057553d5ab96adc05655355ab16abc055552d5aa96a9c05455255aa16a7c053551d5a996a5c05255155a916a3c051550d5a896a1c05055055a8169fc04f54fd5a7969dc04e54f55a7169bc04d54ed5a69699c04c54e55a61697c04b54dd5a59695c04a54d55a51693c04954cd5a49691c04854c55a4168fc04754bd5a3968dc04654b55a3168bc04554ad5a29689c04454a55a21687c043549d5a19685c04254955a11683c041548d5a09681c04054855a0167fc03f547d,
0x5bf96fdc07e56755bf16fbc07d566d5be96f9c07c56655be16f7c07b565d5bd96f5c07a56555bd16f3c079564d5bc96f1c07856455bc16efc077563d5bb96edc07656355bb16ebc075562d5ba96e9c07456255ba16e7c073561d5b996e5c07256155b916e3c071560d5b896e1c07056055b816dfc06f55fd5b796ddc06e55f55b716dbc06d55ed5b696d9c06c55e55b616d7c06b55dd5b596d5c06a55d55b516d3c06955cd5b496d1c06855c55b416cfc06755bd5b396cdc06655b55b316cbc06555ad5b296c9c06455a55b216c7c063559d5b196c5c06255955b116c3c061558d5b096c1c06055855b016bfc05f557d,
0x9d4cc40285cf5009d73c40265ced00952a34029576900a9738402856f100a55d7402a5cd55ccd734d7325cc300a15ef40295cc5009d4ef40285cbd009d72e40265cb5009572c4024464100a572a4028578d00a972857255c9f5c8d726d7215c7b00a57244027589900a17224027535d00a572040275c7d00994d040285c75009d4d24029570d5c69719c08c56e55c61717c08b56dd5c59715c08a56d55c51713c08956cd5c49711c08856c55c4170fc08756bd5c3970dc08656b55c3170bc08556ad5c29709c08456a55c21707c083569d5c19705c08256955c11703c081568d5c09701c08056855c016ffc07f567d,
0x5df977dc03c59e55df177bc03b59dd5de9779c03a59d55de1777c03959cd5dd9775c03859c55dd1773c03759bd5dc9771c03659b55dc176fc03559ad5db976dc03459a55db176bc033599d5da9769c03259955da1767c031598d5d99765c03059855d91763c02f597d5d89761c02e59755d8175fc02d596d5d7975dc02c59655d6975cd7595d6f5d61757c02b595d00a95ee402b5d2d5d39756d74d5d575d31754d73a5d4f5ce5752d7375d475cd9750d72b5d3f5ca571cc02a574500a55f2402a5d2d5d1574ad7445d275d0d748d7425d1f5d05746d7405cfb00a15ca40295c8900a15c540295c7500a15c040295cfd,
0x5ef97bdc05c5ae55ef17bbc05b5add5ee97b9c05a5ad55ee17b7c0595acd5ed97b5c0585ac55ed17b3c0575abd5ec97b1c0565ab55ec17afc0555aad5eb97adc0545aa55eb17abc0535a9d5ea97a9c0525a955ea17a7c0515a8d5e997a5c0505a855e917a3c04f5a7d5e897a1c04e5a755e8179fc04d5a6d5e7979dc04c5a655e7179bc04b5a5d5e69799c04a5a555e61797c0495a4d5e59795c0485a455e51793c0475a3d5e49791c0465a355e4178fc0455a2d5e3978dc0445a255e3178bc0435a1d5e29789c0425a155e21787c0415a0d5e19785c0405a055e11783c03f59fd5e09781c03e59f55e0177fc03d59ed,
0x5ff97fdc07c5be55ff17fbc07b5bdd5fe97f9c07a5bd55fe17f7c0795bcd5fd97f5c0785bc55fd17f3c0775bbd5fc97f1c0765bb55fc17efc0755bad5fb97edc0745ba55fb17ebc0735b9d5fa97e9c0725b955fa17e7c0715b8d5f997e5c0705b855f917e3c06f5b7d5f897e1c06e5b755f817dfc06d5b6d5f797ddc06c5b655f717dbc06b5b5d5f697d9c06a5b555f617d7c0695b4d5f597d5c0685b455f517d3c0675b3d5f497d1c0665b355f417cfc0655b2d5f397cdc0645b255f317cbc0635b1d5f297c9c0625b155f217c7c0615b0d5f197c5c0605b055f117c3c05f5afd5f097c1c05e5af55f017bfc05d5aed,
0xed77b583d60f300e9779583b60eb00e5777583960e300e1775583760db00dd773583560d300d9771583360cb00d576f583160c300d176d582f60bb00cd76b582d60b300c9769582b60ab00c5767582960a300c17655827609b00bd7635825609300b97615823608b00b575f5821608300b175d40000942607981dc08c5c65607181bc08b5c5d6069819c08a5c556061817c0895c4d6059815c0885c456051813c0875c3d6049811c0865c35604180fc0855c2d603980dc0845c25603180bc0835c1d6029809c0825c156021807c0815c0d6019805c0805c056011803c07f5bfd6009801c07e5bf560017ffc07d5bed,
0x16d7bb587d61f301697b9587b61eb01657b7587961e301617b5587761db015d7b3587561d301597b1587361cb01557af587161c301517ad586f61bb014d7ab586d61b301497a9586b61ab01457a7586961a301417a55867619b013d7a35865619301397a15863618b013579f58616183013179d585f617b012d79b585d61730129799585b616b01257975859616301217955857615b011d7935855615301197915853614b011578f58516143011178d584f613b010d78b584d61330109789584b612b01057875849612301017855847611b00fd7835845611300f97815843610b00f577f5841610300f177d583f60fb,
0x1ed7fb58bd62f301e97f958bb62eb01e57f758b962e301e17f558b762db01dd7f358b562d301d97f158b362cb01d57ef58b162c301d17ed58af62bb01cd7eb58ad62b301c97e958ab62ab01c57e758a962a301c17e558a7629b01bd7e358a5629301b97e158a3628b01b57df58a1628301b17dd589f627b01ad7db589d627301a97d9589b626b01a57d75899626301a17d55897625b019d7d35895625301997d15893624b01957cf5891624301917cd588f623b018d7cb588d623301897c9588b622b01857c75889622301817c55887621b017d7c35885621301797c15883620b01757bf5881620301717bd587f61fb,
0x63f98fdc03a60f163f18fbc03960e963e98f9c03860e163e18f7c03760d963d98f5c03660d163d18f3c03560c963c98f1c03460c163c18efc03360b963b98edc03260b163b18ebc03160a963a98e9c03060a163a18e7c02f609963998e5c02e609163918e3c02d6089000025798e16383023181d58df637b022d81b58dd6373022981958db636b022581758d96363022181558d7635b021d81358d56353021981158d3634b021580f58d16343021180d58cf633b020d80b58cd6333020980958cb632b020580758c96323020180558c7631b01fd80358c5631301f980158c3630b01f57ff58c1630301f17fd58bf62fb,
0x64f993dc05a61f164f193bc05961e964e9939c05861e164e1937c05761d964d9935c05661d164d1933c05561c964c9931c05461c164c192fc05361b964b992dc05261b164b192bc05161a964a9929c05061a164a1927c04f61996499925c04e61916491923c04d61896489921c04c6181648191fc04b6179647991dc04a6171647191bc04961696469919c04861616461917c04761596459915c04661516451913c04561496449911c0446141644190fc0436139643990dc0426131643190bc04161296429909c04061216421907c03f61196419905c03e61116411903c03d61096409901c03c610164018ffc03b60f9,
0x65f997dc07a62f165f197bc07962e965e9979c07862e165e1977c07762d965d9975c07662d165d1973c07562c965c9971c07462c165c196fc07362b965b996dc07262b165b196bc07162a965a9969c07062a165a1967c06f62996599965c06e62916591963c06d62896589961c06c6281658195fc06b6279657995dc06a6271657195bc06962696569959c06862616561957c06762596559955c06662516551953c06562496549951c0646241654194fc0636239653994dc0626231653194bc06162296529949c06062216521947c05f62196519945c05e62116511943c05d62096509941c05c6201650193fc05b61f9,
0xed8ff59bd66f300e98fd59bb66eb00e58fb59b966e300e18f959b766db00dd8f759b566d300d98f559b366cb00d58f359b166c300d18f159af66bb00cd8ef59ad66b300c98ed59ab66ab00c58eb59a966a300c18e959a7669b00bd8e759a5669300b98e54000097a66899a1c08c6381668199fc08b6379667999dc08a6371667199bc08963696669999c08863616661997c08763596659995c08663516651993c08563496649991c0846341664198fc0836339663998dc0826331663198bc08163296629989c08063216621987c07f63196619985c07e63116611983c07d63096609981c07c6301660197fc07b62f9,
0x16d93f59fd67f3016993d59fb67eb016593b59f967e3016193959f767db015d93759f567d3015993559f367cb015593359f167c3015193159ef67bb014d92f59ed67b3014992d59eb67ab014592b59e967a3014192959e7679b013d92759e56793013992559e3678b013592359e16783013192159df677b012d91f59dd6773012991d59db676b012591b59d96763012191959d7675b011d91759d56753011991559d3674b011591359d16743011191159cf673b010d90f59cd6733010990d59cb672b010590b59c96723010190959c7671b00fd90759c5671300f990559c3670b00f590359c1670300f190159bf66fb,
0x1ed97f5a3d68f301e997d5a3b68eb01e597b5a3968e301e19795a3768db01dd9775a3568d301d99755a3368cb01d59735a3168c301d19715a2f68bb01cd96f5a2d68b301c996d5a2b68ab01c596b5a2968a301c19695a27689b01bd9675a25689301b99655a23688b01b59635a21688301b19615a1f687b01ad95f5a1d687301a995d5a1b686b01a595b5a19686301a19595a17685b019d9575a15685301999555a13684b01959535a11684301919515a0f683b018d94f5a0d6833018994d5a0b682b018594b5a09682301819495a07681b017d9475a05681301799455a03680b01759435a016803017194159ff67fb,
0x69f9a7dc03c670169f1a7bc03b66f969e9a79c03a66f169e1a77c03966e969d9a75c03866e169d1a73c03766d969c9a71c03666d169c1a6fc03566c969b9a6dc03466c169b1a6bc03366b969a9a69c03266b169a1a67c03166a96999a65c03066a16991a63c02f669900002659a61698302319a15a5f697b022d99f5a5d6973022999d5a5b696b022599b5a59696302219995a57695b021d9975a55695302199955a53694b02159935a51694302119915a4f693b020d98f5a4d6933020998d5a4b692b020598b5a49692302019895a47691b01fd9875a45691301f99855a43690b01f59835a41690301f19815a3f68fb,
0x6af9abdc05c68016af1abbc05b67f96ae9ab9c05a67f16ae1ab7c05967e96ad9ab5c05867e16ad1ab3c05767d96ac9ab1c05667d16ac1aafc05567c96ab9aadc05467c16ab1aabc05367b96aa9aa9c05267b16aa1aa7c05167a96a99aa5c05067a16a91aa3c04f67996a89aa1c04e67916a81a9fc04d67896a79a9dc04c67816a71a9bc04b67796a69a99c04a67716a61a97c04967696a59a95c04867616a51a93c04767596a49a91c04667516a41a8fc04567496a39a8dc04467416a31a8bc04367396a29a89c04267316a21a87c04167296a19a85c04067216a11a83c03f67196a09a81c03e67116a01a7fc03d6709,
0x6bf9afdc07c69016bf1afbc07b68f96be9af9c07a68f16be1af7c07968e96bd9af5c07868e16bd1af3c07768d96bc9af1c07668d16bc1aefc07568c96bb9aedc07468c16bb1aebc07368b96ba9ae9c07268b16ba1ae7c07168a96b99ae5c07068a16b91ae3c06f68996b89ae1c06e68916b81adfc06d68896b79addc06c68816b71adbc06b68796b69ad9c06a68716b61ad7c06968696b59ad5c06868616b51ad3c06768596b49ad1c06668516b41acfc06568496b39acdc06468416b31acbc06368396b29ac9c06268316b21ac7c06168296b19ac5c06068216b11ac3c05f68196b09ac1c05e68116b01abfc05d6809,
0xfda835b3d6cf300f9a815b3b6ceb00f5a7f5b396ce300f1a7d5b376cdb00eda7b5b356cd300e9a795b336ccb00e5a775b316cc300e1a755b2f6cbb00dda735b2d6cb300d9a715b2b6cab00d5a6f5b296ca300d1a6d5b276c9b00cda6b5b256c9300c9a695b236c8b00c5a675b216c8300c1a65400009b26c79b1dc08c69816c71b1bc08b69796c69b19c08a69716c61b17c08969696c59b15c08869616c51b13c08769596c49b11c08669516c41b0fc08569496c39b0dc08469416c31b0bc08369396c29b09c08269316c21b07c08169296c19b05c08069216c11b03c07f69196c09b01c07e69116c01affc07d6909,
0x17dac35b7d6df30179ac15b7b6deb0175abf5b796de30171abd5b776ddb016dabb5b756dd30169ab95b736dcb0165ab75b716dc30161ab55b6f6dbb015dab35b6d6db30159ab15b6b6dab0155aaf5b696da30151aad5b676d9b014daab5b656d930149aa95b636d8b0145aa75b616d830141aa55b5f6d7b013daa35b5d6d730139aa15b5b6d6b0135a9f5b596d630131a9d5b576d5b012da9b5b556d530129a995b536d4b0125a975b516d430121a955b4f6d3b011da935b4d6d330119a915b4b6d2b0115a8f5b496d230111a8d5b476d1b010da8b5b456d130109a895b436d0b0105a875b416d030101a855b3f6cfb,
0x1fdb035bbd6ef301f9b015bbb6eeb01f5aff5bb96ee301f1afd5bb76edb01edafb5bb56ed301e9af95bb36ecb01e5af75bb16ec301e1af55baf6ebb01ddaf35bad6eb301d9af15bab6eab01d5aef5ba96ea301d1aed5ba76e9b01cdaeb5ba56e9301c9ae95ba36e8b01c5ae75ba16e8301c1ae55b9f6e7b01bdae35b9d6e7301b9ae15b9b6e6b01b5adf5b996e6301b1add5b976e5b01adadb5b956e5301a9ad95b936e4b01a5ad75b916e4301a1ad55b8f6e3b019dad35b8d6e330199ad15b8b6e2b0195acf5b896e230191acd5b876e1b018dacb5b856e130189ac95b836e0b0185ac75b816e030181ac55b7f6dfb,
0x6ff9bfdc0426d116ff1bfbc0416d096fe9bf9c0406d016fe1bf7c03f6cf96fd9bf5c03e6cf16fd1bf3c03d6ce96fc9bf1c03c6ce16fc1befc03b6cd96fb9bedc03a6cd16fb1bebc0396cc96fa9be9c0386cc16fa1be7c0376cb96f99be5c0366cb16f91be3c0356ca96f89be1c0346ca16f81bdfc0336c996f79bddc0326c916f71bdbc0316c8900002739bd96f630231b1d5bd76f5b022db1b5bd56f530229b195bd36f4b0225b175bd16f430221b155bcf6f3b021db135bcd6f330219b115bcb6f2b0215b0f5bc96f230211b0d5bc76f1b020db0b5bc56f130209b095bc36f0b0205b075bc16f030201b055bbf6efb,
0x70f9c3dc0626e1170f1c3bc0616e0970e9c39c0606e0170e1c37c05f6df970d9c35c05e6df170d1c33c05d6de970c9c31c05c6de170c1c2fc05b6dd970b9c2dc05a6dd170b1c2bc0596dc970a9c29c0586dc170a1c27c0576db97099c25c0566db17091c23c0556da97089c21c0546da17081c1fc0536d997079c1dc0526d917071c1bc0516d897069c19c0506d817061c17c04f6d797059c15c04e6d717051c13c04d6d697049c11c04c6d617041c0fc04b6d597039c0dc04a6d517031c0bc0496d497029c09c0486d417021c07c0476d397019c05c0466d317011c03c0456d297009c01c0446d217001bffc0436d19,
0x71f9c7dc0826f1171f1c7bc0816f0971e9c79c0806f0171e1c77c07f6ef971d9c75c07e6ef171d1c73c07d6ee971c9c71c07c6ee171c1c6fc07b6ed971b9c6dc07a6ed171b1c6bc0796ec971a9c69c0786ec171a1c67c0776eb97199c65c0766eb17191c63c0756ea97189c61c0746ea17181c5fc0736e997179c5dc0726e917171c5bc0716e897169c59c0706e817161c57c06f6e797159c55c06e6e717151c53c06d6e697149c51c06c6e617141c4fc06b6e597139c4dc06a6e517131c4bc0696e497129c49c0686e417121c47c0676e397119c45c0666e317111c43c0656e297109c41c0646e217101c3fc0636e19,
0x11dc075cbd72f30119c055cbb72eb0115c035cb972e30111c015cb772db010dbff5cb572d30109bfd5cb372cb0105bfb5cb172c30101bf95caf72bb00fdbf75cad72b300f9bf55cab72ab00f5bf35ca972a300f1bf15ca7729b00edbef5ca5729300e9bed5ca3728b00e5beb5ca1728300e1be95c9f727b00ddbe75c9d727300d9be55c9b726b00d5be35c99726300d1be15c97725b00cdbdf5c95725300c9bdd400009ea7249c91c08c6f617241c8fc08b6f597239c8dc08a6f517231c8bc0896f497229c89c0886f417221c87c0876f397219c85c0866f317211c83c0856f297209c81c0846f217201c7fc0836f19,
0x19dc475cfd73f30199c455cfb73eb0195c435cf973e30191c415cf773db018dc3f5cf573d30189c3d5cf373cb0185c3b5cf173c30181c395cef73bb017dc375ced73b30179c355ceb73ab0175c335ce973a30171c315ce7739b016dc2f5ce573930169c2d5ce3738b0165c2b5ce173830161c295cdf737b015dc275cdd73730159c255cdb736b0155c235cd973630151c215cd7735b014dc1f5cd573530149c1d5cd3734b0145c1b5cd173430141c195ccf733b013dc175ccd73330139c155ccb732b0135c135cc973230131c115cc7731b012dc0f5cc573130129c0d5cc3730b0125c0b5cc173030121c095cbf72fb,
0x21dc875d3d74f30219c855d3b74eb0215c835d3974e30211c815d3774db020dc7f5d3574d30209c7d5d3374cb0205c7b5d3174c30201c795d2f74bb01fdc775d2d74b301f9c755d2b74ab01f5c735d2974a301f1c715d27749b01edc6f5d25749301e9c6d5d23748b01e5c6b5d21748301e1c695d1f747b01ddc675d1d747301d9c655d1b746b01d5c635d19746301d1c615d17745b01cdc5f5d15745301c9c5d5d13744b01c5c5b5d11744301c1c595d0f743b01bdc575d0d743301b9c555d0b742b01b5c535d09742301b1c515d07741b01adc4f5d05741301a9c4d5d03740b01a5c4b5d01740301a1c495cff73fb,
0x75f9d7dc04c732175f1d7bc04b731975e9d79c04a731175e1d77c049730975d9d75c048730175d1d73c04772f975c9d71c04672f175c1d6fc04572e975b9d6dc04472e175b1d6bc04372d975a9d69c04272d175a1d67c04172c97599d65c04072c17591d63c03f72b97589d61c03e72b17581d5fc03d72a97579d5dc03c72a17571d5bc03b72997569d59c03a72917561d57c03972897559d55c03872817551d53c03772797549d51c03672717541d4fc03572697539d4dc03472617531d4bc033725900002819d4975230231c915d47751b022dc8f5d4575130229c8d5d43750b0225c8b5d4175030221c895d3f74fb,
0x76f9dbdc06c742176f1dbbc06b741976e9db9c06a741176e1db7c069740976d9db5c068740176d1db3c06773f976c9db1c06673f176c1dafc06573e976b9dadc06473e176b1dabc06373d976a9da9c06273d176a1da7c06173c97699da5c06073c17691da3c05f73b97689da1c05e73b17681d9fc05d73a97679d9dc05c73a17671d9bc05b73997669d99c05a73917661d97c05973897659d95c05873817651d93c05773797649d91c05673717641d8fc05573697639d8dc05473617631d8bc05373597629d89c05273517621d87c05173497619d85c05073417611d83c04f73397609d81c04e73317601d7fc04d7329,
0x77f9dfdc08c752177f1dfbc08b751977e9df9c08a751177e1df7c089750977d9df5c088750177d1df3c08774f977c9df1c08674f177c1defc08574e977b9dedc08474e177b1debc08374d977a9de9c08274d177a1de7c08174c97799de5c08074c17791de3c07f74b97789de1c07e74b17781ddfc07d74a97779dddc07c74a17771ddbc07b74997769dd9c07a74917761dd7c07974897759dd5c07874817751dd3c07774797749dd1c07674717741dcfc07574697739dcdc07474617731dcbc07374597729dc9c07274517721dc7c07174497719dc5c07074417711dc3c06f74397709dc1c06e74317701dbfc06d7429,
0x14dd8b5e3d78f30149d895e3b78eb0145d875e3978e30141d855e3778db013dd835e3578d30139d815e3378cb0135d7f5e3178c30131d7d5e2f78bb012dd7b5e2d78b30129d795e2b78ab0125d775e2978a30121d755e27789b011dd735e2578930119d715e23788b0115d6f5e2178830111d6d5e1f787b010dd6b5e1d78730109d695e1b786b0105d675e1978630101d655e17785b00fdd635e15785300f9d615e13784b00f5d5f5e11784300f1d5d5e0f783b00edd5b5e0d783300e9d595e0b782b00e5d575e09782300e1d555e07781b00ddd535e05781300d9d515e03780b00d5d4f5e01780300d1d4d40000a22,
0x1cddcb5e7d79f301c9dc95e7b79eb01c5dc75e7979e301c1dc55e7779db01bddc35e7579d301b9dc15e7379cb01b5dbf5e7179c301b1dbd5e6f79bb01addbb5e6d79b301a9db95e6b79ab01a5db75e6979a301a1db55e67799b019ddb35e6579930199db15e63798b0195daf5e6179830191dad5e5f797b018ddab5e5d79730189da95e5b796b0185da75e5979630181da55e57795b017dda35e5579530179da15e53794b0175d9f5e5179430171d9d5e4f793b016dd9b5e4d79330169d995e4b792b0165d975e4979230161d955e47791b015dd935e4579130159d915e43790b0155d8f5e4179030151d8d5e3f78fb,
0x7af9ebdc03a78317af1ebbc03978297ae9eb9c03878217ae1eb7c03778197ad9eb5c03678117ad1eb3c0357809000028f9eb17ac30231dfd5eaf7abb022ddfb5ead7ab30229df95eab7aab0225df75ea97aa30221df55ea77a9b021ddf35ea57a930219df15ea37a8b0215def5ea17a830211ded5e9f7a7b020ddeb5e9d7a730209de95e9b7a6b0205de75e997a630201de55e977a5b01fdde35e957a5301f9de15e937a4b01f5ddf5e917a4301f1ddd5e8f7a3b01edddb5e8d7a3301e9dd95e8b7a2b01e5dd75e897a2301e1dd55e877a1b01dddd35e857a1301d9dd15e837a0b01d5dcf5e817a0301d1dcd5e7f79fb,
0x7bf9efdc05a79317bf1efbc05979297be9ef9c05879217be1ef7c05779197bd9ef5c05679117bd1ef3c05579097bc9ef1c05479017bc1eefc05378f97bb9eedc05278f17bb1eebc05178e97ba9ee9c05078e17ba1ee7c04f78d97b99ee5c04e78d17b91ee3c04d78c97b89ee1c04c78c17b81edfc04b78b97b79eddc04a78b17b71edbc04978a97b69ed9c04878a17b61ed7c04778997b59ed5c04678917b51ed3c04578897b49ed1c04478817b41ecfc04378797b39ecdc04278717b31ecbc04178697b29ec9c04078617b21ec7c03f78597b19ec5c03e78517b11ec3c03d78497b09ec1c03c78417b01ebfc03b7839,
0x7cf9f3dc07a7a317cf1f3bc0797a297ce9f39c0787a217ce1f37c0777a197cd9f35c0767a117cd1f33c0757a097cc9f31c0747a017cc1f2fc07379f97cb9f2dc07279f17cb1f2bc07179e97ca9f29c07079e17ca1f27c06f79d97c99f25c06e79d17c91f23c06d79c97c89f21c06c79c17c81f1fc06b79b97c79f1dc06a79b17c71f1bc06979a97c69f19c06879a17c61f17c06779997c59f15c06679917c51f13c06579897c49f11c06479817c41f0fc06379797c39f0dc06279717c31f0bc06179697c29f09c06079617c21f07c05f79597c19f05c05e79517c11f03c05d79497c09f01c05c79417c01effc05b7939,
0x10decf5f7d7df30109ecd5f7b7deb0105ecb5f797de30101ec95f777ddb00fdec75f757dd300f9ec55f737dcb00f5ec35f717dc300f1ec15f6f7dbb00edebf5f6d7db300e9ebd5f6b7dab00e5ebb5f697da300e1eb95f677d9b00ddeb75f657d9300d9eb540000a5a7d89f61c08c7ac17d81f5fc08b7ab97d79f5dc08a7ab17d71f5bc0897aa97d69f59c0887aa17d61f57c0877a997d59f55c0867a917d51f53c0857a897d49f51c0847a817d41f4fc0837a797d39f4dc0827a717d31f4bc0817a697d29f49c0807a617d21f47c07f7a597d19f45c07e7a517d11f43c07d7a497d09f41c07c7a417d01f3fc07b7a39,
0x18df0f5fbd7ef30189f0d5fbb7eeb0185f0b5fb97ee30181f095fb77edb017df075fb57ed30179f055fb37ecb0175f035fb17ec30171f015faf7ebb016deff5fad7eb30169efd5fab7eab0165efb5fa97ea30161ef95fa77e9b015def75fa57e930159ef55fa37e8b0155ef35fa17e830151ef15f9f7e7b014deef5f9d7e730149eed5f9b7e6b0145eeb5f997e630141ee95f977e5b013dee75f957e530139ee55f937e4b0135ee35f917e430131ee15f8f7e3b012dedf5f8d7e330129edd5f8b7e2b0125edb5f897e230121ed95f877e1b011ded75f857e130119ed55f837e0b0115ed35f817e030111ed15f7f7dfb,
0x20df4f5ffd7ff30209f4d5ffb7feb0205f4b5ff97fe30201f495ff77fdb01fdf475ff57fd301f9f455ff37fcb01f5f435ff17fc301f1f415fef7fbb01edf3f5fed7fb301e9f3d5feb7fab01e5f3b5fe97fa301e1f395fe77f9b01ddf375fe57f9301d9f355fe37f8b01d5f335fe17f8301d1f315fdf7f7b01cdf2f5fdd7f7301c9f2d5fdb7f6b01c5f2b5fd97f6301c1f295fd77f5b01bdf275fd57f5301b9f255fd37f4b01b5f235fd17f4301b1f215fcf7f3b01adf1f5fcd7f3301a9f1d5fcb7f2b01a5f1b5fc97f2301a1f195fc77f1b019df175fc57f130199f155fc37f0b0195f135fc17f030191f115fbf7efb,
0x80fa03dc04c7e4180f203bc04b7e3980ea039c04a7e3180e2037c0497e2980da035c0487e2180d2033c0477e1980ca031c0467e1180c202fc0457e0980ba02dc0447e0180b202bc0437df980aa029c0427df180a2027c0417de9809a025c0407de18092023c03f7dd9808a021c03e7dd1808201fc03d7dc9807a01dc03c7dc1807201bc03b7db9806a019c03a7db18062017c0397da9805a015c0387da18052013c0377d99000029da01180430231f61600f803b022df5f600d80330229f5d600b802b0225f5b600980230221f596007801b021df57600580130219f556003800b0215f53600180030211f515fff7ffb,
0x81fa07dc06c7f4181f207bc06b7f3981ea079c06a7f3181e2077c0697f2981da075c0687f2181d2073c0677f1981ca071c0667f1181c206fc0657f0981ba06dc0647f0181b206bc0637ef981aa069c0627ef181a2067c0617ee9819a065c0607ee18192063c05f7ed9818a061c05e7ed1818205fc05d7ec9817a05dc05c7ec1817205bc05b7eb9816a059c05a7eb18162057c0597ea9815a055c0587ea18152053c0577e99814a051c0567e91814204fc0557e89813a04dc0547e81813204bc0537e79812a049c0527e718122047c0517e69811a045c0507e618112043c04f7e59810a041c04e7e51810203fc04d7e49,
0x82fa0bdc08c804182f20bbc08b803982ea0b9c08a803182e20b7c089802982da0b5c088802182d20b3c087801982ca0b1c086801182c20afc085800982ba0adc084800182b20abc0837ff982aa0a9c0827ff182a20a7c0817fe9829a0a5c0807fe182920a3c07f7fd9828a0a1c07e7fd1828209fc07d7fc9827a09dc07c7fc1827209bc07b7fb9826a099c07a7fb18262097c0797fa9825a095c0787fa18252093c0777f99824a091c0767f91824208fc0757f89823a08dc0747f81823208bc0737f79822a089c0727f718222087c0717f69821a085c0707f618212083c06f7f59820a081c06e7f51820207fc06d7f49,
0x15e05360fd83f3015a05160fb83eb015604f60f983e3015204d60f783db014e04b60f583d3014a04960f383cb014604760f183c3014204560ef83bb013e04360ed83b3013a04160eb83ab013603f60e983a3013203d60e7839b012e03b60e58393012a03960e3838b012603760e18383012203560df837b011e03360dd8373011a03160db836b011602f60d98363011202d60d7835b010e02b60d58353010a02960d3834b010602760d18343010202560cf833b00fe02360cd833300fa02160cb832b00f601f60c9832300f201d60c7831b00ee01b60c5831300ea01960c3830b00e601760c1830300e201540000a92,
0x1de093613d84f301da091613b84eb01d608f613984e301d208d613784db01ce08b613584d301ca089613384cb01c6087613184c301c2085612f84bb01be083612d84b301ba081612b84ab01b607f612984a301b207d6127849b01ae07b6125849301aa0796123848b01a60776121848301a2075611f847b019e073611d8473019a071611b846b019606f61198463019206d6117845b018e06b61158453018a0696113844b0186067611184430182065610f843b017e063610d8433017a061610b842b017605f61098423017205d6107841b016e05b61058413016a0596103840b016605761018403016205560ff83fb,
0x85fa17dc042835185f217bc041834985ea179c040834185e2177c03f833985da175c03e833185d2173c03d832985ca171c03c832185c216fc03b831985ba16dc03a831185b216bc039830900002aba16985a302320bd6167859b022e0bb61658593022a0b96163858b02260b76161858302220b5615f857b021e0b3615d8573021a0b1615b856b02160af6159856302120ad6157855b020e0ab61558553020a0a96153854b02060a76151854302020a5614f853b01fe0a3614d853301fa0a1614b852b01f609f6149852301f209d6147851b01ee09b6145851301ea0996143850b01e60976141850301e2095613f84fb,
0x86fa1bdc062845186f21bbc061844986ea1b9c060844186e21b7c05f843986da1b5c05e843186d21b3c05d842986ca1b1c05c842186c21afc05b841986ba1adc05a841186b21abc059840986aa1a9c058840186a21a7c05783f9869a1a5c05683f186921a3c05583e9868a1a1c05483e1868219fc05383d9867a19dc05283d1867219bc05183c9866a199c05083c18662197c04f83b9865a195c04e83b18652193c04d83a9864a191c04c83a1864218fc04b8399863a18dc04a8391863218bc0498389862a189c04883818622187c0478379861a185c04683718612183c0458369860a181c0448361860217fc0438359,
0x87fa1fdc082855187f21fbc081854987ea1f9c080854187e21f7c07f853987da1f5c07e853187d21f3c07d852987ca1f1c07c852187c21efc07b851987ba1edc07a851187b21ebc079850987aa1e9c078850187a21e7c07784f9879a1e5c07684f187921e3c07584e9878a1e1c07484e187821dfc07384d9877a1ddc07284d187721dbc07184c9876a1d9c07084c187621d7c06f84b9875a1d5c06e84b187521d3c06d84a9874a1d1c06c84a187421cfc06b8499873a1cdc06a849187321cbc0698489872a1c9c068848187221c7c0678479871a1c5c066847187121c3c0658469870a1c1c064846187021bfc0638459,
0x13e197623d88f3013a195623b88eb0136193623988e30132191623788db012e18f623588d3012a18d623388cb012618b623188c30122189622f88bb011e187622d88b3011a185622b88ab0116183622988a301121816227889b010e17f62258893010a17d6223888b010617b622188830102179621f887b00fe177621d887300fa175621b886b00f61736219886300f21716217885b00ee16f6215885300ea16d40000aca884a211c08c85a1884220fc08b8599883a20dc08a8591883220bc0898589882a209c08885818822207c0878579881a205c08685718812203c0858569880a201c084856188021ffc0838559,
0x1be1d7627d89f301ba1d5627b89eb01b61d3627989e301b21d1627789db01ae1cf627589d301aa1cd627389cb01a61cb627189c301a21c9626f89bb019e1c7626d89b3019a1c5626b89ab01961c3626989a301921c16267899b018e1bf62658993018a1bd6263898b01861bb6261898301821b9625f897b017e1b7625d8973017a1b5625b896b01761b36259896301721b16257895b016e1af62558953016a1ad6253894b01661ab6251894301621a9624f893b015e1a7624d8933015a1a5624b892b01561a36249892301521a16247891b014e19f62458913014a19d6243890b014619b624189030142199623f88fb,
0x8afa2bdc03c88618af22bbc03b885900002b9a2b98ae3023221162b78adb022e20f62b58ad3022a20d62b38acb022620b62b18ac3022220962af8abb021e20762ad8ab3021a20562ab8aab021620362a98aa3021220162a78a9b020e1ff62a58a93020a1fd62a38a8b02061fb62a18a8302021f9629f8a7b01fe1f7629d8a7301fa1f5629b8a6b01f61f362998a6301f21f162978a5b01ee1ef62958a5301ea1ed62938a4b01e61eb62918a4301e21e9628f8a3b01de1e7628d8a3301da1e5628b8a2b01d61e362898a2301d21e162878a1b01ce1df62858a1301ca1dd62838a0b01c61db62818a0301c21d9627f89fb,
0x8bfa2fdc05c89618bf22fbc05b89598bea2f9c05a89518be22f7c05989498bda2f5c05889418bd22f3c05789398bca2f1c05689318bc22efc05589298bba2edc05489218bb22ebc05389198baa2e9c05289118ba22e7c05189098b9a2e5c05089018b922e3c04f88f98b8a2e1c04e88f18b822dfc04d88e98b7a2ddc04c88e18b722dbc04b88d98b6a2d9c04a88d18b622d7c04988c98b5a2d5c04888c18b522d3c04788b98b4a2d1c04688b18b422cfc04588a98b3a2cdc04488a18b322cbc04388998b2a2c9c04288918b222c7c04188898b1a2c5c04088818b122c3c03f88798b0a2c1c03e88718b022bfc03d8869,
0x8cfa33dc07c8a618cf233bc07b8a598cea339c07a8a518ce2337c0798a498cda335c0788a418cd2333c0778a398cca331c0768a318cc232fc0758a298cba32dc0748a218cb232bc0738a198caa329c0728a118ca2327c0718a098c9a325c0708a018c92323c06f89f98c8a321c06e89f18c8231fc06d89e98c7a31dc06c89e18c7231bc06b89d98c6a319c06a89d18c62317c06989c98c5a315c06889c18c52313c06789b98c4a311c06689b18c4230fc06589a98c3a30dc06489a18c3230bc06389998c2a309c06289918c22307c06189898c1a305c06089818c12303c05f89798c0a301c05e89718c022ffc05d8969,
0x12e2db637d8df3012a2d9637b8deb01262d763798de301222d563778ddb011e2d363758dd3011a2d163738dcb01162cf63718dc301122cd636f8dbb010e2cb636d8db3010a2c9636b8dab01062c763698da301022c563678d9b00fe2c363658d9300fa2c163638d8b00f62bf63618d8300f22bd40000b028d7a35dc08c8ae18d7235bc08b8ad98d6a359c08a8ad18d62357c0898ac98d5a355c0888ac18d52353c0878ab98d4a351c0868ab18d4234fc0858aa98d3a34dc0848aa18d3234bc0838a998d2a349c0828a918d22347c0818a898d1a345c0808a818d12343c07f8a798d0a341c07e8a718d0233fc07d8a69,
0x1ae31b63bd8ef301aa31963bb8eeb01a631763b98ee301a231563b78edb019e31363b58ed3019a31163b38ecb019630f63b18ec3019230d63af8ebb018e30b63ad8eb3018a30963ab8eab018630763a98ea3018230563a78e9b017e30363a58e93017a30163a38e8b01762ff63a18e8301722fd639f8e7b016e2fb639d8e73016a2f9639b8e6b01662f763998e6301622f563978e5b015e2f363958e53015a2f163938e4b01562ef63918e4301522ed638f8e3b014e2eb638d8e33014a2e9638b8e2b01462e763898e2301422e563878e1b013e2e363858e13013a2e163838e0b01362df63818e0301322dd637f8dfb,
0x22e35b63fd8ff3022a35963fb8feb022635763f98fe3022235563f78fdb021e35363f58fd3021a35163f38fcb021634f63f18fc3021234d63ef8fbb020e34b63ed8fb3020a34963eb8fab020634763e98fa3020234563e78f9b01fe34363e58f9301fa34163e38f8b01f633f63e18f8301f233d63df8f7b01ee33b63dd8f7301ea33963db8f6b01e633763d98f6301e233563d78f5b01de33363d58f5301da33163d38f4b01d632f63d18f4301d232d63cf8f3b01ce32b63cd8f3301ca32963cb8f2b01c632763c98f2301c232563c78f1b01be32363c58f1301ba32163c38f0b01b631f63c18f0301b231d63bf8efb,
0x90fa43dc05a8e7190f243bc0598e6990ea439c0588e6190e2437c0578e5990da435c0568e5190d2433c0558e4990ca431c0548e4190c242fc0538e3990ba42dc0528e3190b242bc0518e2990aa429c0508e2190a2427c04f8e19909a425c04e8e119092423c04d8e09908a421c04c8e01908241fc04b8df9907a41dc04a8df1907241bc0498de9906a419c0488de19062417c0478dd9905a415c0468dd19052413c0458dc9904a411c0448dc1904240fc0438db9903a40dc0428db1903240bc0418da9902a409c0408da19022407c03f8d99901a405c03e8d919012403c03d8d8900002c7a4019003023235d63ff8ffb,
0x91fa47dc07a8f7191f247bc0798f6991ea479c0788f6191e2477c0778f5991da475c0768f5191d2473c0758f4991ca471c0748f4191c246fc0738f3991ba46dc0728f3191b246bc0718f2991aa469c0708f2191a2467c06f8f19919a465c06e8f119192463c06d8f09918a461c06c8f01918245fc06b8ef9917a45dc06a8ef1917245bc0698ee9916a459c0688ee19162457c0678ed9915a455c0668ed19152453c0658ec9914a451c0648ec1914244fc0638eb9913a44dc0628eb1913244bc0618ea9912a449c0608ea19122447c05f8e99911a445c05e8e919112443c05d8e89910a441c05c8e81910243fc05b8e79,
0x12e41f64bd92f3012a41d64bb92eb012641b64b992e3012241964b792db011e41764b592d3011a41564b392cb011641364b192c3011241164af92bb010e40f64ad92b3010a40d64ab92ab010640b64a992a3010240964a7929b00fe40764a5929300fa40540000b3a928a4a1c08c9001928249fc08b8ff9927a49dc08a8ff1927249bc0898fe9926a499c0888fe19262497c0878fd9925a495c0868fd19252493c0858fc9924a491c0848fc1924248fc0838fb9923a48dc0828fb1923248bc0818fa9922a489c0808fa19222487c07f8f99921a485c07e8f919212483c07d8f89920a481c07c8f81920247fc07b8f79,
0x1ae45f64fd93f301aa45d64fb93eb01a645b64f993e301a245964f793db019e45764f593d3019a45564f393cb019645364f193c3019245164ef93bb018e44f64ed93b3018a44d64eb93ab018644b64e993a3018244964e7939b017e44764e59393017a44564e3938b017644364e19383017244164df937b016e43f64dd9373016a43d64db936b016643b64d99363016243964d7935b015e43764d59353015a43564d3934b015643364d19343015243164cf933b014e42f64cd9333014a42d64cb932b014642b64c99323014242964c7931b013e42764c59313013a42564c3930b013642364c19303013242164bf92fb,
0x22e49f653d94f3022a49d653b94eb022649b653994e30222499653794db021e497653594d3021a495653394cb0216493653194c30212491652f94bb020e48f652d94b3020a48d652b94ab020648b652994a302024896527949b01fe4876525949301fa4856523948b01f64836521948301f2481651f947b01ee47f651d947301ea47d651b946b01e647b6519946301e24796517945b01de4776515945301da4756513944b01d64736511944301d2471650f943b01ce46f650d943301ca46d650b942b01c646b6509942301c24696507941b01be4676505941301ba4656503940b01b64636501940301b246164ff93fb,
0x95fa57dc05c938195f257bc05b937995ea579c05a937195e2577c059936995da575c058936195d2573c057935995ca571c056935195c256fc055934995ba56dc054934195b256bc053933995aa569c052933195a2567c0519329959a565c05093219592563c04f9319958a561c04e9311958255fc04d9309957a55dc04c9301957255bc04b92f9956a559c04a92f19562557c04992e9955a555c04892e19552553c04792d9954a551c04692d1954254fc04592c9953a54dc04492c1953254bc04392b9952a549c04292b19522547c04192a9951a545c04092a19512543c03f929900002d5a541950302324a1653f94fb,
0x96fa5bdc07c948196f25bbc07b947996ea5b9c07a947196e25b7c079946996da5b5c078946196d25b3c077945996ca5b1c076945196c25afc075944996ba5adc074944196b25abc073943996aa5a9c072943196a25a7c0719429969a5a5c070942196925a3c06f9419968a5a1c06e9411968259fc06d9409967a59dc06c9401967259bc06b93f9966a599c06a93f19662597c06993e9965a595c06893e19652593c06793d9964a591c06693d1964258fc06593c9963a58dc06493c1963258bc06393b9962a589c06293b19622587c06193a9961a585c06093a19612583c05f9399960a581c05e9391960257fc05d9389,
0x13e56365fd97f3013a56165fb97eb013655f65f997e3013255d65f797db012e55b65f597d3012a55965f397cb012655765f197c3012255565ef97bb011e55365ed97b3011a55165eb97ab011654f65e997a3011254d65e7979b010e54b65e59793010a54965e3978b010654765e19783010254540000b72977a5ddc08c950197725dbc08b94f9976a5d9c08a94f197625d7c08994e9975a5d5c08894e197525d3c08794d9974a5d1c08694d197425cfc08594c9973a5cdc08494c197325cbc08394b9972a5c9c08294b197225c7c08194a9971a5c5c08094a197125c3c07f9499970a5c1c07e949197025bfc07d9489,
0x1be5a3663d98f301ba5a1663b98eb01b659f663998e301b259d663798db01ae59b663598d301aa599663398cb01a6597663198c301a2595662f98bb019e593662d98b3019a591662b98ab019658f662998a3019258d6627989b018e58b66259893018a5896623988b0186587662198830182585661f987b017e583661d9873017a581661b986b017657f66199863017257d6617985b016e57b66159853016a5796613984b0166577661198430162575660f983b015e573660d9833015a571660b982b015656f66099823015256d6607981b014e56b66059813014a5696603980b014656766019803014256565ff97fb,
0x99fa67dc041978999f267bc040978100002e3a67999e302325dd667799db022e5db667599d3022a5d9667399cb02265d7667199c302225d5666f99bb021e5d3666d99b3021a5d1666b99ab02165cf666999a302125cd6667999b020e5cb66659993020a5c96663998b02065c76661998302025c5665f997b01fe5c3665d997301fa5c1665b996b01f65bf6659996301f25bd6657995b01ee5bb6655995301ea5b96653994b01e65b76651994301e25b5664f993b01de5b3664d993301da5b1664b992b01d65af6649992301d25ad6647991b01ce5ab6645991301ca5a96643990b01c65a76641990301c25a5663f98fb,
0x9afa6bdc06198899af26bbc06098819aea6b9c05f98799ae26b7c05e98719ada6b5c05d98699ad26b3c05c98619aca6b1c05b98599ac26afc05a98519aba6adc05998499ab26abc05898419aaa6a9c05798399aa26a7c05698319a9a6a5c05598299a926a3c05498219a8a6a1c05398199a8269fc05298119a7a69dc05198099a7269bc05098019a6a699c04f97f99a62697c04e97f19a5a695c04d97e99a52693c04c97e19a4a691c04b97d99a4268fc04a97d19a3a68dc04997c99a3268bc04897c19a2a689c04797b99a22687c04697b19a1a685c04597a99a12683c04497a19a0a681c04397999a0267fc0429791,
0x9bfa6fdc08199899bf26fbc08099819bea6f9c07f99799be26f7c07e99719bda6f5c07d99699bd26f3c07c99619bca6f1c07b99599bc26efc07a99519bba6edc07999499bb26ebc07899419baa6e9c07799399ba26e7c07699319b9a6e5c07599299b926e3c07499219b8a6e1c07399199b826dfc07299119b7a6ddc07199099b726dbc07099019b6a6d9c06f98f99b626d7c06e98f19b5a6d5c06d98e99b526d3c06c98e19b4a6d1c06b98d99b426cfc06a98d19b3a6cdc06998c99b326cbc06898c19b2a6c9c06798b99b226c7c06698b19b1a6c5c06598a99b126c3c06498a19b0a6c1c06398999b026bfc0629891,
0x1566a5673d9cf301526a3673b9ceb014e6a167399ce3014a69f67379cdb014669d67359cd3014269b67339ccb013e69967319cc3013a697672f9cbb0136695672d9cb30132693672b9cab012e69167299ca3012a68f67279c9b012668d67259c93012268b67239c8b011e68967219c83011a687671f9c7b0116685671d9c730112683671b9c6b010e68167199c63010a67f67179c5b010667d40000bb29c52713c08c99e19c4a711c08b99d99c4270fc08a99d19c3a70dc08999c99c3270bc08899c19c2a709c08799b99c22707c08699b19c1a705c08599a99c12703c08499a19c0a701c08399999c026ffc0829991,
0x1d66e5677d9df301d26e3677b9deb01ce6e167799de301ca6df67779ddb01c66dd67759dd301c26db67739dcb01be6d967719dc301ba6d7676f9dbb01b66d5676d9db301b26d3676b9dab01ae6d167699da301aa6cf67679d9b01a66cd67659d9301a26cb67639d8b019e6c967619d83019a6c7675f9d7b01966c5675d9d7301926c3675b9d6b018e6c167599d63018a6bf67579d5b01866bd67559d5301826bb67539d4b017e6b967519d43017a6b7674f9d3b01766b5674d9d3301726b3674b9d2b016e6b167499d23016a6af67479d1b01666ad67459d1301626ab67439d0b015e6a967419d03015a6a7673f9cfb,
0x9efa7bdc0489c919ef27bbc0479c899eea7b9c0469c819ee27b7c0459c799eda7b5c0449c719ed27b3c0439c699eca7b1c0429c619ec27afc0419c5900002f6a7ad9eb3023271367ab9eab022e71167a99ea3022a70f67a79e9b022670d67a59e93022270b67a39e8b021e70967a19e83021a707679f9e7b0216705679d9e730212703679b9e6b020e70167999e63020a6ff67979e5b02066fd67959e5302026fb67939e4b01fe6f967919e4301fa6f7678f9e3b01f66f5678d9e3301f26f3678b9e2b01ee6f167899e2301ea6ef67879e1b01e66ed67859e1301e26eb67839e0b01de6e967819e0301da6e7677f9dfb,
0x9ffa7fdc0689d919ff27fbc0679d899fea7f9c0669d819fe27f7c0659d799fda7f5c0649d719fd27f3c0639d699fca7f1c0629d619fc27efc0619d599fba7edc0609d519fb27ebc05f9d499faa7e9c05e9d419fa27e7c05d9d399f9a7e5c05c9d319f927e3c05b9d299f8a7e1c05a9d219f827dfc0599d199f7a7ddc0589d119f727dbc0579d099f6a7d9c0569d019f627d7c0559cf99f5a7d5c0549cf19f527d3c0539ce99f4a7d1c0529ce19f427cfc0519cd99f3a7cdc0509cd19f327cbc04f9cc99f2a7c9c04e9cc19f227c7c04d9cb99f1a7c5c04c9cb19f127c3c04b9ca99f0a7c1c04a9ca19f027bfc0499c99,
0xa0fa83dc0889e91a0f283bc0879e89a0ea839c0869e81a0e2837c0859e79a0da835c0849e71a0d2833c0839e69a0ca831c0829e61a0c282fc0819e59a0ba82dc0809e51a0b282bc07f9e49a0aa829c07e9e41a0a2827c07d9e39a09a825c07c9e31a092823c07b9e29a08a821c07a9e21a08281fc0799e19a07a81dc0789e11a07281bc0779e09a06a819c0769e01a062817c0759df9a05a815c0749df1a052813c0739de9a04a811c0729de1a04280fc0719dd9a03a80dc0709dd1a03280bc06f9dc9a02a809c06e9dc1a022807c06d9db9a01a805c06c9db1a012803c06b9da9a00a801c06a9da1a0027ffc0699d99,
0x1767e7687da1f301727e5687ba1eb016e7e36879a1e3016a7e16877a1db01667df6875a1d301627dd6873a1cb015e7db6871a1c3015a7d9686fa1bb01567d7686da1b301527d5686ba1ab014e7d36869a1a3014a7d16867a19b01467cf6865a19301427cd6863a18b013e7cb6861a183013a7c9685fa17b01367c7685da17301327c5685ba16b012e7c36859a163012a7c16857a15b01267bf6855a15301227bd6853a14b011e7bb6851a143011a7b9684fa13b01167b7684da13301127b5684ba12b010e7b36849a123010a7b140000c06a11a845c08c9eb1a112843c08b9ea9a10a841c08a9ea1a10283fc0899e99,
0x1f682768bda2f301f282568bba2eb01ee82368b9a2e301ea82168b7a2db01e681f68b5a2d301e281d68b3a2cb01de81b68b1a2c301da81968afa2bb01d681768ada2b301d281568aba2ab01ce81368a9a2a301ca81168a7a29b01c680f68a5a29301c280d68a3a28b01be80b68a1a28301ba809689fa27b01b6807689da27301b2805689ba26b01ae8036899a26301aa8016897a25b01a67ff6895a25301a27fd6893a24b019e7fb6891a243019a7f9688fa23b01967f7688da23301927f5688ba22b018e7f36889a223018a7f16887a21b01867ef6885a21301827ed6883a20b017e7eb6881a203017a7e9687fa1fb,
0xa3fa8fdc052a1a1a3f28fbc051a199a3ea8f9c050a191a3e28f7c04fa189a3da8f5c04ea181a3d28f3c04da179a3ca8f1c04ca171a3c28efc04ba169a3ba8edc04aa161a3b28ebc049a159a3aa8e9c048a151a3a28e7c047a149a39a8e5c046a141a3928e3c045a139a38a8e1c044a131a3828dfc043a129000030ca8dda373023284568dba36b022e84368d9a363022a84168d7a35b022683f68d5a353022283d68d3a34b021e83b68d1a343021a83968cfa33b021683768cda333021283568cba32b020e83368c9a323020a83168c7a31b020682f68c5a313020282d68c3a30b01fe82b68c1a30301fa82968bfa2fb,
0xa4fa93dc072a2a1a4f293bc071a299a4ea939c070a291a4e2937c06fa289a4da935c06ea281a4d2933c06da279a4ca931c06ca271a4c292fc06ba269a4ba92dc06aa261a4b292bc069a259a4aa929c068a251a4a2927c067a249a49a925c066a241a492923c065a239a48a921c064a231a48291fc063a229a47a91dc062a221a47291bc061a219a46a919c060a211a462917c05fa209a45a915c05ea201a452913c05da1f9a44a911c05ca1f1a44290fc05ba1e9a43a90dc05aa1e1a43290bc059a1d9a42a909c058a1d1a422907c057a1c9a41a905c056a1c1a412903c055a1b9a40a901c054a1b1a4028ffc053a1a9,
0x1268eb697da5f301228e9697ba5eb011e8e76979a5e3011a8e56977a5db01168e36975a5d301128e140000c5ea5ca971c08ca371a5c296fc08ba369a5ba96dc08aa361a5b296bc089a359a5aa969c088a351a5a2967c087a349a59a965c086a341a592963c085a339a58a961c084a331a58295fc083a329a57a95dc082a321a57295bc081a319a56a959c080a311a562957c07fa309a55a955c07ea301a552953c07da2f9a54a951c07ca2f1a54294fc07ba2e9a53a94dc07aa2e1a53294bc079a2d9a52a949c078a2d1a522947c077a2c9a51a945c076a2c1a512943c075a2b9a50a941c074a2b1a50293fc073a2a9,
0x1a692b69bda6f301a292969bba6eb019e92769b9a6e3019a92569b7a6db019692369b5a6d3019292169b3a6cb018e91f69b1a6c3018a91d69afa6bb018691b69ada6b3018291969aba6ab017e91769a9a6a3017a91569a7a69b017691369a5a693017291169a3a68b016e90f69a1a683016a90d699fa67b016690b699da6730162909699ba66b015e9076999a663015a9056997a65b01569036995a65301529016993a64b014e8ff6991a643014a8fd698fa63b01468fb698da63301428f9698ba62b013e8f76989a623013a8f56987a61b01368f36985a61301328f16983a60b012e8ef6981a603012a8ed697fa5fb,
0x22696b69fda7f3022296969fba7eb021e96769f9a7e3021a96569f7a7db021696369f5a7d3021296169f3a7cb020e95f69f1a7c3020a95d69efa7bb020695b69eda7b3020295969eba7ab01fe95769e9a7a301fa95569e7a79b01f695369e5a79301f295169e3a78b01ee94f69e1a78301ea94d69dfa77b01e694b69dda77301e294969dba76b01de94769d9a76301da94569d7a75b01d694369d5a75301d294169d3a74b01ce93f69d1a74301ca93d69cfa73b01c693b69cda73301c293969cba72b01be93769c9a72301ba93569c7a71b01b693369c5a71301b293169c3a70b01ae92f69c1a70301aa92d69bfa6fb,
0xa8faa3dc060a6b1a8f2a3bc05fa6a9a8eaa39c05ea6a1a8e2a37c05da699a8daa35c05ca691a8d2a33c05ba689a8caa31c05aa681a8c2a2fc059a679a8baa2dc058a671a8b2a2bc057a669a8aaa29c056a661a8a2a27c055a659a89aa25c054a651a892a23c053a649a88aa21c052a641a882a1fc051a639a87aa1dc050a631a872a1bc04fa629a86aa19c04ea621a862a17c04da619a85aa15c04ca611a852a13c04ba609a84aa11c04aa601a842a0fc049a5f9a83aa0dc048a5f1a832a0bc047a5e9a82aa09c046a5e1a822a07c045a5d90000322aa05a81302329716a03a80b022e96f6a01a803022a96d69ffa7fb,
0xa9faa7dc080a7b1a9f2a7bc07fa7a9a9eaa79c07ea7a1a9e2a77c07da799a9daa75c07ca791a9d2a73c07ba789a9caa71c07aa781a9c2a6fc079a779a9baa6dc078a771a9b2a6bc077a769a9aaa69c076a761a9a2a67c075a759a99aa65c074a751a992a63c073a749a98aa61c072a741a982a5fc071a739a97aa5dc070a731a972a5bc06fa729a96aa59c06ea721a962a57c06da719a95aa55c06ca711a952a53c06ba709a94aa51c06aa701a942a4fc069a6f9a93aa4dc068a6f1a932a4bc067a6e9a92aa49c066a6e1a922a47c065a6d9a91aa45c064a6d1a912a43c063a6c9a90aa41c062a6c1a902a3fc061a6b9,
0x162a2d6abdaaf3015ea2b6abbaaeb015aa296ab9aae30156a276ab7aadb0152a256ab5aad3014ea236ab3aacb014aa216ab1aac30146a1f6aafaabb0142a1d6aadaab3013ea1b6aabaaab013aa196aa9aaa30136a176aa7aa9b0132a156aa5aa93012ea136aa3aa8b012aa116aa1aa830126a0f6a9faa7b0122a0d6a9daa73011ea0b6a9baa6b011aa096a99aa630116a0740000cb6aa5aa95c08ca811aa52a93c08ba809aa4aa91c08aa801aa42a8fc089a7f9aa3aa8dc088a7f1aa32a8bc087a7e9aa2aa89c086a7e1aa22a87c085a7d9aa1aa85c084a7d1aa12a83c083a7c9aa0aa81c082a7c1aa02a7fc081a7b9,
0x1e2a6d6afdabf301dea6b6afbabeb01daa696af9abe301d6a676af7abdb01d2a656af5abd301cea636af3abcb01caa616af1abc301c6a5f6aefabbb01c2a5d6aedabb301bea5b6aebabab01baa596ae9aba301b6a576ae7ab9b01b2a556ae5ab9301aea536ae3ab8b01aaa516ae1ab8301a6a4f6adfab7b01a2a4d6addab73019ea4b6adbab6b019aa496ad9ab630196a476ad7ab5b0192a456ad5ab53018ea436ad3ab4b018aa416ad1ab430186a3f6acfab3b0182a3d6acdab33017ea3b6acbab2b017aa396ac9ab230176a376ac7ab1b0172a356ac5ab13016ea336ac3ab0b016aa316ac1ab030166a2f6abfaafb,
0xacfab3dc050aab9acf2b3bc04faab1aceab39c04eaaa9ace2b37c04daaa1acdab35c04caa99acd2b33c04baa91accab31c04aaa89acc2b2fc049aa81acbab2dc048aa79acb2b2bc047aa71acaab29c046aa69000033aab27ac9b0232a956b25ac93022ea936b23ac8b022aa916b21ac830226a8f6b1fac7b0222a8d6b1dac73021ea8b6b1bac6b021aa896b19ac630216a876b17ac5b0212a856b15ac53020ea836b13ac4b020aa816b11ac430206a7f6b0fac3b0202a7d6b0dac3301fea7b6b0bac2b01faa796b09ac2301f6a776b07ac1b01f2a756b05ac1301eea736b03ac0b01eaa716b01ac0301e6a6f6affabfb,
0xadfab7dc070abb9adf2b7bc06fabb1adeab79c06eaba9ade2b77c06daba1addab75c06cab99add2b73c06bab91adcab71c06aab89adc2b6fc069ab81adbab6dc068ab79adb2b6bc067ab71adaab69c066ab69ada2b67c065ab61ad9ab65c064ab59ad92b63c063ab51ad8ab61c062ab49ad82b5fc061ab41ad7ab5dc060ab39ad72b5bc05fab31ad6ab59c05eab29ad62b57c05dab21ad5ab55c05cab19ad52b53c05bab11ad4ab51c05aab09ad42b4fc059ab01ad3ab4dc058aaf9ad32b4bc057aaf1ad2ab49c056aae9ad22b47c055aae1ad1ab45c054aad9ad12b43c053aad1ad0ab41c052aac9ad02b3fc051aac1,
0x12ab316bbdaef30126b2f6bbbaeeb0122b2d6bb9aee3011eb2b40000d1eaedabb5c08cac99aed2bb3c08bac91aecabb1c08aac89aec2bafc089ac81aebabadc088ac79aeb2babc087ac71aeaaba9c086ac69aea2ba7c085ac61ae9aba5c084ac59ae92ba3c083ac51ae8aba1c082ac49ae82b9fc081ac41ae7ab9dc080ac39ae72b9bc07fac31ae6ab99c07eac29ae62b97c07dac21ae5ab95c07cac19ae52b93c07bac11ae4ab91c07aac09ae42b8fc079ac01ae3ab8dc078abf9ae32b8bc077abf1ae2ab89c076abe9ae22b87c075abe1ae1ab85c074abd9ae12b83c073abd1ae0ab81c072abc9ae02b7fc071abc1,
0x1aab716bfdaff301a6b6f6bfbafeb01a2b6d6bf9afe3019eb6b6bf7afdb019ab696bf5afd30196b676bf3afcb0192b656bf1afc3018eb636befafbb018ab616bedafb30186b5f6bebafab0182b5d6be9afa3017eb5b6be7af9b017ab596be5af930176b576be3af8b0172b556be1af83016eb536bdfaf7b016ab516bddaf730166b4f6bdbaf6b0162b4d6bd9af63015eb4b6bd7af5b015ab496bd5af530156b476bd3af4b0152b456bd1af43014eb436bcfaf3b014ab416bcdaf330146b3f6bcbaf2b0142b3d6bc9af23013eb3b6bc7af1b013ab396bc5af130136b376bc3af0b0132b356bc1af03012eb336bbfaefb,
0x22abb16c3db0f30226baf6c3bb0eb0222bad6c39b0e3021ebab6c37b0db021aba96c35b0d30216ba76c33b0cb0212ba56c31b0c3020eba36c2fb0bb020aba16c2db0b30206b9f6c2bb0ab0202b9d6c29b0a301feb9b6c27b09b01fab996c25b09301f6b976c23b08b01f2b956c21b08301eeb936c1fb07b01eab916c1db07301e6b8f6c1bb06b01e2b8d6c19b06301deb8b6c17b05b01dab896c15b05301d6b876c13b04b01d2b856c11b04301ceb836c0fb03b01cab816c0db03301c6b7f6c0bb02b01c2b7d6c09b02301beb7b6c07b01b01bab796c05b01301b6b776c03b00b01b2b756c01b00301aeb736bffaffb,
0xb1fac7dc064afc9b1f2c7bc063afc1b1eac79c062afb9b1e2c77c061afb1b1dac75c060afa9b1d2c73c05fafa1b1cac71c05eaf99b1c2c6fc05daf91b1bac6dc05caf89b1b2c6bc05baf81b1aac69c05aaf79b1a2c67c059af71b19ac65c058af69b192c63c057af61b18ac61c056af59b182c5fc055af51b17ac5dc054af49b172c5bc053af41b16ac59c052af39b162c57c051af31b15ac55c050af29b152c53c04faf21b14ac51c04eaf19b142c4fc04daf11b13ac4dc04caf09b132c4bc04baf01b12ac49c04aaef9b122c47c049aef1b11ac45c048aee90000354ac43b10b0232bb56c41b103022ebb36c3fb0fb,
0xb2facbdc084b0c9b2f2cbbc083b0c1b2eacb9c082b0b9b2e2cb7c081b0b1b2dacb5c080b0a9b2d2cb3c07fb0a1b2cacb1c07eb099b2c2cafc07db091b2bacadc07cb089b2b2cabc07bb081b2aaca9c07ab079b2a2ca7c079b071b29aca5c078b069b292ca3c077b061b28aca1c076b059b282c9fc075b051b27ac9dc074b049b272c9bc073b041b26ac99c072b039b262c97c071b031b25ac95c070b029b252c93c06fb021b24ac91c06eb019b242c8fc06db011b23ac8dc06cb009b232c8bc06bb001b22ac89c06aaff9b222c87c069aff1b21ac85c068afe9b212c83c067afe1b20ac81c066afd9b202c7fc065afd1,
0x182c756cfdb3f3017ec736cfbb3eb017ac716cf9b3e30176c6f6cf7b3db0172c6d6cf5b3d3016ec6b6cf3b3cb016ac696cf1b3c30166c676cefb3bb0162c656cedb3b3015ec636cebb3ab015ac616ce9b3a30156c5f6ce7b39b0152c5d6ce5b393014ec5b6ce3b38b014ac596ce1b3830146c576cdfb37b0142c556cddb373013ec536cdbb36b013ac516cd9b3630136c4f6cd7b35b0132c4d6cd5b353012ec4b6cd3b34b012ac496cd1b3430126c4740000d86b33accdc08cb109b332ccbc08bb101b32acc9c08ab0f9b322cc7c089b0f1b31acc5c088b0e9b312cc3c087b0e1b30acc1c086b0d9b302cbfc085b0d1,
0x202cb56d3db4f301fecb36d3bb4eb01facb16d39b4e301f6caf6d37b4db01f2cad6d35b4d301eecab6d33b4cb01eaca96d31b4c301e6ca76d2fb4bb01e2ca56d2db4b301deca36d2bb4ab01daca16d29b4a301d6c9f6d27b49b01d2c9d6d25b49301cec9b6d23b48b01cac996d21b48301c6c976d1fb47b01c2c956d1db47301bec936d1bb46b01bac916d19b46301b6c8f6d17b45b01b2c8d6d15b45301aec8b6d13b44b01aac896d11b44301a6c876d0fb43b01a2c856d0db433019ec836d0bb42b019ac816d09b4230196c7f6d07b41b0192c7d6d05b413018ec7b6d03b40b018ac796d01b4030186c776cffb3fb,
0xb5fad7dc05cb3d9b5f2d7bc05bb3d1b5ead79c05ab3c9b5e2d77c059b3c1b5dad75c058b3b9b5d2d73c057b3b1b5cad71c056b3a9b5c2d6fc055b3a1b5bad6dc054b399b5b2d6bc053b391b5aad69c052b389b5a2d67c051b381b59ad65c050b379b592d63c04fb371b58ad61c04eb369b582d5fc04db361b57ad5dc04cb359b572d5bc04bb351b56ad59c04ab3490126cd06d57b55b0232ccd6d55b553022eccb6d53b54b022acc96d51b5430226cc76d4fb53b0222cc56d4db533021ecc36d4bb52b021acc16d49b5230216cbf6d47b51b0212cbd6d45b513020ecbb6d43b50b020acb96d41b5030206cb76d3fb4fb,
0xb6fadbdc07cb4d9b6f2dbbc07bb4d1b6eadb9c07ab4c9b6e2db7c079b4c1b6dadb5c078b4b9b6d2db3c077b4b1b6cadb1c076b4a9b6c2dafc075b4a1b6badadc074b499b6b2dabc073b491b6aada9c072b489b6a2da7c071b481b69ada5c070b479b692da3c06fb471b68ada1c06eb469b682d9fc06db461b67ad9dc06cb459b672d9bc06bb451b66ad99c06ab449b662d97c069b441b65ad95c068b439b652d93c067b431b64ad91c066b429b642d8fc065b421b63ad8dc064b419b632d8bc063b411b62ad89c062b409b622d87c061b401b61ad85c060b3f9b612d83c05fb3f1b60ad81c05eb3e9b602d7fc05db3e1,
0x16ad796dfdb7f30166d776dfbb7eb0162d756df9b7e3015ed736df7b7db015ad716df5b7d30156d6f6df3b7cb0152d6d6df1b7c3014ed6b6defb7bb014ad696dedb7b30146d676debb7ab0142d656de9b7a3013ed636de7b79b013ad616de5b7930136d5f6de3b78b0132d5d6de1b783012ed5b404ab565b77adddc08cb559b772ddbc08bb551b76add9c08ab549b762dd7c089b541b75add5c088b539b752dd3c087b531b74add1c086b529b742dcfc085b521b73adcdc084b519b732dcbc083b511b72adc9c082b509b722dc7c081b501b71adc5c080b4f9b712dc3c07fb4f1b70adc1c07eb4e9b702dbfc07db4e1,
0x1eadb96e3db8f301e6db76e3bb8eb01e2db56e39b8e301dedb36e37b8db01dadb16e35b8d301d6daf6e33b8cb01d2dad6e31b8c301cedab6e2fb8bb01cada96e2db8b301c6da76e2bb8ab01c2da56e29b8a301beda36e27b89b01bada16e25b89301b6d9f6e23b88b01b2d9d6e21b88301aed9b6e1fb87b01aad996e1db87301a6d976e1bb86b01a2d956e19b863019ed936e17b85b019ad916e15b8530196d8f6e13b84b0192d8d6e11b843018ed8b6e0fb83b018ad896e0db8330186d876e0bb82b0182d856e09b823017ed836e07b81b017ad816e05b8130176d7f6e03b80b0172d7d6e01b803016ed7b6dffb7fb,
0xb9fae7dc058b7e9b9f2e7bc057b7e1b9eae79c056b7d9b9e2e77c055b7d1b9dae75c054b7c9b9d2e73c053b7c1b9cae71c052b7b9b9c2e6fc051b7b1b9bae6dc050b7a9b9b2e6bc04fb7a1b9aae69c04eb799b9a2e67c04db791b99ae65c04cb789012ede06e63b98b0232ddd6e61b983022eddb6e5fb97b022add96e5db9730226dd76e5bb96b0222dd56e59b963021edd36e57b95b021add16e55b9530216dcf6e53b94b0212dcd6e51b943020edcb6e4fb93b020adc96e4db9330206dc76e4bb92b0202dc56e49b92301fedc36e47b91b01fadc16e45b91301f6dbf6e43b90b01f2dbd6e41b90301eedbb6e3fb8fb,
0xbafaebdc078b8e9baf2ebbc077b8e1baeaeb9c076b8d9bae2eb7c075b8d1badaeb5c074b8c9bad2eb3c073b8c1bacaeb1c072b8b9bac2eafc071b8b1babaeadc070b8a9bab2eabc06fb8a1baaaea9c06eb899baa2ea7c06db891ba9aea5c06cb889ba92ea3c06bb881ba8aea1c06ab879ba82e9fc069b871ba7ae9dc068b869ba72e9bc067b861ba6ae99c066b859ba62e97c065b851ba5ae95c064b849ba52e93c063b841ba4ae91c062b839ba42e8fc061b831ba3ae8dc060b829ba32e8bc05fb821ba2ae89c05eb819ba22e87c05db811ba1ae85c05cb809ba12e83c05bb801ba0ae81c05ab7f9ba02e7fc059b7f1,
0x162e7d6efdbbf3015ee7b6efbbbeb015ae796ef9bbe30156e776ef7bbdb0152e756ef5bbd3014ee736ef3bbcb014ae716ef1bbc30146e6f6eefbbbb0142e6d6eedbbb3013ee6b6eebbbab013ae696ee9bba30136e67404cb995bb9aee5c08cb989bb92ee3c08bb981bb8aee1c08ab979bb82edfc089b971bb7aeddc088b969bb72edbc087b961bb6aed9c086b959bb62ed7c085b951bb5aed5c084b949bb52ed3c083b941bb4aed1c082b939bb42ecfc081b931bb3aecdc080b929bb32ecbc07fb921bb2aec9c07eb919bb22ec7c07db911bb1aec5c07cb909bb12ec3c07bb901bb0aec1c07ab8f9bb02ebfc079b8f1,
0x1e2ebd6f3dbcf301deebb6f3bbceb01daeb96f39bce301d6eb76f37bcdb01d2eb56f35bcd301ceeb36f33bccb01caeb16f31bcc301c6eaf6f2fbcbb01c2ead6f2dbcb301beeab6f2bbcab01baea96f29bca301b6ea76f27bc9b01b2ea56f25bc9301aeea36f23bc8b01aaea16f21bc8301a6e9f6f1fbc7b01a2e9d6f1dbc73019ee9b6f1bbc6b019ae996f19bc630196e976f17bc5b0192e956f15bc53018ee936f13bc4b018ae916f11bc430186e8f6f0fbc3b0182e8d6f0dbc33017ee8b6f0bbc2b017ae896f09bc230176e876f07bc1b0172e856f05bc13016ee836f03bc0b016ae816f01bc030166e7f6effbbfb,
0xbdfaf7dc058bbf9bdf2f7bc057bbf1bdeaf79c056bbe9bde2f77c055bbe1bddaf75c054bbd9bdd2f73c053bbd1bdcaf71c052bbc9bdc2f6fc051bbc1bdbaf6dc050bbb9bdb2f6bc04fbbb1bdaaf69c04ebba90136ee86f67bd9b0232ee56f65bd93022eee36f63bd8b022aee16f61bd830226edf6f5fbd7b0222edd6f5dbd73021eedb6f5bbd6b021aed96f59bd630216ed76f57bd5b0212ed56f55bd53020eed36f53bd4b020aed16f51bd430206ecf6f4fbd3b0202ecd6f4dbd3301feecb6f4bbd2b01faec96f49bd2301f6ec76f47bd1b01f2ec56f45bd1301eeec36f43bd0b01eaec16f41bd0301e6ebf6f3fbcfb,
0xbefafbdc078bcf9bef2fbbc077bcf1beeafb9c076bce9bee2fb7c075bce1bedafb5c074bcd9bed2fb3c073bcd1becafb1c072bcc9bec2fafc071bcc1bebafadc070bcb9beb2fabc06fbcb1beaafa9c06ebca9bea2fa7c06dbca1be9afa5c06cbc99be92fa3c06bbc91be8afa1c06abc89be82f9fc069bc81be7af9dc068bc79be72f9bc067bc71be6af99c066bc69be62f97c065bc61be5af95c064bc59be52f93c063bc51be4af91c062bc49be42f8fc061bc41be3af8dc060bc39be32f8bc05fbc31be2af89c05ebc29be22f87c05dbc21be1af85c05cbc19be12f83c05bbc11be0af81c05abc09be02f7fc059bc01,
0x16af816ffdbff30166f7f6ffbbfeb0162f7d6ff9bfe3015ef7b6ff7bfdb015af796ff5bfd30156f776ff3bfcb0152f756ff1bfc3014ef736fefbfbb014af716fedbfb30146f6f6febbfab0142f6d6fe9bfa3013ef6b404ebda5bf9afe5c08cbd99bf92fe3c08bbd91bf8afe1c08abd89bf82fdfc089bd81bf7afddc088bd79bf72fdbc087bd71bf6afd9c086bd69bf62fd7c085bd61bf5afd5c084bd59bf52fd3c083bd51bf4afd1c082bd49bf42fcfc081bd41bf3afcdc080bd39bf32fcbc07fbd31bf2afc9c07ebd29bf22fc7c07dbd21bf1afc5c07cbd19bf12fc3c07bbd11bf0afc1c07abd09bf02fbfc079bd01,
0x1eafc1703dc0f301e6fbf703bc0eb01e2fbd7039c0e301defbb7037c0db01dafb97035c0d301d6fb77033c0cb01d2fb57031c0c301cefb3702fc0bb01cafb1702dc0b301c6faf702bc0ab01c2fad7029c0a301befab7027c09b01bafa97025c09301b6fa77023c08b01b2fa57021c08301aefa3701fc07b01aafa1701dc07301a6f9f701bc06b01a2f9d7019c063019ef9b7017c05b019af997015c0530196f977013c04b0192f957011c043018ef93700fc03b018af91700dc0330186f8f700bc02b0182f8d7009c023017ef8b7007c01b017af897005c0130176f877003c00b0172f857001c003016ef836fffbffb,
0xc1fb07dc05cc009c1f307bc05bc001c1eb079c05abff9c1e3077c059bff1c1db075c058bfe9c1d3073c057bfe1c1cb071c056bfd9c1c306fc055bfd1c1bb06dc054bfc9c1b306bc053bfc1c1ab069c052bfb9c1a3067c051bfb1c19b065c050bfa9013efe87063c18b0232fe57061c183022efe3705fc17b022afe1705dc1730226fdf705bc16b0222fdd7059c163021efdb7057c15b021afd97055c1530216fd77053c14b0212fd57051c143020efd3704fc13b020afd1704dc1330206fcf704bc12b0202fcd7049c12301fefcb7047c11b01fafc97045c11301f6fc77043c10b01f2fc57041c10301eefc3703fc0fb,
0xc2fb0bdc07cc109c2f30bbc07bc101c2eb0b9c07ac0f9c2e30b7c079c0f1c2db0b5c078c0e9c2d30b3c077c0e1c2cb0b1c076c0d9c2c30afc075c0d1c2bb0adc074c0c9c2b30abc073c0c1c2ab0a9c072c0b9c2a30a7c071c0b1c29b0a5c070c0a9c2930a3c06fc0a1c28b0a1c06ec099c28309fc06dc091c27b09dc06cc089c27309bc06bc081c26b099c06ac079c263097c069c071c25b095c068c069c253093c067c061c24b091c066c059c24308fc065c051c23b08dc064c049c23308bc063c041c22b089c062c039c223087c061c031c21b085c060c029c213083c05fc021c20b081c05ec019c20307fc05dc011,
0x18308570fdc3f3017f08370fbc3eb017b08170f9c3e3017707f70f7c3db017307d70f5c3d3016f07b70f3c3cb016b07970f1c3c3016707770efc3bb016307570edc3b3015f07370ebc3ab015b07170e9c3a3015706f70e7c39b015306d70e5c393014f06b70e3c38b014b06970e1c38301470674050c195c37b0ddc08cc189c3730dbc08bc181c36b0d9c08ac179c3630d7c089c171c35b0d5c088c169c3530d3c087c161c34b0d1c086c159c3430cfc085c151c33b0cdc084c149c3330cbc083c141c32b0c9c082c139c3230c7c081c131c31b0c5c080c129c3130c3c07fc121c30b0c1c07ec119c3030bfc07dc111,
0x2030c5713dc4f301ff0c3713bc4eb01fb0c17139c4e301f70bf7137c4db01f30bd7135c4d301ef0bb7133c4cb01eb0b97131c4c301e70b7712fc4bb01e30b5712dc4b301df0b3712bc4ab01db0b17129c4a301d70af7127c49b01d30ad7125c49301cf0ab7123c48b01cb0a97121c48301c70a7711fc47b01c30a5711dc47301bf0a3711bc46b01bb0a17119c46301b709f7117c45b01b309d7115c45301af09b7113c44b01ab0997111c44301a7097710fc43b01a3095710dc433019f093710bc42b019b0917109c423019708f7107c41b019308d7105c413018f08b7103c40b018b0897101c403018708770ffc3fb,
0xc5fb17dc064c419c5f317bc063c411c5eb179c062c409c5e3177c061c401c5db175c060c3f9c5d3173c05fc3f1c5cb171c05ec3e9c5c316fc05dc3e1c5bb16dc05cc3d9c5b316bc05bc3d1c5ab169c05ac3c9c5a3167c059c3c1c59b165c058c3b9c593163c057c3b1c58b161c056c3a9c58315fc055c3a1c57b15dc054c399c57315bc053c391c56b159c052c38901470e07157c55b02330dd7155c553022f0db7153c54b022b0d97151c54302270d7714fc53b02230d5714dc533021f0d3714bc52b021b0d17149c52302170cf7147c51b02130cd7145c513020f0cb7143c50b020b0c97141c50302070c7713fc4fb,
0xc6fb1bdc084c519c6f31bbc083c511c6eb1b9c082c509c6e31b7c081c501c6db1b5c080c4f9c6d31b3c07fc4f1c6cb1b1c07ec4e9c6c31afc07dc4e1c6bb1adc07cc4d9c6b31abc07bc4d1c6ab1a9c07ac4c9c6a31a7c079c4c1c69b1a5c078c4b9c6931a3c077c4b1c68b1a1c076c4a9c68319fc075c4a1c67b19dc074c499c67319bc073c491c66b199c072c489c663197c071c481c65b195c070c479c653193c06fc471c64b191c06ec469c64318fc06dc461c63b18dc06cc459c63318bc06bc451c62b189c06ac449c623187c069c441c61b185c068c439c613183c067c431c60b181c066c429c60317fc065c421,
0x18b17971fdc7f3018717771fbc7eb018317571f9c7e3017f17371f7c7db017b17171f5c7d3017716f71f3c7cb017316d71f1c7c3016f16b71efc7bb016b16971edc7b3016716771ebc7ab016316571e9c7a3015f16371e7c79b015b16171e5c793015715f71e3c78b015315d71e1c783014f15b4052c565c77b1ddc08c0d85c7731dbc08b0d85c7671daf1d4c74f02231d871d7c75b015477c4054c7550000070008a0d85c74b1d1c0890d85c7406f7c0880d85c73b1cdc08cc559c7331cbc08bc551c72b1c9c08ac549c7231c7c089c541c71b1c5c088c539c7131c3c087c531c70b1c1c086c529c7031bfc085c521,
0x20b1b9723dc8f302071b7723bc8eb02031b57239c8e301ff1b37237c8db01fb1b17235c8d301f71af7233c8cb01f31ad7231c8c301ef1ab722fc8bb01eb1a9722dc8b301e71a7722bc8ab01e31a57229c8a301df1a37227c89b01db1a17225c89301d719f7223c88b01d319d7221c88301cf19b721fc87b01cb199721dc87301c7197721bc86b01c31957219c86301bf1937217c85b01bb1917215c85301b718f7213c84b01b318d7211c84301af18b720fc83b01ab189720dc83301a7187720bc82b01a31857209c823019f1837207c81b019b1817205c813019717f7203c80b019317d7201c803018f17b71ffc7fb,
0x32671bff02332647265c993023326072631bf7022f25e7261c983023325a725fc97b022f258725d1bef022b256725bc96b02331dd7259c963022f1db7257c95b022b1d372551be702271d17253c94b02331cd7251c943022f1cb724fc93b022b1c9724dc93302271c7724bc92b02231c57249c923021f1c37247c91b021b1c17245c91302171bf7243c90b02131bd7241c903020f1bb723fc8fb]

private def proposeRows : Array ℕ := Id.run do
  let mut memo : Array Band := #[]
  let mut out : Array ℕ := #[]
  let mut acc : ℕ := 0
  for i in [0:12905] do
    let code := ((instructionPages[i/64]?.getD 0) >>> (30*(i%64))) &&& 1073741823
    let tag := code &&& 3
    let a := (code >>> 2) &&& 16383
    let c := (code >>> 16) &&& 16383
    let b := match tag with
      | 0 => seed a
      | 1 => move weight (findBand memo a) c
      | 2 => flipAt total (findBand memo a)
      | _ => join (findBand memo a) (findBand memo c)
    memo := memo.push b
    let z := b.n + (b.k <<< 8) + (b.lo <<< 15) + (b.hi <<< 48) + (code <<< 84)
    acc := acc ||| (z <<< (120*(i%64)))
    if i%64=63 ∨ i+1=12905 then
      out := out.push acc
      acc := 0
  return out

private def candidatePages : List ℕ := eval% proposeRows.toList
private def smallPage0 : ℕ := eval% (candidatePages[0]?.getD 0)
private def smallPage1 : ℕ := eval% (candidatePages[1]?.getD 0)
private def smallPage2 : ℕ := eval% (candidatePages[2]?.getD 0)
private def smallPage3 : ℕ := eval% (candidatePages[3]?.getD 0)
private def smallPage4 : ℕ := eval% (candidatePages[4]?.getD 0)
private def smallPage5 : ℕ := eval% (candidatePages[5]?.getD 0)
private def smallPage6 : ℕ := eval% (candidatePages[6]?.getD 0)
private def smallPage7 : ℕ := eval% (candidatePages[7]?.getD 0)
private def smallPage8 : ℕ := eval% (candidatePages[8]?.getD 0)
private def smallPage9 : ℕ := eval% (candidatePages[9]?.getD 0)
private def smallPage10 : ℕ := eval% (candidatePages[10]?.getD 0)
private def smallPage11 : ℕ := eval% (candidatePages[11]?.getD 0)
private def smallPage12 : ℕ := eval% (candidatePages[12]?.getD 0)
private def smallPage13 : ℕ := eval% (candidatePages[13]?.getD 0)
private def smallPage14 : ℕ := eval% (candidatePages[14]?.getD 0)
private def smallPage15 : ℕ := eval% (candidatePages[15]?.getD 0)
private def smallPage16 : ℕ := eval% (candidatePages[16]?.getD 0)
private def smallPage17 : ℕ := eval% (candidatePages[17]?.getD 0)
private def smallPage18 : ℕ := eval% (candidatePages[18]?.getD 0)
private def smallPage19 : ℕ := eval% (candidatePages[19]?.getD 0)
private def smallPage20 : ℕ := eval% (candidatePages[20]?.getD 0)
private def smallPage21 : ℕ := eval% (candidatePages[21]?.getD 0)
private def smallPage22 : ℕ := eval% (candidatePages[22]?.getD 0)
private def smallPage23 : ℕ := eval% (candidatePages[23]?.getD 0)
private def smallPage24 : ℕ := eval% (candidatePages[24]?.getD 0)
private def smallPage25 : ℕ := eval% (candidatePages[25]?.getD 0)
private def smallPage26 : ℕ := eval% (candidatePages[26]?.getD 0)
private def smallPage27 : ℕ := eval% (candidatePages[27]?.getD 0)
private def smallPage28 : ℕ := eval% (candidatePages[28]?.getD 0)
private def smallPage29 : ℕ := eval% (candidatePages[29]?.getD 0)
private def smallPage30 : ℕ := eval% (candidatePages[30]?.getD 0)
private def smallPage31 : ℕ := eval% (candidatePages[31]?.getD 0)
private def smallPage32 : ℕ := eval% (candidatePages[32]?.getD 0)
private def smallPage33 : ℕ := eval% (candidatePages[33]?.getD 0)
private def smallPage34 : ℕ := eval% (candidatePages[34]?.getD 0)
private def smallPage35 : ℕ := eval% (candidatePages[35]?.getD 0)
private def smallPage36 : ℕ := eval% (candidatePages[36]?.getD 0)
private def smallPage37 : ℕ := eval% (candidatePages[37]?.getD 0)
private def smallPage38 : ℕ := eval% (candidatePages[38]?.getD 0)
private def smallPage39 : ℕ := eval% (candidatePages[39]?.getD 0)
private def smallPage40 : ℕ := eval% (candidatePages[40]?.getD 0)
private def smallPage41 : ℕ := eval% (candidatePages[41]?.getD 0)
private def smallPage42 : ℕ := eval% (candidatePages[42]?.getD 0)
private def smallPage43 : ℕ := eval% (candidatePages[43]?.getD 0)
private def smallPage44 : ℕ := eval% (candidatePages[44]?.getD 0)
private def smallPage45 : ℕ := eval% (candidatePages[45]?.getD 0)
private def smallPage46 : ℕ := eval% (candidatePages[46]?.getD 0)
private def smallPage47 : ℕ := eval% (candidatePages[47]?.getD 0)
private def smallPage48 : ℕ := eval% (candidatePages[48]?.getD 0)
private def smallPage49 : ℕ := eval% (candidatePages[49]?.getD 0)
private def smallPage50 : ℕ := eval% (candidatePages[50]?.getD 0)
private def smallPage51 : ℕ := eval% (candidatePages[51]?.getD 0)
private def smallPage52 : ℕ := eval% (candidatePages[52]?.getD 0)
private def smallPage53 : ℕ := eval% (candidatePages[53]?.getD 0)
private def smallPage54 : ℕ := eval% (candidatePages[54]?.getD 0)
private def smallPage55 : ℕ := eval% (candidatePages[55]?.getD 0)
private def smallPage56 : ℕ := eval% (candidatePages[56]?.getD 0)
private def smallPage57 : ℕ := eval% (candidatePages[57]?.getD 0)
private def smallPage58 : ℕ := eval% (candidatePages[58]?.getD 0)
private def smallPage59 : ℕ := eval% (candidatePages[59]?.getD 0)
private def smallPage60 : ℕ := eval% (candidatePages[60]?.getD 0)
private def smallPage61 : ℕ := eval% (candidatePages[61]?.getD 0)
private def smallPage62 : ℕ := eval% (candidatePages[62]?.getD 0)
private def smallPage63 : ℕ := eval% (candidatePages[63]?.getD 0)
private def smallPage64 : ℕ := eval% (candidatePages[64]?.getD 0)
private def smallPage65 : ℕ := eval% (candidatePages[65]?.getD 0)
private def smallPage66 : ℕ := eval% (candidatePages[66]?.getD 0)
private def smallPage67 : ℕ := eval% (candidatePages[67]?.getD 0)
private def smallPage68 : ℕ := eval% (candidatePages[68]?.getD 0)
private def smallPage69 : ℕ := eval% (candidatePages[69]?.getD 0)
private def smallPage70 : ℕ := eval% (candidatePages[70]?.getD 0)
private def smallPage71 : ℕ := eval% (candidatePages[71]?.getD 0)
private def smallPage72 : ℕ := eval% (candidatePages[72]?.getD 0)
private def smallPage73 : ℕ := eval% (candidatePages[73]?.getD 0)
private def smallPage74 : ℕ := eval% (candidatePages[74]?.getD 0)
private def smallPage75 : ℕ := eval% (candidatePages[75]?.getD 0)
private def smallPage76 : ℕ := eval% (candidatePages[76]?.getD 0)
private def smallPage77 : ℕ := eval% (candidatePages[77]?.getD 0)
private def smallPage78 : ℕ := eval% (candidatePages[78]?.getD 0)
private def smallPage79 : ℕ := eval% (candidatePages[79]?.getD 0)
private def smallPage80 : ℕ := eval% (candidatePages[80]?.getD 0)
private def smallPage81 : ℕ := eval% (candidatePages[81]?.getD 0)
private def smallPage82 : ℕ := eval% (candidatePages[82]?.getD 0)
private def smallPage83 : ℕ := eval% (candidatePages[83]?.getD 0)
private def smallPage84 : ℕ := eval% (candidatePages[84]?.getD 0)
private def smallPage85 : ℕ := eval% (candidatePages[85]?.getD 0)
private def smallPage86 : ℕ := eval% (candidatePages[86]?.getD 0)
private def smallPage87 : ℕ := eval% (candidatePages[87]?.getD 0)
private def smallPage88 : ℕ := eval% (candidatePages[88]?.getD 0)
private def smallPage89 : ℕ := eval% (candidatePages[89]?.getD 0)
private def smallPage90 : ℕ := eval% (candidatePages[90]?.getD 0)
private def smallPage91 : ℕ := eval% (candidatePages[91]?.getD 0)
private def smallPage92 : ℕ := eval% (candidatePages[92]?.getD 0)
private def smallPage93 : ℕ := eval% (candidatePages[93]?.getD 0)
private def smallPage94 : ℕ := eval% (candidatePages[94]?.getD 0)
private def smallPage95 : ℕ := eval% (candidatePages[95]?.getD 0)
private def smallPage96 : ℕ := eval% (candidatePages[96]?.getD 0)
private def smallPage97 : ℕ := eval% (candidatePages[97]?.getD 0)
private def smallPage98 : ℕ := eval% (candidatePages[98]?.getD 0)
private def smallPage99 : ℕ := eval% (candidatePages[99]?.getD 0)
private def smallPage100 : ℕ := eval% (candidatePages[100]?.getD 0)
private def smallPage101 : ℕ := eval% (candidatePages[101]?.getD 0)
private def smallPage102 : ℕ := eval% (candidatePages[102]?.getD 0)
private def smallPage103 : ℕ := eval% (candidatePages[103]?.getD 0)
private def smallPage104 : ℕ := eval% (candidatePages[104]?.getD 0)
private def smallPage105 : ℕ := eval% (candidatePages[105]?.getD 0)
private def smallPage106 : ℕ := eval% (candidatePages[106]?.getD 0)
private def smallPage107 : ℕ := eval% (candidatePages[107]?.getD 0)
private def smallPage108 : ℕ := eval% (candidatePages[108]?.getD 0)
private def smallPage109 : ℕ := eval% (candidatePages[109]?.getD 0)
private def smallPage110 : ℕ := eval% (candidatePages[110]?.getD 0)
private def smallPage111 : ℕ := eval% (candidatePages[111]?.getD 0)
private def smallPage112 : ℕ := eval% (candidatePages[112]?.getD 0)
private def smallPage113 : ℕ := eval% (candidatePages[113]?.getD 0)
private def smallPage114 : ℕ := eval% (candidatePages[114]?.getD 0)
private def smallPage115 : ℕ := eval% (candidatePages[115]?.getD 0)
private def smallPage116 : ℕ := eval% (candidatePages[116]?.getD 0)
private def smallPage117 : ℕ := eval% (candidatePages[117]?.getD 0)
private def smallPage118 : ℕ := eval% (candidatePages[118]?.getD 0)
private def smallPage119 : ℕ := eval% (candidatePages[119]?.getD 0)
private def smallPage120 : ℕ := eval% (candidatePages[120]?.getD 0)
private def smallPage121 : ℕ := eval% (candidatePages[121]?.getD 0)
private def smallPage122 : ℕ := eval% (candidatePages[122]?.getD 0)
private def smallPage123 : ℕ := eval% (candidatePages[123]?.getD 0)
private def smallPage124 : ℕ := eval% (candidatePages[124]?.getD 0)
private def smallPage125 : ℕ := eval% (candidatePages[125]?.getD 0)
private def smallPage126 : ℕ := eval% (candidatePages[126]?.getD 0)
private def smallPage127 : ℕ := eval% (candidatePages[127]?.getD 0)
private def smallPage128 : ℕ := eval% (candidatePages[128]?.getD 0)
private def smallPage129 : ℕ := eval% (candidatePages[129]?.getD 0)
private def smallPage130 : ℕ := eval% (candidatePages[130]?.getD 0)
private def smallPage131 : ℕ := eval% (candidatePages[131]?.getD 0)
private def smallPage132 : ℕ := eval% (candidatePages[132]?.getD 0)
private def smallPage133 : ℕ := eval% (candidatePages[133]?.getD 0)
private def smallPage134 : ℕ := eval% (candidatePages[134]?.getD 0)
private def smallPage135 : ℕ := eval% (candidatePages[135]?.getD 0)
private def smallPage136 : ℕ := eval% (candidatePages[136]?.getD 0)
private def smallPage137 : ℕ := eval% (candidatePages[137]?.getD 0)
private def smallPage138 : ℕ := eval% (candidatePages[138]?.getD 0)
private def smallPage139 : ℕ := eval% (candidatePages[139]?.getD 0)
private def smallPage140 : ℕ := eval% (candidatePages[140]?.getD 0)
private def smallPage141 : ℕ := eval% (candidatePages[141]?.getD 0)
private def smallPage142 : ℕ := eval% (candidatePages[142]?.getD 0)
private def smallPage143 : ℕ := eval% (candidatePages[143]?.getD 0)
private def smallPage144 : ℕ := eval% (candidatePages[144]?.getD 0)
private def smallPage145 : ℕ := eval% (candidatePages[145]?.getD 0)
private def smallPage146 : ℕ := eval% (candidatePages[146]?.getD 0)
private def smallPage147 : ℕ := eval% (candidatePages[147]?.getD 0)
private def smallPage148 : ℕ := eval% (candidatePages[148]?.getD 0)
private def smallPage149 : ℕ := eval% (candidatePages[149]?.getD 0)
private def smallPage150 : ℕ := eval% (candidatePages[150]?.getD 0)
private def smallPage151 : ℕ := eval% (candidatePages[151]?.getD 0)
private def smallPage152 : ℕ := eval% (candidatePages[152]?.getD 0)
private def smallPage153 : ℕ := eval% (candidatePages[153]?.getD 0)
private def smallPage154 : ℕ := eval% (candidatePages[154]?.getD 0)
private def smallPage155 : ℕ := eval% (candidatePages[155]?.getD 0)
private def smallPage156 : ℕ := eval% (candidatePages[156]?.getD 0)
private def smallPage157 : ℕ := eval% (candidatePages[157]?.getD 0)
private def smallPage158 : ℕ := eval% (candidatePages[158]?.getD 0)
private def smallPage159 : ℕ := eval% (candidatePages[159]?.getD 0)
private def smallPage160 : ℕ := eval% (candidatePages[160]?.getD 0)
private def smallPage161 : ℕ := eval% (candidatePages[161]?.getD 0)
private def smallPage162 : ℕ := eval% (candidatePages[162]?.getD 0)
private def smallPage163 : ℕ := eval% (candidatePages[163]?.getD 0)
private def smallPage164 : ℕ := eval% (candidatePages[164]?.getD 0)
private def smallPage165 : ℕ := eval% (candidatePages[165]?.getD 0)
private def smallPage166 : ℕ := eval% (candidatePages[166]?.getD 0)
private def smallPage167 : ℕ := eval% (candidatePages[167]?.getD 0)
private def smallPage168 : ℕ := eval% (candidatePages[168]?.getD 0)
private def smallPage169 : ℕ := eval% (candidatePages[169]?.getD 0)
private def smallPage170 : ℕ := eval% (candidatePages[170]?.getD 0)
private def smallPage171 : ℕ := eval% (candidatePages[171]?.getD 0)
private def smallPage172 : ℕ := eval% (candidatePages[172]?.getD 0)
private def smallPage173 : ℕ := eval% (candidatePages[173]?.getD 0)
private def smallPage174 : ℕ := eval% (candidatePages[174]?.getD 0)
private def smallPage175 : ℕ := eval% (candidatePages[175]?.getD 0)
private def smallPage176 : ℕ := eval% (candidatePages[176]?.getD 0)
private def smallPage177 : ℕ := eval% (candidatePages[177]?.getD 0)
private def smallPage178 : ℕ := eval% (candidatePages[178]?.getD 0)
private def smallPage179 : ℕ := eval% (candidatePages[179]?.getD 0)
private def smallPage180 : ℕ := eval% (candidatePages[180]?.getD 0)
private def smallPage181 : ℕ := eval% (candidatePages[181]?.getD 0)
private def smallPage182 : ℕ := eval% (candidatePages[182]?.getD 0)
private def smallPage183 : ℕ := eval% (candidatePages[183]?.getD 0)
private def smallPage184 : ℕ := eval% (candidatePages[184]?.getD 0)
private def smallPage185 : ℕ := eval% (candidatePages[185]?.getD 0)
private def smallPage186 : ℕ := eval% (candidatePages[186]?.getD 0)
private def smallPage187 : ℕ := eval% (candidatePages[187]?.getD 0)
private def smallPage188 : ℕ := eval% (candidatePages[188]?.getD 0)
private def smallPage189 : ℕ := eval% (candidatePages[189]?.getD 0)
private def smallPage190 : ℕ := eval% (candidatePages[190]?.getD 0)
private def smallPage191 : ℕ := eval% (candidatePages[191]?.getD 0)
private def smallPage192 : ℕ := eval% (candidatePages[192]?.getD 0)
private def smallPage193 : ℕ := eval% (candidatePages[193]?.getD 0)
private def smallPage194 : ℕ := eval% (candidatePages[194]?.getD 0)
private def smallPage195 : ℕ := eval% (candidatePages[195]?.getD 0)
private def smallPage196 : ℕ := eval% (candidatePages[196]?.getD 0)
private def smallPage197 : ℕ := eval% (candidatePages[197]?.getD 0)
private def smallPage198 : ℕ := eval% (candidatePages[198]?.getD 0)
private def smallPage199 : ℕ := eval% (candidatePages[199]?.getD 0)
private def smallPage200 : ℕ := eval% (candidatePages[200]?.getD 0)
private def smallPage201 : ℕ := eval% (candidatePages[201]?.getD 0)
private def compactPage (i : ℕ) := (if i < 101 then (if i < 50 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then smallPage0 else (if i < 2 then smallPage1 else smallPage2)) else (if i < 4 then smallPage3 else (if i < 5 then smallPage4 else smallPage5))) else (if i < 9 then (if i < 7 then smallPage6 else (if i < 8 then smallPage7 else smallPage8)) else (if i < 10 then smallPage9 else (if i < 11 then smallPage10 else smallPage11)))) else (if i < 18 then (if i < 15 then (if i < 13 then smallPage12 else (if i < 14 then smallPage13 else smallPage14)) else (if i < 16 then smallPage15 else (if i < 17 then smallPage16 else smallPage17))) else (if i < 21 then (if i < 19 then smallPage18 else (if i < 20 then smallPage19 else smallPage20)) else (if i < 23 then (if i < 22 then smallPage21 else smallPage22) else (if i < 24 then smallPage23 else smallPage24))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then smallPage25 else (if i < 27 then smallPage26 else smallPage27)) else (if i < 29 then smallPage28 else (if i < 30 then smallPage29 else smallPage30))) else (if i < 34 then (if i < 32 then smallPage31 else (if i < 33 then smallPage32 else smallPage33)) else (if i < 35 then smallPage34 else (if i < 36 then smallPage35 else smallPage36)))) else (if i < 43 then (if i < 40 then (if i < 38 then smallPage37 else (if i < 39 then smallPage38 else smallPage39)) else (if i < 41 then smallPage40 else (if i < 42 then smallPage41 else smallPage42))) else (if i < 46 then (if i < 44 then smallPage43 else (if i < 45 then smallPage44 else smallPage45)) else (if i < 48 then (if i < 47 then smallPage46 else smallPage47) else (if i < 49 then smallPage48 else smallPage49)))))) else (if i < 75 then (if i < 62 then (if i < 56 then (if i < 53 then (if i < 51 then smallPage50 else (if i < 52 then smallPage51 else smallPage52)) else (if i < 54 then smallPage53 else (if i < 55 then smallPage54 else smallPage55))) else (if i < 59 then (if i < 57 then smallPage56 else (if i < 58 then smallPage57 else smallPage58)) else (if i < 60 then smallPage59 else (if i < 61 then smallPage60 else smallPage61)))) else (if i < 68 then (if i < 65 then (if i < 63 then smallPage62 else (if i < 64 then smallPage63 else smallPage64)) else (if i < 66 then smallPage65 else (if i < 67 then smallPage66 else smallPage67))) else (if i < 71 then (if i < 69 then smallPage68 else (if i < 70 then smallPage69 else smallPage70)) else (if i < 73 then (if i < 72 then smallPage71 else smallPage72) else (if i < 74 then smallPage73 else smallPage74))))) else (if i < 88 then (if i < 81 then (if i < 78 then (if i < 76 then smallPage75 else (if i < 77 then smallPage76 else smallPage77)) else (if i < 79 then smallPage78 else (if i < 80 then smallPage79 else smallPage80))) else (if i < 84 then (if i < 82 then smallPage81 else (if i < 83 then smallPage82 else smallPage83)) else (if i < 86 then (if i < 85 then smallPage84 else smallPage85) else (if i < 87 then smallPage86 else smallPage87)))) else (if i < 94 then (if i < 91 then (if i < 89 then smallPage88 else (if i < 90 then smallPage89 else smallPage90)) else (if i < 92 then smallPage91 else (if i < 93 then smallPage92 else smallPage93))) else (if i < 97 then (if i < 95 then smallPage94 else (if i < 96 then smallPage95 else smallPage96)) else (if i < 99 then (if i < 98 then smallPage97 else smallPage98) else (if i < 100 then smallPage99 else smallPage100))))))) else (if i < 151 then (if i < 126 then (if i < 113 then (if i < 107 then (if i < 104 then (if i < 102 then smallPage101 else (if i < 103 then smallPage102 else smallPage103)) else (if i < 105 then smallPage104 else (if i < 106 then smallPage105 else smallPage106))) else (if i < 110 then (if i < 108 then smallPage107 else (if i < 109 then smallPage108 else smallPage109)) else (if i < 111 then smallPage110 else (if i < 112 then smallPage111 else smallPage112)))) else (if i < 119 then (if i < 116 then (if i < 114 then smallPage113 else (if i < 115 then smallPage114 else smallPage115)) else (if i < 117 then smallPage116 else (if i < 118 then smallPage117 else smallPage118))) else (if i < 122 then (if i < 120 then smallPage119 else (if i < 121 then smallPage120 else smallPage121)) else (if i < 124 then (if i < 123 then smallPage122 else smallPage123) else (if i < 125 then smallPage124 else smallPage125))))) else (if i < 138 then (if i < 132 then (if i < 129 then (if i < 127 then smallPage126 else (if i < 128 then smallPage127 else smallPage128)) else (if i < 130 then smallPage129 else (if i < 131 then smallPage130 else smallPage131))) else (if i < 135 then (if i < 133 then smallPage132 else (if i < 134 then smallPage133 else smallPage134)) else (if i < 136 then smallPage135 else (if i < 137 then smallPage136 else smallPage137)))) else (if i < 144 then (if i < 141 then (if i < 139 then smallPage138 else (if i < 140 then smallPage139 else smallPage140)) else (if i < 142 then smallPage141 else (if i < 143 then smallPage142 else smallPage143))) else (if i < 147 then (if i < 145 then smallPage144 else (if i < 146 then smallPage145 else smallPage146)) else (if i < 149 then (if i < 148 then smallPage147 else smallPage148) else (if i < 150 then smallPage149 else smallPage150)))))) else (if i < 176 then (if i < 163 then (if i < 157 then (if i < 154 then (if i < 152 then smallPage151 else (if i < 153 then smallPage152 else smallPage153)) else (if i < 155 then smallPage154 else (if i < 156 then smallPage155 else smallPage156))) else (if i < 160 then (if i < 158 then smallPage157 else (if i < 159 then smallPage158 else smallPage159)) else (if i < 161 then smallPage160 else (if i < 162 then smallPage161 else smallPage162)))) else (if i < 169 then (if i < 166 then (if i < 164 then smallPage163 else (if i < 165 then smallPage164 else smallPage165)) else (if i < 167 then smallPage166 else (if i < 168 then smallPage167 else smallPage168))) else (if i < 172 then (if i < 170 then smallPage169 else (if i < 171 then smallPage170 else smallPage171)) else (if i < 174 then (if i < 173 then smallPage172 else smallPage173) else (if i < 175 then smallPage174 else smallPage175))))) else (if i < 189 then (if i < 182 then (if i < 179 then (if i < 177 then smallPage176 else (if i < 178 then smallPage177 else smallPage178)) else (if i < 180 then smallPage179 else (if i < 181 then smallPage180 else smallPage181))) else (if i < 185 then (if i < 183 then smallPage182 else (if i < 184 then smallPage183 else smallPage184)) else (if i < 187 then (if i < 186 then smallPage185 else smallPage186) else (if i < 188 then smallPage187 else smallPage188)))) else (if i < 195 then (if i < 192 then (if i < 190 then smallPage189 else (if i < 191 then smallPage190 else smallPage191)) else (if i < 193 then smallPage192 else (if i < 194 then smallPage193 else smallPage194))) else (if i < 198 then (if i < 196 then smallPage195 else (if i < 197 then smallPage196 else smallPage197)) else (if i < 200 then (if i < 199 then smallPage198 else smallPage199) else (if i < 201 then smallPage200 else smallPage201))))))))

def entry (i : ℕ) : Entry := decode ((compactPage (i/64)) >>> (120*(i%64)))
def check := localCheck weight total seed entry 140
def block := pageCheck 12905 check

set_option maxRecDepth 10000 in
theorem totals_sound (n : ℕ) (hn : n ≤ 140) : total n=∑ j ∈ range n,weight j := by
  have step : ∀ i : Fin 140, total (i.val+1)=total i.val+weight i.val := by decide +kernel
  induction n with
  | zero => rw [Finset.sum_range_zero]; decide +kernel
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    exact step ⟨n,by omega⟩
end FourthQuotientCount.DAG.Audit.Data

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
def v12_12 := mixPlain 0 v11_11 (wt 11)
theorem h12_12 : CellOK wt 12 12 v12_12 := cell_step_plain wt 11 11 0 v11_11 (cell_empty wt 11 12) h11_11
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
def v13_12 := mixPlain v12_12 v12_11 (wt 12)
theorem h13_12 : CellOK wt 13 12 v13_12 := cell_step_plain wt 12 11 v12_12 v12_11 h12_12 h12_11
def v13_13 := mixPlain 0 v12_12 (wt 12)
theorem h13_13 : CellOK wt 13 13 v13_13 := cell_step_plain wt 12 12 0 v12_12 (cell_empty wt 12 13) h12_12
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
def v14_12 := mixPlain v13_12 v13_11 (wt 13)
theorem h14_12 : CellOK wt 14 12 v14_12 := cell_step_plain wt 13 11 v13_12 v13_11 h13_12 h13_11
def v14_13 := mixPlain v13_13 v13_12 (wt 13)
theorem h14_13 : CellOK wt 14 13 v14_13 := cell_step_plain wt 13 12 v13_13 v13_12 h13_13 h13_12
def v14_14 := mixPlain 0 v13_13 (wt 13)
theorem h14_14 : CellOK wt 14 14 v14_14 := cell_step_plain wt 13 13 0 v13_13 (cell_empty wt 13 14) h13_13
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
def v15_12 := mixPlain v14_12 v14_11 (wt 14)
theorem h15_12 : CellOK wt 15 12 v15_12 := cell_step_plain wt 14 11 v14_12 v14_11 h14_12 h14_11
def v15_13 := mixPlain v14_13 v14_12 (wt 14)
theorem h15_13 : CellOK wt 15 13 v15_13 := cell_step_plain wt 14 12 v14_13 v14_12 h14_13 h14_12
def v15_14 := mixPlain v14_14 v14_13 (wt 14)
theorem h15_14 : CellOK wt 15 14 v15_14 := cell_step_plain wt 14 13 v14_14 v14_13 h14_14 h14_13
def v15_15 := mixPlain 0 v14_14 (wt 14)
theorem h15_15 : CellOK wt 15 15 v15_15 := cell_step_plain wt 14 14 0 v14_14 (cell_empty wt 14 15) h14_14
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
def v16_12 := mixPlain v15_12 v15_11 (wt 15)
theorem h16_12 : CellOK wt 16 12 v16_12 := cell_step_plain wt 15 11 v15_12 v15_11 h15_12 h15_11
def v16_13 := mixPlain v15_13 v15_12 (wt 15)
theorem h16_13 : CellOK wt 16 13 v16_13 := cell_step_plain wt 15 12 v15_13 v15_12 h15_13 h15_12
def v16_14 := mixPlain v15_14 v15_13 (wt 15)
theorem h16_14 : CellOK wt 16 14 v16_14 := cell_step_plain wt 15 13 v15_14 v15_13 h15_14 h15_13
def v16_15 := mixPlain v15_15 v15_14 (wt 15)
theorem h16_15 : CellOK wt 16 15 v16_15 := cell_step_plain wt 15 14 v15_15 v15_14 h15_15 h15_14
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
def v17_12 := mixPlain v16_12 v16_11 (wt 16)
theorem h17_12 : CellOK wt 17 12 v17_12 := cell_step_plain wt 16 11 v16_12 v16_11 h16_12 h16_11
def v17_13 := mixPlain v16_13 v16_12 (wt 16)
theorem h17_13 : CellOK wt 17 13 v17_13 := cell_step_plain wt 16 12 v16_13 v16_12 h16_13 h16_12
def v17_14 := mixPlain v16_14 v16_13 (wt 16)
theorem h17_14 : CellOK wt 17 14 v17_14 := cell_step_plain wt 16 13 v16_14 v16_13 h16_14 h16_13
def v17_15 := mixPlain v16_15 v16_14 (wt 16)
theorem h17_15 : CellOK wt 17 15 v17_15 := cell_step_plain wt 16 14 v16_15 v16_14 h16_15 h16_14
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
def v18_12 := mixPlain v17_12 v17_11 (wt 17)
theorem h18_12 : CellOK wt 18 12 v18_12 := cell_step_plain wt 17 11 v17_12 v17_11 h17_12 h17_11
def v18_13 := mixPlain v17_13 v17_12 (wt 17)
theorem h18_13 : CellOK wt 18 13 v18_13 := cell_step_plain wt 17 12 v17_13 v17_12 h17_13 h17_12
def v18_14 := mixPlain v17_14 v17_13 (wt 17)
theorem h18_14 : CellOK wt 18 14 v18_14 := cell_step_plain wt 17 13 v17_14 v17_13 h17_14 h17_13
def v18_15 := mixPlain v17_15 v17_14 (wt 17)
theorem h18_15 : CellOK wt 18 15 v18_15 := cell_step_plain wt 17 14 v17_15 v17_14 h17_15 h17_14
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
def v19_12 := mixPlain v18_12 v18_11 (wt 18)
theorem h19_12 : CellOK wt 19 12 v19_12 := cell_step_plain wt 18 11 v18_12 v18_11 h18_12 h18_11
def v19_13 := mixPlain v18_13 v18_12 (wt 18)
theorem h19_13 : CellOK wt 19 13 v19_13 := cell_step_plain wt 18 12 v18_13 v18_12 h18_13 h18_12
def v19_14 := mixPlain v18_14 v18_13 (wt 18)
theorem h19_14 : CellOK wt 19 14 v19_14 := cell_step_plain wt 18 13 v18_14 v18_13 h18_14 h18_13
def v19_15 := mixPlain v18_15 v18_14 (wt 18)
theorem h19_15 : CellOK wt 19 15 v19_15 := cell_step_plain wt 18 14 v18_15 v18_14 h18_15 h18_14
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
def v20_12 := mixPlain v19_12 v19_11 (wt 19)
theorem h20_12 : CellOK wt 20 12 v20_12 := cell_step_plain wt 19 11 v19_12 v19_11 h19_12 h19_11
def v20_13 := mixPlain v19_13 v19_12 (wt 19)
theorem h20_13 : CellOK wt 20 13 v20_13 := cell_step_plain wt 19 12 v19_13 v19_12 h19_13 h19_12
def v20_14 := mixPlain v19_14 v19_13 (wt 19)
theorem h20_14 : CellOK wt 20 14 v20_14 := cell_step_plain wt 19 13 v19_14 v19_13 h19_14 h19_13
def v20_15 := mixPlain v19_15 v19_14 (wt 19)
theorem h20_15 : CellOK wt 20 15 v20_15 := cell_step_plain wt 19 14 v19_15 v19_14 h19_15 h19_14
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
def v21_12 := mixPlain v20_12 v20_11 (wt 20)
theorem h21_12 : CellOK wt 21 12 v21_12 := cell_step_plain wt 20 11 v20_12 v20_11 h20_12 h20_11
def v21_13 := mixPlain v20_13 v20_12 (wt 20)
theorem h21_13 : CellOK wt 21 13 v21_13 := cell_step_plain wt 20 12 v20_13 v20_12 h20_13 h20_12
def v21_14 := mixPlain v20_14 v20_13 (wt 20)
theorem h21_14 : CellOK wt 21 14 v21_14 := cell_step_plain wt 20 13 v20_14 v20_13 h20_14 h20_13
def v21_15 := mixPlain v20_15 v20_14 (wt 20)
theorem h21_15 : CellOK wt 21 15 v21_15 := cell_step_plain wt 20 14 v20_15 v20_14 h20_15 h20_14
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
def v22_12 := mixPlain v21_12 v21_11 (wt 21)
theorem h22_12 : CellOK wt 22 12 v22_12 := cell_step_plain wt 21 11 v21_12 v21_11 h21_12 h21_11
def v22_13 := mixPlain v21_13 v21_12 (wt 21)
theorem h22_13 : CellOK wt 22 13 v22_13 := cell_step_plain wt 21 12 v21_13 v21_12 h21_13 h21_12
def v22_14 := mixPlain v21_14 v21_13 (wt 21)
theorem h22_14 : CellOK wt 22 14 v22_14 := cell_step_plain wt 21 13 v21_14 v21_13 h21_14 h21_13
def v22_15 := mixPlain v21_15 v21_14 (wt 21)
theorem h22_15 : CellOK wt 22 15 v22_15 := cell_step_plain wt 21 14 v21_15 v21_14 h21_15 h21_14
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
def v23_12 : ℕ := eval% (mixPlain v22_12 v22_11 (wt 22))
theorem h23_12 : CellOK wt 23 12 v23_12 := by
  have checked : v23_12 = mixPlain v22_12 v22_11 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 11 v22_12 v22_11 h22_12 h22_11
def v23_13 : ℕ := eval% (mixPlain v22_13 v22_12 (wt 22))
theorem h23_13 : CellOK wt 23 13 v23_13 := by
  have checked : v23_13 = mixPlain v22_13 v22_12 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 12 v22_13 v22_12 h22_13 h22_12
def v23_14 : ℕ := eval% (mixPlain v22_14 v22_13 (wt 22))
theorem h23_14 : CellOK wt 23 14 v23_14 := by
  have checked : v23_14 = mixPlain v22_14 v22_13 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 13 v22_14 v22_13 h22_14 h22_13
def v23_15 : ℕ := eval% (mixPlain v22_15 v22_14 (wt 22))
theorem h23_15 : CellOK wt 23 15 v23_15 := by
  have checked : v23_15 = mixPlain v22_15 v22_14 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 14 v22_15 v22_14 h22_15 h22_14

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
def v24_12 := mixPlain v23_12 v23_11 (wt 23)
theorem h24_12 : CellOK wt 24 12 v24_12 := cell_step_plain wt 23 11 v23_12 v23_11 h23_12 h23_11
def v24_13 := mixPlain v23_13 v23_12 (wt 23)
theorem h24_13 : CellOK wt 24 13 v24_13 := cell_step_plain wt 23 12 v23_13 v23_12 h23_13 h23_12
def v24_14 := mixPlain v23_14 v23_13 (wt 23)
theorem h24_14 : CellOK wt 24 14 v24_14 := cell_step_plain wt 23 13 v23_14 v23_13 h23_14 h23_13
def v24_15 := mixPlain v23_15 v23_14 (wt 23)
theorem h24_15 : CellOK wt 24 15 v24_15 := cell_step_plain wt 23 14 v23_15 v23_14 h23_15 h23_14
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
def v25_12 := mixPlain v24_12 v24_11 (wt 24)
theorem h25_12 : CellOK wt 25 12 v25_12 := cell_step_plain wt 24 11 v24_12 v24_11 h24_12 h24_11
def v25_13 := mixPlain v24_13 v24_12 (wt 24)
theorem h25_13 : CellOK wt 25 13 v25_13 := cell_step_plain wt 24 12 v24_13 v24_12 h24_13 h24_12
def v25_14 := mixPlain v24_14 v24_13 (wt 24)
theorem h25_14 : CellOK wt 25 14 v25_14 := cell_step_plain wt 24 13 v24_14 v24_13 h24_14 h24_13
def v25_15 := mixPlain v24_15 v24_14 (wt 24)
theorem h25_15 : CellOK wt 25 15 v25_15 := cell_step_plain wt 24 14 v24_15 v24_14 h24_15 h24_14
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
def v26_12 := mixPlain v25_12 v25_11 (wt 25)
theorem h26_12 : CellOK wt 26 12 v26_12 := cell_step_plain wt 25 11 v25_12 v25_11 h25_12 h25_11
def v26_13 := mixPlain v25_13 v25_12 (wt 25)
theorem h26_13 : CellOK wt 26 13 v26_13 := cell_step_plain wt 25 12 v25_13 v25_12 h25_13 h25_12
def v26_14 := mixPlain v25_14 v25_13 (wt 25)
theorem h26_14 : CellOK wt 26 14 v26_14 := cell_step_plain wt 25 13 v25_14 v25_13 h25_14 h25_13
def v26_15 := mixPlain v25_15 v25_14 (wt 25)
theorem h26_15 : CellOK wt 26 15 v26_15 := cell_step_plain wt 25 14 v25_15 v25_14 h25_15 h25_14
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
def v27_12 := mixPlain v26_12 v26_11 (wt 26)
theorem h27_12 : CellOK wt 27 12 v27_12 := cell_step_plain wt 26 11 v26_12 v26_11 h26_12 h26_11
def v27_13 := mixPlain v26_13 v26_12 (wt 26)
theorem h27_13 : CellOK wt 27 13 v27_13 := cell_step_plain wt 26 12 v26_13 v26_12 h26_13 h26_12
def v27_14 := mixPlain v26_14 v26_13 (wt 26)
theorem h27_14 : CellOK wt 27 14 v27_14 := cell_step_plain wt 26 13 v26_14 v26_13 h26_14 h26_13
def v27_15 := mixPlain v26_15 v26_14 (wt 26)
theorem h27_15 : CellOK wt 27 15 v27_15 := cell_step_plain wt 26 14 v26_15 v26_14 h26_15 h26_14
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
def v28_12 := clip (mixPlain v27_12 v27_11 (wt 27)) 4648883
theorem h28_12 : CellOK wt 28 12 v28_12 := cell_cut (cell_step_plain wt 27 11 v27_12 v27_11 h27_12 h27_11) 4648883
def v28_13 := mixPlain v27_13 v27_12 (wt 27)
theorem h28_13 : CellOK wt 28 13 v28_13 := cell_step_plain wt 27 12 v27_13 v27_12 h27_13 h27_12
def v28_14 := mixPlain v27_14 v27_13 (wt 27)
theorem h28_14 : CellOK wt 28 14 v28_14 := cell_step_plain wt 27 13 v27_14 v27_13 h27_14 h27_13
def v28_15 := mixPlain v27_15 v27_14 (wt 27)
theorem h28_15 : CellOK wt 28 15 v28_15 := cell_step_plain wt 27 14 v27_15 v27_14 h27_15 h27_14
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
def v29_12 := clip (mixPlain v28_12 v28_11 (wt 28)) 4648883
theorem h29_12 : CellOK wt 29 12 v29_12 := cell_cut (cell_step_plain wt 28 11 v28_12 v28_11 h28_12 h28_11) 4648883
def v29_13 := clip (mixPlain v28_13 v28_12 (wt 28)) 5189445
theorem h29_13 : CellOK wt 29 13 v29_13 := cell_cut (cell_step_plain wt 28 12 v28_13 v28_12 h28_13 h28_12) 5189445
def v29_14 := clip (mixPlain v28_14 v28_13 (wt 28)) 5739714
theorem h29_14 : CellOK wt 29 14 v29_14 := cell_cut (cell_step_plain wt 28 13 v28_14 v28_13 h28_14 h28_13) 5739714
def v29_15 := clip (mixPlain v28_15 v28_14 (wt 28)) 5977393
theorem h29_15 : CellOK wt 29 15 v29_15 := cell_cut (cell_step_plain wt 28 14 v28_15 v28_14 h28_15 h28_14) 5977393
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_9_2724137 : Good wt ⟨30,9,2724137,2724994⟩ := cell_band h30_9 (by decide +kernel)
def v30_10 : ℕ := eval% (mixPlain v29_10 v29_9 (wt 29))
theorem h30_10 : CellOK wt 30 10 v30_10 := by
  have checked : v30_10 = mixPlain v29_10 v29_9 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 9 v29_10 v29_9 h29_10 h29_9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1525846 : Good wt ⟨30,10,1525846,1530917⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1691430 : Good wt ⟨30,10,1691430,1704142⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1880990 : Good wt ⟨30,10,1880990,1894420⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1894422 : Good wt ⟨30,10,1894422,1912503⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1927091 : Good wt ⟨30,10,1927091,1947385⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1967521 : Good wt ⟨30,10,1967521,2020662⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2020664 : Good wt ⟨30,10,2020664,2052045⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2052047 : Good wt ⟨30,10,2052047,2084574⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2094317 : Good wt ⟨30,10,2094317,2138576⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2138578 : Good wt ⟨30,10,2138578,2164980⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2164982 : Good wt ⟨30,10,2164982,2176702⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2176704 : Good wt ⟨30,10,2176704,2219371⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2219373 : Good wt ⟨30,10,2219373,2248735⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2269216 : Good wt ⟨30,10,2269216,2333252⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2349110 : Good wt ⟨30,10,2349110,2371237⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2371239 : Good wt ⟨30,10,2371239,2402304⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2402306 : Good wt ⟨30,10,2402306,2442279⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2442281 : Good wt ⟨30,10,2442281,2481776⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2485116 : Good wt ⟨30,10,2485116,2635030⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2635032 : Good wt ⟨30,10,2635032,2664954⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2666064 : Good wt ⟨30,10,2666064,2682845⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2682847 : Good wt ⟨30,10,2682847,2701421⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2701423 : Good wt ⟨30,10,2701423,2720703⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2720705 : Good wt ⟨30,10,2720705,2728434⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2728436 : Good wt ⟨30,10,2728436,2763808⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2763810 : Good wt ⟨30,10,2763810,2771596⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2771598 : Good wt ⟨30,10,2771598,2784725⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2795515 : Good wt ⟨30,10,2795515,2875611⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2877237 : Good wt ⟨30,10,2877237,2913659⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2913661 : Good wt ⟨30,10,2913661,2933773⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2936697 : Good wt ⟨30,10,2936697,2941869⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2965726 : Good wt ⟨30,10,2965726,2998640⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2998642 : Good wt ⟨30,10,2998642,3018126⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3018128 : Good wt ⟨30,10,3018128,3030294⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3030296 : Good wt ⟨30,10,3030296,3053669⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3053996 : Good wt ⟨30,10,3053996,3078142⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3078144 : Good wt ⟨30,10,3078144,3103268⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3103270 : Good wt ⟨30,10,3103270,3121442⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3121444 : Good wt ⟨30,10,3121444,3144396⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3219903 : Good wt ⟨30,10,3219903,3227443⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3262696 : Good wt ⟨30,10,3262696,3270942⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3278856 : Good wt ⟨30,10,3278856,3291491⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3369916 : Good wt ⟨30,10,3369916,3380558⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3548241 : Good wt ⟨30,10,3548241,3552114⟩ := cell_band h30_10 (by decide +kernel)
def v30_11 : ℕ := eval% (mixPlain v29_11 v29_10 (wt 29))
theorem h30_11 : CellOK wt 30 11 v30_11 := by
  have checked : v30_11 = mixPlain v29_11 v29_10 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 10 v29_11 v29_10 h29_11 h29_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_1796974 : Good wt ⟨30,11,1796974,3854249⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_3854251 : Good wt ⟨30,11,3854251,4126480⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4188519 : Good wt ⟨30,11,4188519,4194488⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4215495 : Good wt ⟨30,11,4215495,4225723⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4235849 : Good wt ⟨30,11,4235849,4239410⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4250943 : Good wt ⟨30,11,4250943,4266855⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4270146 : Good wt ⟨30,11,4270146,4277463⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4278479 : Good wt ⟨30,11,4278479,4285016⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4318923 : Good wt ⟨30,11,4318923,4321069⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4321071 : Good wt ⟨30,11,4321071,4328219⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4431561 : Good wt ⟨30,11,4431561,4433538⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4467095 : Good wt ⟨30,11,4467095,4470107⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4487494 : Good wt ⟨30,11,4487494,4489731⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4489733 : Good wt ⟨30,11,4489733,4492842⟩ := cell_band h30_11 (by decide +kernel)
def v30_12 : ℕ := eval% (clip (mixPlain v29_12 v29_11 (wt 29)) 4648883)
theorem h30_12 : CellOK wt 30 12 v30_12 := by
  have checked : v30_12 = clip (mixPlain v29_12 v29_11 (wt 29)) 4648883 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 11 v29_12 v29_11 h29_12 h29_11) 4648883
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_12_1664574 : Good wt ⟨30,12,1664574,4648883⟩ := cell_band h30_12 (by decide +kernel)
def v30_13 : ℕ := eval% (clip (mixPlain v29_13 v29_12 (wt 29)) 5189445)
theorem h30_13 : CellOK wt 30 13 v30_13 := by
  have checked : v30_13 = clip (mixPlain v29_13 v29_12 (wt 29)) 5189445 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 12 v29_13 v29_12 h29_13 h29_12) 5189445
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_13_1625470 : Good wt ⟨30,13,1625470,5189445⟩ := cell_band h30_13 (by decide +kernel)
def v30_14 : ℕ := eval% (clip (mixPlain v29_14 v29_13 (wt 29)) 5739714)
theorem h30_14 : CellOK wt 30 14 v30_14 := by
  have checked : v30_14 = clip (mixPlain v29_14 v29_13 (wt 29)) 5739714 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 13 v29_14 v29_13 h29_14 h29_13) 5739714
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_14_1737921 : Good wt ⟨30,14,1737921,5739714⟩ := cell_band h30_14 (by decide +kernel)
def v30_15 : ℕ := eval% (clip (mixPlain v29_15 v29_14 (wt 29)) 5977393)
theorem h30_15 : CellOK wt 30 15 v30_15 := by
  have checked : v30_15 = clip (mixPlain v29_15 v29_14 (wt 29)) 5977393 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 14 v29_15 v29_14 h29_15 h29_14) 5977393
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_15_2020438 : Good wt ⟨30,15,2020438,5977393⟩ := cell_band h30_15 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_43_11_1796974 : Good wt ⟨43,11,1796974,30358099⟩ := cell_band h43_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_44_11_1796974 : Good wt ⟨44,11,1796974,34583004⟩ := cell_band h44_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_45_11_1796974 : Good wt ⟨45,11,1796974,39810330⟩ := cell_band h45_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_46_11_1796974 : Good wt ⟨46,11,1796974,44440981⟩ := cell_band h46_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_47_11_1796974 : Good wt ⟨47,11,1796974,50498699⟩ := cell_band h47_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_48_11_1796974 : Good wt ⟨48,11,1796974,56131326⟩ := cell_band h48_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_49_11_1796974 : Good wt ⟨49,11,1796974,61674023⟩ := cell_band h49_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_50_11_1796974 : Good wt ⟨50,11,1796974,68253019⟩ := cell_band h50_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_52_11_1796974 : Good wt ⟨52,11,1796974,82183027⟩ := cell_band h52_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_53_11_1796974 : Good wt ⟨53,11,1796974,93053469⟩ := cell_band h53_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_54_11_1796974 : Good wt ⟨54,11,1796974,101673064⟩ := cell_band h54_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_55_11_1796974 : Good wt ⟨55,11,1796974,111416070⟩ := cell_band h55_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_56_11_1796974 : Good wt ⟨56,11,1796974,120291651⟩ := cell_band h56_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_57_11_1796974 : Good wt ⟨57,11,1796974,132000894⟩ := cell_band h57_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_58_11_1796974 : Good wt ⟨58,11,1796974,142523112⟩ := cell_band h58_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_59_11_1796974 : Good wt ⟨59,11,1796974,153957533⟩ := cell_band h59_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_60_11_1796974 : Good wt ⟨60,11,1796974,171888318⟩ := cell_band h60_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_61_11_1796974 : Good wt ⟨61,11,1796974,186235927⟩ := cell_band h61_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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
def v65_10 := clip (mixPlain v64_10 v64_9 (wt 64)) 220000000
theorem h65_10 : CellOK wt 65 10 v65_10 := cell_cut (cell_step_plain wt 64 9 v64_10 v64_9 h64_10 h64_9) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_65_10_2094317 : Good wt ⟨65,10,2094317,220000000⟩ := cell_band h65_10 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v70_5 : ℕ := eval% (clip (mixPlain v69_5 0 (wt 69)) 37129867)
theorem h70_5 : CellOK wt 70 5 v70_5 := by
  have checked : v70_5 = clip (mixPlain v69_5 0 (wt 69)) 37129867 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 4 v69_5 0 h69_5 (cell_empty wt 69 4)) 37129867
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

end FourthQuotientCount.DAG.Audit.Data.Central

namespace OMA.FourthBoundary

open Finset

abbrev w (p : ℕ) := p ^ 4 / 240

def Hits (P : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, w p) = q

/-- A row stores the attainable sums from `origin` onwards, one bit per quotient. -/
structure Row where
  origin : ℕ
  bits : ℕ
deriving Repr

def mask (len : ℕ) : ℕ := (1 <<< len) - 1

private theorem bit_mask (len i : ℕ) : (mask len).testBit i = decide (i < len) := by
  simpa [mask, Nat.shiftLeft_eq] using (Nat.testBit_two_pow_sub_one len i)

def cut (v len : ℕ) : ℕ := v &&& mask len

private theorem bit_cut {v len i : ℕ} (h : (cut v len).testBit i = true) :
    v.testBit i = true ∧ i < len := by
  simpa [cut, Nat.testBit_and, bit_mask] using h

/-- Align a row shifted by an additional weight with a new finite output window. -/
def align (src : Row) (delta dst len : ℕ) : ℕ :=
  let a := src.origin + delta
  if dst ≤ a then
    let d := a - dst
    if len ≤ d then 0
    else (cut src.bits (len-d)) <<< d
  else cut (src.bits >>> (dst-a)) len

theorem bit_align {r : Row} {delta dst len i : ℕ}
    (h : (align r delta dst len).testBit i = true) :
    ∃ j, r.bits.testBit j = true ∧ dst+i = r.origin+delta+j := by
  unfold align at h
  dsimp only at h
  split at h
  next H =>
    split at h
    · simp at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle := of_decide_eq_true h.1
      exact ⟨_,(bit_cut h.2).1,by omega⟩
  next H =>
    obtain ⟨hb,_⟩ := bit_cut h
    rw [Nat.testBit_shiftRight] at hb
    exact ⟨_,hb,by omega⟩

def Good (P : Finset ℕ) (k : ℕ) (r : Row) : Prop :=
  ∀ i, r.bits.testBit i = true → Hits P k (r.origin+i)

private theorem hits_weaken {P Q : Finset ℕ} {k q : ℕ} (h : Hits P k q) (sub : P ⊆ Q) :
    Hits Q k q := by
  obtain ⟨s,hs,hk,hq⟩ := h
  exact ⟨s,hs.trans sub,hk,hq⟩

private theorem hits_add {P : Finset ℕ} {k q p : ℕ} (h : Hits P k q) (fresh : p ∉ P) :
    Hits (insert p P) (k+1) (w p+q) := by
  obtain ⟨s,hs,hk,hq⟩ := h
  have hn : p ∉ s := fun hp => fresh (hs hp)
  refine ⟨insert p s,insert_subset_insert p hs,?_,?_⟩
  · rw [card_insert_of_notMem hn,hk]
  · rw [sum_insert hn,hq]

def zeroRow : Row := ⟨0,0⟩
def unitRow : Row := ⟨0,1⟩

private theorem good_zero (P : Finset ℕ) (k : ℕ) (o : ℕ) : Good P k ⟨o,0⟩ := by
  intro i h
  simp at h

private theorem good_unit : Good ∅ 0 unitRow := by
  intro i h
  have hi : i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  subst i
  exact ⟨∅,by simp,by simp,by simp [unitRow]⟩

def merge (p k o len : ℕ) (old : ℕ → Row) : Row :=
  if len = 0 then ⟨o,0⟩ else
  ⟨o,align (old k) 0 o len |||
    (match k with | 0 => 0 | j+1 => align (old j) (w p) o len)⟩

private theorem good_merge (p k o len : ℕ) {P : Finset ℕ} (fresh : p ∉ P)
    (old : ℕ → Row) (good : ∀ j, Good P j (old j)) : Good (insert p P) k (merge p k o len old) := by
  by_cases z : len=0
  · simpa [merge,z] using good_zero (insert p P) k o
  intro i hi
  simp only [merge,z,if_false,Nat.testBit_or,Bool.or_eq_true] at hi
  simp only [merge,z,if_false]
  rcases hi with h|h
  · obtain ⟨j,hj,eq⟩:=bit_align h
    simp only [Nat.add_zero] at eq
    rw [eq]
    exact hits_weaken (good k j hj) (subset_insert p P)
  · cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨j,hj,eq⟩:=bit_align h
      have hx:=hits_add (good k j hj) fresh
      rw [eq]
      convert hx using 1 <;> omega

/-- Each prime is new at its step. Empty windows skip states outside the prescribed band. -/
def table (window : ℕ → ℕ → ℕ × ℕ) : List ℕ → ℕ → Row
  | [], k => if k=0 then unitRow else zeroRow
  | p::ps, k => let bounds:=window (ps.length+1) k
                merge p k bounds.1 bounds.2 (table window ps)

theorem good_table (window : ℕ → ℕ → ℕ × ℕ) (ps : List ℕ) (nodup : ps.Nodup) :
    ∀ k, Good ps.toFinset k (table window ps k) := by
  induction ps with
  | nil =>
    intro k
    by_cases h:k=0
    · simpa [table,h] using good_unit
    · simpa [table,h,zeroRow] using good_zero ∅ k 0
  | cons p l ih =>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nodup
    intro k
    let bd:=window (l.length+1) k
    simpa only [table,List.toFinset_cons] using
      good_merge p k bd.1 bd.2 (P:=l.toFinset) (by simpa) (table window l) (ih no)

theorem full_row {P k r} (good : Good P k r) {len : ℕ} (eq : r.bits = mask len)
    {q : ℕ} (lo : r.origin ≤ q) (hi : q < r.origin+len) : Hits P k q := by
  have hbit : r.bits.testBit (q-r.origin) = true := by rw [eq,bit_mask]; simp; omega
  simpa only [Nat.add_sub_of_le lo] using good _ hbit

end OMA.FourthBoundary
namespace FourthExchange.LowBlocks
open Finset FourthQuotientCount
open FourthQuotientCount.DAG.Audit.Data
open FourthQuotientCount.DAG.Cells
open OMA.FourthBoundary (Row align mask bit_align)

def core (k : ℕ) :=
  if k=5 then Central.v70_5 else if k=6 then Central.v70_6
  else if k=7 then Central.v70_7 else if k=8 then Central.v70_8 else 0

theorem core_good (k : ℕ) : CellOK weight 70 k (core k) := by
  by_cases e5 : k=5
  · subst k; exact Central.h70_5
  by_cases e6 : k=6
  · subst k; exact Central.h70_6
  by_cases e7 : k=7
  · subst k; exact Central.h70_7
  by_cases e8 : k=8
  · subst k; exact Central.h70_8
  rw [core,if_neg e5,if_neg e6,if_neg e7,if_neg e8]
  exact cell_empty weight 70 k

abbrev Record := ℕ × List ℕ
def addWeight (r : Record) := (r.2.map weight).sum
def valid (K : ℕ) (r : Record) :=
  decide (r.2.Nodup ∧ r.2.length+r.1=K) &&
    r.2.all (fun i => decide (70 ≤ i ∧ i < 132))

theorem extend {K q : ℕ} {r : Record} (ok : valid K r=true)
    (hit : (core r.1).testBit q=true) : Reach weight (range 132) K (q+addWeight r) := by
  obtain ⟨data,bounds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨distinct,size⟩ := of_decide_eq_true data
  have between (p : ℕ) (h : p ∈ r.2.toFinset) : 70≤p ∧ p<132 :=
    of_decide_eq_true (List.all_eq_true.mp bounds p (List.mem_toFinset.mp h))
  obtain ⟨s,sub,count,eq⟩ := core_good r.1 q hit
  have dis : Disjoint s r.2.toFinset := disjoint_left.mpr fun p hp hm => by
    have lo := (between p hm).1
    have hi := mem_range.mp (sub hp)
    omega
  refine ⟨s ∪ r.2.toFinset,?_,?_,?_⟩
  · apply union_subset
    · exact sub.trans (range_mono (by decide : 70 ≤ 132))
    · exact fun p hp => mem_range.mpr (between p hp).2
  · rw [card_union_of_disjoint dis,count,List.toFinset_card_of_nodup distinct]
    omega
  · rw [sum_union dis,eq,List.sum_toFinset weight distinct]
    rfl

def bits (o len : ℕ) : List Record → ℕ
  | [] => 0
  | r::rs => align ⟨0,core r.1⟩ (addWeight r) o len ||| bits o len rs

theorem bit_good {K o len i : ℕ} (rs : List Record) (ok : ∀ r ∈ rs, valid K r=true)
    (hit : (bits o len rs).testBit i=true) : Reach weight (range 132) K (o+i) := by
  induction rs with
  | nil => simp [bits] at hit
  | cons r rs ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with first | rest
    · obtain ⟨j,hj,same⟩ := bit_align first
      have h := extend (ok r List.mem_cons_self) hj
      change o+i=0+addWeight r+j at same
      rw [show o+i=j+addWeight r by omega]
      exact h
    · exact ih (fun t ht => ok t (List.mem_cons_of_mem r ht)) rest

theorem full (K o len : ℕ) (rs : List Record) (ok : rs.all (valid K)=true)
    (coverage : bits o len rs=mask len) (q : ℕ) (lo : o≤q) (hi : q<o+len) :
    Reach weight (range 132) K q := by
  have inside : q-o<len := by omega
  have hit : (bits o len rs).testBit (q-o)=true := by
    rw [coverage]
    simpa [mask,Nat.shiftLeft_eq] using (Nat.testBit_two_pow_sub_one len (q-o)).trans (decide_eq_true inside)
  have h := bit_good rs (List.all_eq_true.mp ok) hit
  rwa [show o+(q-o)=q by omega] at h
end FourthExchange.LowBlocks
namespace FourthExchange.LowBlocks.LowerEight000
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[70]),(7,[71]),(7,[72]),(7,[73]),(7,[74])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 220000001≤q) (high : q<236777217) : Reach weight (range 132) 8 q :=
  full 8 220000001 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight000
namespace FourthExchange.LowBlocks.LowerEight001
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[70]),(7,[71]),(7,[72]),(7,[73]),(7,[74]),(7,[75])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 236777217≤q) (high : q<253554433) : Reach weight (range 132) 8 q :=
  full 8 236777217 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight001
namespace FourthExchange.LowBlocks.LowerEight002
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[70]),(7,[71]),(7,[72]),(7,[73]),(7,[74]),(7,[75]),(7,[76]),(7,[77]),(7,[78])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 253554433≤q) (high : q<270331649) : Reach weight (range 132) 8 q :=
  full 8 253554433 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight002
namespace FourthExchange.LowBlocks.LowerEight003
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[70]),(7,[71]),(7,[72]),(7,[73]),(7,[74]),(7,[75]),(7,[76]),(7,[77]),(7,[78]),(7,[79])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 270331649≤q) (high : q<287108865) : Reach weight (range 132) 8 q :=
  full 8 270331649 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight003
namespace FourthExchange.LowBlocks.LowerEight004
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[71]),(7,[72]),(7,[73]),(7,[74]),(7,[75]),(7,[76]),(7,[77]),(7,[78]),(7,[79]),(7,[80]),(7,[81])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 287108865≤q) (high : q<303886081) : Reach weight (range 132) 8 q :=
  full 8 287108865 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight004
namespace FourthExchange.LowBlocks.LowerEight005
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[74]),(7,[75]),(7,[76]),(7,[77]),(7,[78]),(7,[79]),(7,[80]),(7,[81]),(7,[82]),(7,[83]),(7,[84])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 303886081≤q) (high : q<320663297) : Reach weight (range 132) 8 q :=
  full 8 303886081 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight005
namespace FourthExchange.LowBlocks.LowerEight006
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[77]),(7,[78]),(7,[79]),(7,[80]),(7,[81]),(7,[82]),(7,[83]),(7,[84]),(7,[85]),(7,[86])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 320663297≤q) (high : q<337440513) : Reach weight (range 132) 8 q :=
  full 8 320663297 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight006
namespace FourthExchange.LowBlocks.LowerEight007
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[79]),(7,[80]),(7,[81]),(7,[82]),(7,[83]),(7,[84]),(7,[85]),(7,[86]),(7,[87]),(7,[88]),(7,[89])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 337440513≤q) (high : q<354217729) : Reach weight (range 132) 8 q :=
  full 8 337440513 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight007
namespace FourthExchange.LowBlocks.LowerEight008
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[81]),(7,[82]),(7,[83]),(7,[84]),(7,[85]),(7,[86]),(7,[87]),(7,[88]),(7,[89]),(7,[90])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 354217729≤q) (high : q<370994945) : Reach weight (range 132) 8 q :=
  full 8 354217729 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight008
namespace FourthExchange.LowBlocks.LowerEight009
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[83]),(7,[84]),(7,[85]),(7,[86]),(7,[87]),(7,[88]),(7,[89]),(7,[90]),(7,[91])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 370994945≤q) (high : q<387772161) : Reach weight (range 132) 8 q :=
  full 8 370994945 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight009
namespace FourthExchange.LowBlocks.LowerEight010
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[85]),(7,[86]),(7,[87]),(7,[88]),(7,[89]),(7,[90]),(7,[91]),(7,[92]),(7,[93])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 387772161≤q) (high : q<404549377) : Reach weight (range 132) 8 q :=
  full 8 387772161 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight010
namespace FourthExchange.LowBlocks.LowerEight011
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[88]),(7,[89]),(7,[90]),(7,[91]),(7,[92]),(7,[93]),(7,[94])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 404549377≤q) (high : q<421326593) : Reach weight (range 132) 8 q :=
  full 8 404549377 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight011
namespace FourthExchange.LowBlocks.LowerEight012
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[88]),(7,[89]),(7,[90]),(7,[91]),(7,[92]),(7,[93]),(7,[94]),(7,[95])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 421326593≤q) (high : q<438103809) : Reach weight (range 132) 8 q :=
  full 8 421326593 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight012
namespace FourthExchange.LowBlocks.LowerEight013
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[89]),(7,[90]),(7,[91]),(7,[92]),(7,[93]),(7,[94]),(7,[95]),(7,[96])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 438103809≤q) (high : q<454881025) : Reach weight (range 132) 8 q :=
  full 8 438103809 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight013
namespace FourthExchange.LowBlocks.LowerEight014
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[91]),(7,[92]),(7,[93]),(7,[94]),(7,[95]),(7,[96]),(7,[97])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 454881025≤q) (high : q<471658241) : Reach weight (range 132) 8 q :=
  full 8 454881025 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight014
namespace FourthExchange.LowBlocks.LowerEight015
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[93]),(7,[94]),(7,[95]),(7,[96]),(7,[97]),(7,[98])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 471658241≤q) (high : q<488435457) : Reach weight (range 132) 8 q :=
  full 8 471658241 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight015
namespace FourthExchange.LowBlocks.LowerEight016
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[94]),(7,[95]),(7,[96]),(7,[97]),(7,[98]),(7,[99])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 488435457≤q) (high : q<505212673) : Reach weight (range 132) 8 q :=
  full 8 488435457 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight016
namespace FourthExchange.LowBlocks.LowerEight017
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[94]),(7,[95]),(7,[96]),(7,[97]),(7,[98]),(7,[99])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 505212673≤q) (high : q<521989889) : Reach weight (range 132) 8 q :=
  full 8 505212673 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight017
namespace FourthExchange.LowBlocks.LowerEight018
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[96]),(7,[97]),(7,[98]),(7,[99]),(7,[100])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 521989889≤q) (high : q<538767105) : Reach weight (range 132) 8 q :=
  full 8 521989889 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight018
namespace FourthExchange.LowBlocks.LowerEight019
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[96]),(7,[97]),(7,[98]),(7,[99]),(7,[100]),(7,[101])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 538767105≤q) (high : q<555544321) : Reach weight (range 132) 8 q :=
  full 8 538767105 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight019
namespace FourthExchange.LowBlocks.LowerEight020
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[96]),(7,[97]),(7,[98]),(7,[99]),(7,[100]),(7,[101])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 555544321≤q) (high : q<572321537) : Reach weight (range 132) 8 q :=
  full 8 555544321 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight020
namespace FourthExchange.LowBlocks.LowerEight021
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[97]),(7,[98]),(7,[99]),(7,[100]),(7,[101]),(7,[102])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 572321537≤q) (high : q<589098753) : Reach weight (range 132) 8 q :=
  full 8 572321537 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight021
namespace FourthExchange.LowBlocks.LowerEight022
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[98]),(7,[99]),(7,[100]),(7,[101]),(7,[102]),(7,[103])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 589098753≤q) (high : q<605875969) : Reach weight (range 132) 8 q :=
  full 8 589098753 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight022
namespace FourthExchange.LowBlocks.LowerEight023
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[99]),(7,[100]),(7,[101]),(7,[102]),(7,[103]),(7,[104])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 605875969≤q) (high : q<622653185) : Reach weight (range 132) 8 q :=
  full 8 605875969 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight023
namespace FourthExchange.LowBlocks.LowerEight024
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[100]),(7,[101]),(7,[102]),(7,[103]),(7,[104]),(7,[105])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 622653185≤q) (high : q<639430401) : Reach weight (range 132) 8 q :=
  full 8 622653185 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight024
namespace FourthExchange.LowBlocks.LowerEight025
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[100]),(7,[101]),(7,[102]),(7,[103]),(7,[104]),(7,[105]),(7,[106])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 639430401≤q) (high : q<656207617) : Reach weight (range 132) 8 q :=
  full 8 639430401 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight025
namespace FourthExchange.LowBlocks.LowerEight026
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[102]),(7,[103]),(7,[104]),(7,[105]),(7,[106]),(7,[107])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 656207617≤q) (high : q<672984833) : Reach weight (range 132) 8 q :=
  full 8 656207617 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight026
namespace FourthExchange.LowBlocks.LowerEight027
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[103]),(7,[104]),(7,[105]),(7,[106]),(7,[107])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 672984833≤q) (high : q<689762049) : Reach weight (range 132) 8 q :=
  full 8 672984833 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight027
namespace FourthExchange.LowBlocks.LowerEight028
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[103]),(7,[104]),(7,[105]),(7,[106]),(7,[107]),(7,[108])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 689762049≤q) (high : q<706539265) : Reach weight (range 132) 8 q :=
  full 8 689762049 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight028
namespace FourthExchange.LowBlocks.LowerEight029
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[104]),(7,[105]),(7,[106]),(7,[107]),(7,[108]),(7,[109])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 706539265≤q) (high : q<723316481) : Reach weight (range 132) 8 q :=
  full 8 706539265 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight029
namespace FourthExchange.LowBlocks.LowerEight030
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[105]),(7,[106]),(7,[107]),(7,[108]),(7,[109]),(7,[110])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 723316481≤q) (high : q<740093697) : Reach weight (range 132) 8 q :=
  full 8 723316481 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight030
namespace FourthExchange.LowBlocks.LowerEight031
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[105]),(7,[106]),(7,[107]),(7,[108]),(7,[109]),(7,[110]),(7,[111])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 740093697≤q) (high : q<756870913) : Reach weight (range 132) 8 q :=
  full 8 740093697 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight031
namespace FourthExchange.LowBlocks.LowerEight032
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[107]),(7,[108]),(7,[109]),(7,[110]),(7,[111]),(7,[112])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 756870913≤q) (high : q<773648129) : Reach weight (range 132) 8 q :=
  full 8 756870913 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight032
namespace FourthExchange.LowBlocks.LowerEight033
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[108]),(7,[109]),(7,[110]),(7,[111]),(7,[112])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 773648129≤q) (high : q<790425345) : Reach weight (range 132) 8 q :=
  full 8 773648129 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight033
namespace FourthExchange.LowBlocks.LowerEight034
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[108]),(7,[109]),(7,[110]),(7,[111]),(7,[112]),(7,[113])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 790425345≤q) (high : q<807202561) : Reach weight (range 132) 8 q :=
  full 8 790425345 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight034
namespace FourthExchange.LowBlocks.LowerEight035
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[109]),(7,[110]),(7,[111]),(7,[112]),(7,[113]),(7,[114])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 807202561≤q) (high : q<823979777) : Reach weight (range 132) 8 q :=
  full 8 807202561 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight035
namespace FourthExchange.LowBlocks.LowerEight036
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[111]),(7,[112]),(7,[113]),(7,[114])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 823979777≤q) (high : q<840756993) : Reach weight (range 132) 8 q :=
  full 8 823979777 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight036
namespace FourthExchange.LowBlocks.LowerEight037
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[111]),(7,[112]),(7,[113]),(7,[114]),(7,[115])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 840756993≤q) (high : q<857534209) : Reach weight (range 132) 8 q :=
  full 8 840756993 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight037
namespace FourthExchange.LowBlocks.LowerEight038
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[111]),(7,[112]),(7,[113]),(7,[114]),(7,[115]),(7,[116])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 857534209≤q) (high : q<874311425) : Reach weight (range 132) 8 q :=
  full 8 857534209 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight038
namespace FourthExchange.LowBlocks.LowerEight039
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[112]),(7,[113]),(7,[114]),(7,[115]),(7,[116])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 874311425≤q) (high : q<891088641) : Reach weight (range 132) 8 q :=
  full 8 874311425 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight039
namespace FourthExchange.LowBlocks.LowerEight040
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[112]),(7,[113]),(7,[114]),(7,[115]),(7,[116]),(7,[117])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 891088641≤q) (high : q<907865857) : Reach weight (range 132) 8 q :=
  full 8 891088641 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight040
namespace FourthExchange.LowBlocks.LowerEight041
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[113]),(7,[114]),(7,[115]),(7,[116]),(7,[117]),(7,[118])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 907865857≤q) (high : q<924643073) : Reach weight (range 132) 8 q :=
  full 8 907865857 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight041
namespace FourthExchange.LowBlocks.LowerEight042
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[114]),(7,[115]),(7,[116]),(7,[117]),(7,[118]),(7,[119])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 924643073≤q) (high : q<941420289) : Reach weight (range 132) 8 q :=
  full 8 924643073 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight042
namespace FourthExchange.LowBlocks.LowerEight043
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[115]),(7,[116]),(7,[117]),(7,[118]),(7,[119])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 941420289≤q) (high : q<958197505) : Reach weight (range 132) 8 q :=
  full 8 941420289 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight043
namespace FourthExchange.LowBlocks.LowerEight044
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[115]),(7,[116]),(7,[117]),(7,[118]),(7,[119])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 958197505≤q) (high : q<974974721) : Reach weight (range 132) 8 q :=
  full 8 958197505 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight044
namespace FourthExchange.LowBlocks.LowerEight045
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[116]),(7,[117]),(7,[118]),(7,[119]),(7,[120])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 974974721≤q) (high : q<991751937) : Reach weight (range 132) 8 q :=
  full 8 974974721 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight045
namespace FourthExchange.LowBlocks.LowerEight046
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[117]),(7,[118]),(7,[119]),(7,[120]),(7,[121])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 991751937≤q) (high : q<1008529153) : Reach weight (range 132) 8 q :=
  full 8 991751937 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight046
namespace FourthExchange.LowBlocks.LowerEight047
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[118]),(7,[119]),(7,[120]),(7,[121])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1008529153≤q) (high : q<1025306369) : Reach weight (range 132) 8 q :=
  full 8 1008529153 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight047
namespace FourthExchange.LowBlocks.LowerEight048
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[118]),(7,[119]),(7,[120]),(7,[121])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1025306369≤q) (high : q<1042083585) : Reach weight (range 132) 8 q :=
  full 8 1025306369 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight048
namespace FourthExchange.LowBlocks.LowerEight049
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[118]),(7,[119]),(7,[120]),(7,[121]),(7,[122])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1042083585≤q) (high : q<1058860801) : Reach weight (range 132) 8 q :=
  full 8 1042083585 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight049
namespace FourthExchange.LowBlocks.LowerEight050
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[119]),(7,[120]),(7,[121]),(7,[122]),(7,[123]),(6,[103,102])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1058860801≤q) (high : q<1075638017) : Reach weight (range 132) 8 q :=
  full 8 1058860801 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight050
namespace FourthExchange.LowBlocks.LowerEight051
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[119]),(7,[120]),(7,[121]),(7,[122]),(7,[123])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1075638017≤q) (high : q<1092415233) : Reach weight (range 132) 8 q :=
  full 8 1075638017 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight051
namespace FourthExchange.LowBlocks.LowerEight052
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[120]),(7,[121]),(7,[122]),(7,[123])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1092415233≤q) (high : q<1109192449) : Reach weight (range 132) 8 q :=
  full 8 1092415233 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight052
namespace FourthExchange.LowBlocks.LowerEight053
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[120]),(7,[121]),(7,[122]),(7,[123]),(7,[124]),(6,[104,103]),(6,[105,102]),(6,[105,104])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1109192449≤q) (high : q<1125969665) : Reach weight (range 132) 8 q :=
  full 8 1109192449 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight053
namespace FourthExchange.LowBlocks.LowerEight054
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[121]),(7,[122]),(7,[123]),(7,[124])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1125969665≤q) (high : q<1142746881) : Reach weight (range 132) 8 q :=
  full 8 1125969665 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight054
namespace FourthExchange.LowBlocks.LowerEight055
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[121]),(7,[122]),(7,[123]),(7,[124]),(6,[105,104]),(6,[106,103]),(6,[106,104]),(6,[108,103])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1142746881≤q) (high : q<1159524097) : Reach weight (range 132) 8 q :=
  full 8 1142746881 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight055
namespace FourthExchange.LowBlocks.LowerEight056
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[122]),(7,[123]),(7,[124]),(7,[125]),(6,[105,104]),(6,[106,104]),(6,[106,105]),(6,[107,105])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1159524097≤q) (high : q<1176301313) : Reach weight (range 132) 8 q :=
  full 8 1159524097 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight056
namespace FourthExchange.LowBlocks.LowerEight057
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[122]),(7,[123]),(7,[124]),(7,[125]),(6,[106,105]),(6,[108,103])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1176301313≤q) (high : q<1193078529) : Reach weight (range 132) 8 q :=
  full 8 1176301313 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight057
namespace FourthExchange.LowBlocks.LowerEight058
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[122]),(7,[123]),(7,[124]),(7,[125]),(6,[107,105])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1193078529≤q) (high : q<1209855745) : Reach weight (range 132) 8 q :=
  full 8 1193078529 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight058
namespace FourthExchange.LowBlocks.LowerEight059
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[122]),(7,[123]),(7,[124]),(7,[125]),(7,[126])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1209855745≤q) (high : q<1226632961) : Reach weight (range 132) 8 q :=
  full 8 1209855745 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight059
namespace FourthExchange.LowBlocks.LowerEight060
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[123]),(7,[124]),(7,[125]),(7,[126])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1226632961≤q) (high : q<1243410177) : Reach weight (range 132) 8 q :=
  full 8 1226632961 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight060
namespace FourthExchange.LowBlocks.LowerEight061
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[123]),(7,[124]),(7,[125]),(7,[126]),(7,[127])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1243410177≤q) (high : q<1260187393) : Reach weight (range 132) 8 q :=
  full 8 1243410177 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight061
namespace FourthExchange.LowBlocks.LowerEight062
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[124]),(7,[125]),(7,[126]),(7,[127])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1260187393≤q) (high : q<1276964609) : Reach weight (range 132) 8 q :=
  full 8 1260187393 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight062
namespace FourthExchange.LowBlocks.LowerEight063
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[124]),(7,[125]),(7,[126]),(7,[127])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1276964609≤q) (high : q<1293741825) : Reach weight (range 132) 8 q :=
  full 8 1276964609 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight063
namespace FourthExchange.LowBlocks.LowerEight064
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[124]),(7,[125]),(7,[126]),(7,[127])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1293741825≤q) (high : q<1310519041) : Reach weight (range 132) 8 q :=
  full 8 1293741825 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight064
namespace FourthExchange.LowBlocks.LowerEight065
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[124]),(7,[125]),(7,[126]),(7,[127]),(7,[128])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1310519041≤q) (high : q<1327296257) : Reach weight (range 132) 8 q :=
  full 8 1310519041 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight065
namespace FourthExchange.LowBlocks.LowerEight066
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[125]),(7,[126]),(7,[127]),(7,[128])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1327296257≤q) (high : q<1344073473) : Reach weight (range 132) 8 q :=
  full 8 1327296257 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight066
namespace FourthExchange.LowBlocks.LowerEight067
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[125]),(7,[126]),(7,[127]),(7,[128]),(6,[111,110])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1344073473≤q) (high : q<1360850689) : Reach weight (range 132) 8 q :=
  full 8 1344073473 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight067
namespace FourthExchange.LowBlocks.LowerEight068
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[125]),(7,[126]),(7,[127]),(7,[128]),(7,[129])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1360850689≤q) (high : q<1377627905) : Reach weight (range 132) 8 q :=
  full 8 1360850689 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight068
namespace FourthExchange.LowBlocks.LowerEight069
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[126]),(7,[127]),(7,[128]),(7,[129]),(7,[130])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1377627905≤q) (high : q<1394405121) : Reach weight (range 132) 8 q :=
  full 8 1377627905 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight069
namespace FourthExchange.LowBlocks.LowerEight070
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[126]),(7,[127]),(7,[128]),(7,[129]),(7,[130]),(7,[131])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1394405121≤q) (high : q<1411182337) : Reach weight (range 132) 8 q :=
  full 8 1394405121 16777216 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight070
namespace FourthExchange.LowBlocks.LowerEight071
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
def rows : List Record := [(7,[127]),(7,[128]),(7,[129]),(7,[130])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem good (q : ℕ) (low : 1411182337≤q) (high : q<1417710524) : Reach weight (range 132) 8 q :=
  full 8 1411182337 6528187 rows (by decide +kernel) (by decide +kernel) q low high
end FourthExchange.LowBlocks.LowerEight071

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v71_5 := clip (mixPlain v70_5 0 (wt 70)) 28126600
theorem h71_5 : CellOK wt 71 5 v71_5 := cell_cut (cell_step_plain wt 70 4 v70_5 0 h70_5 (cell_empty wt 70 4)) 28126600
def v71_6 := clip (mixPlain v70_6 v70_5 (wt 70)) 117783528
theorem h71_6 : CellOK wt 71 6 v71_6 := cell_cut (cell_step_plain wt 70 5 v70_6 v70_5 h70_6 h70_5) 117783528
def v71_7 := clip (mixPlain v70_7 v70_6 (wt 70)) 203753265
theorem h71_7 : CellOK wt 71 7 v71_7 := cell_cut (cell_step_plain wt 70 6 v70_7 v70_6 h70_7 h70_6) 203753265
def v71_8 := clip (mixPlain v70_8 v70_7 (wt 70)) 220000000
theorem h71_8 : CellOK wt 71 8 v71_8 := cell_cut (cell_step_plain wt 70 7 v70_8 v70_7 h70_8 h70_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_71_8_15976560 : Good wt ⟨71,8,15976560,207825684⟩ := cell_band h71_8 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v72_5 : ℕ := eval% (clip (mixPlain v71_5 0 (wt 71)) 18687816)
theorem h72_5 : CellOK wt 72 5 v72_5 := by
  have checked : v72_5 = clip (mixPlain v71_5 0 (wt 71)) 18687816 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 71 4 v71_5 0 h71_5 (cell_empty wt 71 4)) 18687816
def v72_6 : ℕ := eval% (clip (mixPlain v71_6 v71_5 (wt 71)) 114096337)
theorem h72_6 : CellOK wt 72 6 v72_6 := by
  have checked : v72_6 = clip (mixPlain v71_6 v71_5 (wt 71)) 114096337 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 71 5 v71_6 v71_5 h71_6 h71_5) 114096337
def v72_7 : ℕ := eval% (clip (mixPlain v71_7 v71_6 (wt 71)) 203753265)
theorem h72_7 : CellOK wt 72 7 v72_7 := by
  have checked : v72_7 = clip (mixPlain v71_7 v71_6 (wt 71)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 71 6 v71_7 v71_6 h71_7 h71_6) 203753265
def v72_8 : ℕ := eval% (clip (mixPlain v71_8 v71_7 (wt 71)) 220000000)
theorem h72_8 : CellOK wt 72 8 v72_8 := by
  have checked : v72_8 = clip (mixPlain v71_8 v71_7 (wt 71)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 71 7 v71_8 v71_7 h71_8 h71_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_72_8_15976560 : Good wt ⟨72,8,15976560,220000000⟩ := cell_band h72_8 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace FourthQuotientCount.DAG.Audit.Data.CentralPair

theorem prefix51 : Good weight ⟨51,11,1796974,75850871⟩ :=
  Central.actual_51_11_1796974

theorem prefix72 : Good weight ⟨72,8,15976560,220000000⟩ :=
  Central.actual_72_8_15976560

end FourthQuotientCount.DAG.Audit.Data.CentralPair
namespace FourthExchange.LowBlocks
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
theorem all_remaining (q : ℕ) (lo : 220000001≤q) (hi : q≤1417710523) : Reach weight (range 132) 8 q := by
  by_cases u0 : q<236777217
  · exact LowerEight000.good q (by omega) u0
  by_cases u1 : q<253554433
  · exact LowerEight001.good q (by omega) u1
  by_cases u2 : q<270331649
  · exact LowerEight002.good q (by omega) u2
  by_cases u3 : q<287108865
  · exact LowerEight003.good q (by omega) u3
  by_cases u4 : q<303886081
  · exact LowerEight004.good q (by omega) u4
  by_cases u5 : q<320663297
  · exact LowerEight005.good q (by omega) u5
  by_cases u6 : q<337440513
  · exact LowerEight006.good q (by omega) u6
  by_cases u7 : q<354217729
  · exact LowerEight007.good q (by omega) u7
  by_cases u8 : q<370994945
  · exact LowerEight008.good q (by omega) u8
  by_cases u9 : q<387772161
  · exact LowerEight009.good q (by omega) u9
  by_cases u10 : q<404549377
  · exact LowerEight010.good q (by omega) u10
  by_cases u11 : q<421326593
  · exact LowerEight011.good q (by omega) u11
  by_cases u12 : q<438103809
  · exact LowerEight012.good q (by omega) u12
  by_cases u13 : q<454881025
  · exact LowerEight013.good q (by omega) u13
  by_cases u14 : q<471658241
  · exact LowerEight014.good q (by omega) u14
  by_cases u15 : q<488435457
  · exact LowerEight015.good q (by omega) u15
  by_cases u16 : q<505212673
  · exact LowerEight016.good q (by omega) u16
  by_cases u17 : q<521989889
  · exact LowerEight017.good q (by omega) u17
  by_cases u18 : q<538767105
  · exact LowerEight018.good q (by omega) u18
  by_cases u19 : q<555544321
  · exact LowerEight019.good q (by omega) u19
  by_cases u20 : q<572321537
  · exact LowerEight020.good q (by omega) u20
  by_cases u21 : q<589098753
  · exact LowerEight021.good q (by omega) u21
  by_cases u22 : q<605875969
  · exact LowerEight022.good q (by omega) u22
  by_cases u23 : q<622653185
  · exact LowerEight023.good q (by omega) u23
  by_cases u24 : q<639430401
  · exact LowerEight024.good q (by omega) u24
  by_cases u25 : q<656207617
  · exact LowerEight025.good q (by omega) u25
  by_cases u26 : q<672984833
  · exact LowerEight026.good q (by omega) u26
  by_cases u27 : q<689762049
  · exact LowerEight027.good q (by omega) u27
  by_cases u28 : q<706539265
  · exact LowerEight028.good q (by omega) u28
  by_cases u29 : q<723316481
  · exact LowerEight029.good q (by omega) u29
  by_cases u30 : q<740093697
  · exact LowerEight030.good q (by omega) u30
  by_cases u31 : q<756870913
  · exact LowerEight031.good q (by omega) u31
  by_cases u32 : q<773648129
  · exact LowerEight032.good q (by omega) u32
  by_cases u33 : q<790425345
  · exact LowerEight033.good q (by omega) u33
  by_cases u34 : q<807202561
  · exact LowerEight034.good q (by omega) u34
  by_cases u35 : q<823979777
  · exact LowerEight035.good q (by omega) u35
  by_cases u36 : q<840756993
  · exact LowerEight036.good q (by omega) u36
  by_cases u37 : q<857534209
  · exact LowerEight037.good q (by omega) u37
  by_cases u38 : q<874311425
  · exact LowerEight038.good q (by omega) u38
  by_cases u39 : q<891088641
  · exact LowerEight039.good q (by omega) u39
  by_cases u40 : q<907865857
  · exact LowerEight040.good q (by omega) u40
  by_cases u41 : q<924643073
  · exact LowerEight041.good q (by omega) u41
  by_cases u42 : q<941420289
  · exact LowerEight042.good q (by omega) u42
  by_cases u43 : q<958197505
  · exact LowerEight043.good q (by omega) u43
  by_cases u44 : q<974974721
  · exact LowerEight044.good q (by omega) u44
  by_cases u45 : q<991751937
  · exact LowerEight045.good q (by omega) u45
  by_cases u46 : q<1008529153
  · exact LowerEight046.good q (by omega) u46
  by_cases u47 : q<1025306369
  · exact LowerEight047.good q (by omega) u47
  by_cases u48 : q<1042083585
  · exact LowerEight048.good q (by omega) u48
  by_cases u49 : q<1058860801
  · exact LowerEight049.good q (by omega) u49
  by_cases u50 : q<1075638017
  · exact LowerEight050.good q (by omega) u50
  by_cases u51 : q<1092415233
  · exact LowerEight051.good q (by omega) u51
  by_cases u52 : q<1109192449
  · exact LowerEight052.good q (by omega) u52
  by_cases u53 : q<1125969665
  · exact LowerEight053.good q (by omega) u53
  by_cases u54 : q<1142746881
  · exact LowerEight054.good q (by omega) u54
  by_cases u55 : q<1159524097
  · exact LowerEight055.good q (by omega) u55
  by_cases u56 : q<1176301313
  · exact LowerEight056.good q (by omega) u56
  by_cases u57 : q<1193078529
  · exact LowerEight057.good q (by omega) u57
  by_cases u58 : q<1209855745
  · exact LowerEight058.good q (by omega) u58
  by_cases u59 : q<1226632961
  · exact LowerEight059.good q (by omega) u59
  by_cases u60 : q<1243410177
  · exact LowerEight060.good q (by omega) u60
  by_cases u61 : q<1260187393
  · exact LowerEight061.good q (by omega) u61
  by_cases u62 : q<1276964609
  · exact LowerEight062.good q (by omega) u62
  by_cases u63 : q<1293741825
  · exact LowerEight063.good q (by omega) u63
  by_cases u64 : q<1310519041
  · exact LowerEight064.good q (by omega) u64
  by_cases u65 : q<1327296257
  · exact LowerEight065.good q (by omega) u65
  by_cases u66 : q<1344073473
  · exact LowerEight066.good q (by omega) u66
  by_cases u67 : q<1360850689
  · exact LowerEight067.good q (by omega) u67
  by_cases u68 : q<1377627905
  · exact LowerEight068.good q (by omega) u68
  by_cases u69 : q<1394405121
  · exact LowerEight069.good q (by omega) u69
  by_cases u70 : q<1411182337
  · exact LowerEight070.good q (by omega) u70
  exact LowerEight071.good q (by omega) (by omega)
theorem all_eight (q : ℕ) (lo : 15976560≤q) (hi : q≤1417710523) : Reach weight (range 132) 8 q := by
  by_cases earlier : q≤220000000
  · obtain ⟨s,sub,card,eq⟩ := CentralPair.prefix72 q lo earlier
    exact ⟨s,sub.trans (range_mono (by decide : 72≤132)),card,eq⟩
  · exact all_remaining q (by omega) hi
end FourthExchange.LowBlocks
namespace FourthRep
open Finset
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

def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel


end FourthRep
namespace FourthRep
open Finset
theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel


end FourthRep
namespace FourthRep
open Finset
theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel


end FourthRep
namespace FourthRep
open Finset
theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide


end FourthRep
namespace FourthRep
open Finset
theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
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


end FourthRep
namespace FourthRep
open Finset
theorem count_as_sum (n : ℕ) : (primes n).card = ∑ p ∈ range n, countVal p := by
  simp [countVal,primes]

theorem powers_as_sum (n : ℕ) : (∑ p ∈ primes n, p^4) = ∑ p ∈ range n, powVal p := by
  simp [powVal,primes,sum_filter]

theorem prime_weight_at (n p : ℕ) (h : p ∈ primes n) : p^4=240*weight p+1 := by
  have hp : 7 ≤ p ∧ p.Prime := (mem_filter.mp h).2
  exact large_weight hp.2 hp.1

theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  exact ⟨(count_as_sum 402).trans front402.1,(powers_as_sum 402).trans front402.2,
    prime_weight_at 764,by decide +kernel⟩

end FourthRep
namespace FourthRep
open Finset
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


end FourthRep
namespace FourthRep
open Finset
theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


end FourthRep
namespace FourthRep
open Finset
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

/-- Exact-cardinality quotient sums for primes other than 2, 3 and 5. -/
private def Eight (q : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
    (∑ p ∈ s, p^4/240) = q

/-- The two rows have the same normalized representation problem in the counting window. -/
def H1 : Prop :=
  (∀ q < 15976560, Rep (240*q+89) ↔ Eight q) ∧
  (∀ q < 15976562, Rep (240*q+153) ↔ 2 ≤ q ∧ Eight (q-2))

/-- The only enumeration of missing quotient sums needed by the reduction. -/
def H2 : Prop :=
  ((range 15976560).filter (fun q => ¬ Eight q)).card = 749106

/-- Eight-prime coverage using the central range of the quotient table. -/
def H3 : Prop :=
  ∀ q, 15976560 ≤ q → q ≤ 220000000 → Eight q

/-- Eight-prime coverage after the central range. -/
def H4 : Prop :=
  ∀ q, 220000000 < q → q ≤ 1417710523 → Eight q

section Proof

private theorem prime_scale {p : ℕ} (pr : p.Prime) (large : 7 ≤ p) : p^4 = 240*(p^4/240)+1 := by
  have cop (q : ℕ) (small : q=2 ∨ q=3 ∨ q=5) : ¬ q ∣ p := by
    intro dvd
    have := (Nat.dvd_prime_two_le pr (show 2 ≤ q by omega)).mp dvd
    omega
  have units : ∀ t : Fin 240, ¬ 2 ∣ t.val → ¬ 3 ∣ t.val → ¬ 5 ∣ t.val → t.val^4%240=1 := by
    set_option maxRecDepth 20000 in decide
  have modp (q : ℕ) (h : q=2 ∨ q=3 ∨ q=5) : ¬ q ∣ p%240 := by
    have divisor : q ∣ 240 := by rcases h with rfl | rfl | rfl <;> decide
    exact fun hmod => cop q h ((Nat.dvd_mod_iff divisor).mp hmod)
  have unit := units ⟨p%240,Nat.mod_lt _ (by decide)⟩ (modp 2 (by simp)) (modp 3 (by simp)) (modp 5 (by simp))
  have congruence := (Nat.mod_modEq p 240).symm.pow 4
  change p^4%240 = (p%240)^4%240 at congruence
  change (p%240)^4%240=1 at unit
  omega

private theorem rep_add (q e : ℕ) (eight : Eight q) (ep : e.Prime) (small : e < 7) :
    Rep (240*q+8+e^4) := by
  obtain ⟨s,primes,size,weights⟩ := eight
  have sum : (∑ p ∈ s, p^4) = 240*q+8 := by
    calc
      _ = ∑ p ∈ s, (240*(p^4/240)+1) :=
        Finset.sum_congr rfl fun p hp => prime_scale (primes p hp).1 (primes p hp).2
      _ = 240*q+8 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, weights]
        simp [size]
  have fresh : e ∉ s := fun h => (Nat.not_le_of_gt small) (primes e h).2
  refine ⟨insert e s, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ep
    · exact (primes p hp).1
  · rw [Finset.sum_insert fresh, sum]
    omega

private theorem rep89 (q : ℕ) (eight : Eight q) : Rep (240*q+89) := by
  have h := rep_add q 3 eight (by decide) (by decide)
  convert h using 1 <;> norm_num <;> omega

private theorem rep153 (q : ℕ) (eight : Eight q) : Rep (240*(q+2)+153) := by
  have h := rep_add q 5 eight (by decide) (by decide)
  convert h using 1 <;> norm_num <;> omega

private noncomputable def row (r : ℕ) :=
  ((range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))).card

private theorem truncate (r n : ℕ) (pos : 0 < r) (fits : ∀ q < n, 240*q+r ≤ 340250525752)
    (tail : ∀ q, n ≤ q → 240*q+r ≤ 340250525752 → Rep (240*q+r)) :
    row r = ((range n).filter (fun q => ¬ Rep (240*q+r))).card := by
  unfold row
  apply congrArg Finset.card
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, upper, _, missing⟩
    have hq : q < n := by
      by_contra h
      exact missing (tail q (by omega) upper)
    exact ⟨hq, missing⟩
  · rintro ⟨hq, missing⟩
    have upper := fits q hq
    exact ⟨by omega, upper, by omega, missing⟩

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H4 := by
  classical
  intro low count central late
  have covered (q : ℕ) (lo : 15976560 ≤ q) (hi : q ≤ 1417710523) : Eight q := by
    by_cases h : q ≤ 220000000
    · exact central q lo h
    · exact late q (by omega) hi
  change row 89 = 749106 ∧ row 153 = 749108
  constructor
  · rw [truncate 89 15976560 (by decide) (by omega)
      (fun q lo hi => rep89 q (covered q lo (by omega)))]
    calc
      _ = ((range 15976560).filter (fun q => ¬ Eight q)).card := by
        apply congrArg Finset.card
        ext q
        simp only [mem_filter, mem_range]
        exact ⟨fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.1 q h).mpr hh)⟩,
          fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.1 q h).mp hh)⟩⟩
      _ = 749106 := count
  · rw [truncate 153 15976562 (by decide) (by omega) ?_]
    · calc
        _ = ((range (15976560+2)).filter (fun q => ¬ (2 ≤ q ∧ Eight (q-2)))).card := by
          apply congrArg Finset.card
          ext q
          simp only [mem_filter, mem_range]
          exact ⟨fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.2 q h).mpr hh)⟩,
            fun ⟨h, nh⟩ => ⟨h, fun hh => nh ((low.2 q h).mp hh)⟩⟩
        _ = 2 + ((range 15976560).filter (fun q => ¬ Eight q)).card := shift_two Eight _
        _ = 749108 := by rw [count]
    · intro q lo hi
      have eq : q-2+2=q := by omega
      simpa only [eq] using rep153 (q-2) (covered (q-2) (by omega) (by omega))

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1

namespace FourthPop

def recMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 4294967296 * recMask n + 1

def digitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digitCount n (x >>> 32) + if x.testBit 0 then 1 else 0

def fastMask (n : ℕ) : ℕ := ((1 <<< (32*n))-1) / 4294967295

theorem recMask_id (n : ℕ) : 4294967295 * recMask n + 1 = 4294967296 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recMask, pow_succ, ← ih]; omega

theorem fastMask_eq (n : ℕ) : fastMask n = recMask n := by
  have p : (2:ℕ)^(32*n) = 4294967296^n := by rw [pow_mul]; rfl
  rw [fastMask,Nat.shiftLeft_eq,one_mul,p,← recMask_id]
  omega

theorem digitCount_le (n x : ℕ) : digitCount n x ≤ n := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih => have bound := ih (x>>>32); rw [digitCount]; split <;> omega

set_option maxRecDepth 3000 in
theorem column (n x : ℕ) (lim : n < 4294967295) :
    (x &&& recMask n) % 4294967295 = digitCount n x := by
  induction n generalizing x with
  | zero => simp [digitCount,recMask]
  | succ n ih =>
    let q := (x >>> 32) &&& recMask n
    let d := if x.testBit 0 then 1 else 0
    have mod0 : (x &&& recMask (n+1))%2^32 = d := by
      rw [Nat.and_mod_two_pow]
      have h : recMask (n+1) % 2^32 = 1 := by rw [recMask]; change (4294967296*recMask n+1)%4294967296=1; omega
      rw [h,Nat.and_one_is_mod]
      dsimp [d]; rw [Nat.testBit_zero]; split <;> simp_all
    have div0 : (x &&& recMask (n+1))/2^32 = q := by
      rw [Nat.and_div_two_pow]
      have h : recMask (n+1) / 2^32 = recMask n := by rw [recMask]; change (4294967296*recMask n+1)/4294967296=recMask n; omega
      rw [h,← Nat.shiftRight_eq_div_pow]
    have decomp := Nat.div_add_mod (x &&& recMask (n+1)) (2^32)
    rw [mod0,div0] at decomp
    have equiv : (x &&& recMask (n+1)) % 4294967295 = (q+d)%4294967295 := by
      have repr : (x &&& recMask (n+1)) = q+d+4294967295*q := by omega
      rw [repr,Nat.add_mul_mod_self_left]
    have iq : q%4294967295 = digitCount n (x>>>32) := ih _ (by omega)
    have dl : d ≤ 1 := by dsimp [d]; split <;> omega
    have dsmall : d%4294967295 = d := Nat.mod_eq_of_lt (by omega)
    have val := digitCount_le n (x>>>32)
    rw [equiv,Nat.add_mod,iq,dsmall,Nat.mod_eq_of_lt (by omega)]
    rfl

def fastCount (n x : ℕ) : ℕ :=
  let mask := fastMask n
  ∑ i ∈ Finset.range 32, ((x >>> i) &&& mask) % 4294967295

theorem digitSum (n x : ℕ) :
    ∑ i ∈ Finset.range 32, digitCount n (x >>> i) =
    ∑ j ∈ Finset.range (32*n), (if x.testBit j then 1 else 0 : ℕ) := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih =>
    have s (i : ℕ) : (x>>>i)>>>32 = (x>>>32)>>>i := by rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm i 32]
    simp only [digitCount,s,Finset.sum_add_distrib, Nat.testBit_shiftRight,Nat.add_zero,ih]
    have size : 32*(n+1)=32+32*n := by omega
    rw [size, Finset.sum_range_add, Nat.add_comm]

theorem fastCount_spec (n x : ℕ) (lim : n < 4294967295) :
    fastCount n x = ∑ q ∈ Finset.range (32*n), (if x.testBit q then 1 else 0 : ℕ) := by
  simp only [fastCount,fastMask_eq,column n _ lim]
  exact digitSum n x

end FourthPop


namespace FourthAssembly
open Finset

def missing (v len : ℕ) : ℕ := (v % (1 <<< len)) ^^^ ((1 <<< len)-1)

theorem bit_missing (v len i : ℕ) : (missing v len).testBit i =
    (decide (i<len) && !(v.testBit i)) := by
  simp only [missing,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : i<len <;> cases v.testBit i <;> simp [h]

theorem missing_count (v l n : ℕ) (enough : l ≤ 32*n) (small:n<4294967295) :
    FourthPop.fastCount n (missing v l) = ((range l).filter (fun i => v.testBit i=false)).card := by
  rw [FourthPop.fastCount_spec n _ small]
  calc
    _ = ∑ i ∈ range l, (if (missing v l).testBit i then 1 else 0 : ℕ) := by
      symm
      apply Finset.sum_subset (range_mono enough)
      intro i _ notMember
      have hi : ¬i<l := by simpa using notMember
      simp [bit_missing,hi]
    _ = ∑ i ∈ range l, (if v.testBit i=false then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      cases h : v.testBit i <;> simp [bit_missing,mem_range.mp hi,h]
    _ = _ := by simp


end FourthAssembly
namespace FourthNative

def sumN (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

def countBits (n x : Nat) : Nat :=
  let m := ((1 <<< (32*n))-1)/4294967295
  sumN 32 (fun i => ((x >>> i) &&& m) % 4294967295)

def missing (v l : Nat) := (v % (1 <<< l)) ^^^ ((1 <<< l)-1)


theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem bits_eq (n x : ℕ) : countBits n x=FourthPop.fastCount n x := by
  simp [countBits,FourthPop.fastCount,FourthPop.fastMask,sumN_eq]


end FourthNative
namespace FourthPaged

universe u

def forceNat {β : Type u} (x : Nat) (cont : Nat → β) : β :=
  match x with | 0 => cont 0 | n+1 => cont (n+1)


def strictSum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x::xs, acc => forceNat (acc+f x) (fun value => strictSum f xs value)


@[simp] theorem forceNat_eq {β : Type u} (x : ℕ) (cont : ℕ → β) : forceNat x cont = cont x := by
  cases x <;> rfl



theorem strictSum_eq (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
    strictSum f xs acc = acc+(xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp [strictSum]
  | cons x xs ih => simp [strictSum,ih,Nat.add_assoc]




def denseCell (w : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => FourthQuotientCount.lookup old 0
  | k+1 => FourthQuotientCount.lookup old (k+1) ||| (FourthQuotientCount.lookup old k <<< w)

def denseUp (C w : ℕ) (old : List ℕ) := (List.range (C+1)).map (denseCell w old)

def dense (C : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => denseUp C w (dense C ws)


def limited (C H : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => FourthQuotientCount.advance C H w (limited C H ws)

theorem dense_limited (C H : ℕ) (ws : List ℕ) (k q : ℕ) (hk:k ≤ C) (hq:q ≤ H) :
    (FourthQuotientCount.lookup (dense C ws) k).testBit q =
    (FourthQuotientCount.lookup (limited C H ws) k).testBit q := by
  induction ws generalizing k q with
  | nil => rfl
  | cons w ws ih =>
    have index : k < C+1 := by omega
    have pgVal : FourthQuotientCount.lookup (dense C (w::ws)) k = denseCell w (dense C ws) k := by
      simp [dense,denseUp,FourthQuotientCount.lookup,List.getElem?_range index]
    have dVal : FourthQuotientCount.lookup (limited C H (w::ws)) k = FourthQuotientCount.newCell H w (limited C H ws) k := by
      simp [limited,FourthQuotientCount.advance,FourthQuotientCount.lookup,List.getElem?_range index]
    rw [pgVal,dVal]
    cases k with
    | zero => exact ih 0 q (by omega) hq
    | succ k =>
      change (FourthQuotientCount.lookup (dense C ws) (k+1) ||| (FourthQuotientCount.lookup (dense C ws) k <<< w)).testBit q = _
      have same := ih (k+1) q hk hq
      by_cases good : w ≤ H
      · simp only [FourthQuotientCount.newCell,if_pos good,Nat.testBit_lor,Nat.testBit_shiftLeft,same]
        by_cases le : w ≤ q
        · have below : q-w  ≤  H-w := by omega
          rw [FourthQuotientCount.trim_bit _ _ _ below,ih k (q-w) (by omega) (by omega)]
        · simp [le]
      · have below : ¬ w ≤ q := by omega
        simp [FourthQuotientCount.newCell,good,Nat.testBit_shiftLeft,below,same]


end FourthPaged


namespace FourthWindow

structure Window where
  offset : Nat
  bits : Nat

def empty : Window := ⟨0,0⟩
def expanded (x : Window) := x.bits <<< x.offset

def trim (x n : Nat) : Nat := if x >>> n = 0 then x else x % (1 <<< n)

def crop (x : Window) (hi : Nat) : Window := ⟨x.offset, trim x.bits (hi-x.offset)⟩

def shift (x : Window) (w : Nat) : Window := ⟨x.offset+w,x.bits⟩

def union (x y : Window) : Window :=
  if x.bits=0 then y else if y.bits=0 then x else
  let lo := min x.offset y.offset
  ⟨lo,(x.bits <<< (x.offset-lo)) ||| (y.bits <<< (y.offset-lo))⟩

def row (xs : List Window) (k : Nat) := xs[k]?.getD empty
def limit (xs : List Nat) (k : Nat) := xs[k]?.getD 0

def before (C w : Nat) (after : List Nat) :=
  (List.range (C+1)).map fun k => max (limit after k) (limit after (k+1)-w)

def next (w : Nat) (old : List Window) (after : List Nat) : Nat → Window
  | 0 => crop (row old 0) (limit after 0)
  | k+1 =>
    let hi := limit after (k+1)
    union (crop (row old (k+1)) hi) (crop (shift (row old k) w) hi)

def run (C : Nat) : List Nat → List Nat → List Window
  | [], _ => [⟨0,1⟩]
  | w::ws, after =>
    let old := run C ws (before C w after)
    (List.range (C+1)).map (next w old after)

def need (n k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,z)::xs => if j=k then max (n-z) (need n k xs) else need n k xs

def needs (n C : Nat) (opts : List (Nat × Nat)) := (List.range (C+1)).map fun k => need n k opts

def merged (pg : List Window) : List (Nat × Nat) → Window
  | [] => empty
  | (k,z)::xs => union (shift (row pg k) z) (merged pg xs)

def missingCount (w : Window) (n : Nat) :=
  let l := n-w.offset
  min n w.offset + FourthNative.countBits ((l+31)/32) (FourthNative.missing w.bits l)

def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  let pg := run C ws (needs n C opts)
  missingCount (merged pg opts) n

def forceNats {β : Type} : List Nat → List Nat → (List Nat → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x (fun v => forceNats xs (v::acc) cont)

def forceWindows {β : Type} : List Window → List Window → (List Window → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x.offset (fun lo => FourthPaged.forceNat x.bits
      (fun bits => forceWindows xs (⟨lo,bits⟩::acc) cont))

def strictRun {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, cont => cont [⟨0,1⟩]
  | w::ws, after, cont =>
    forceNats (before C w after) [] (fun prev => strictRun C ws prev (fun old =>
      forceWindows ((List.range (C+1)).map (next w old after)) [] cont))

def strictCount (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => strictRun C ws after
    (fun pg => forceWindows [merged pg opts] [] (fun xs => missingCount (row xs 0) n)))

def picks (r : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,e)::xs =>
    if (k+e)%240 = r then (k,(k+e)/240)::picks r xs else picks r xs

def lower (infty : Nat) (xs : List Nat) (k : Nat) := xs[k]?.getD infty

def lowerNext (infty C w : Nat) (xs : List Nat) := (List.range (C+1)).map fun k =>
  match k with
  | 0 => lower infty xs 0
  | i+1 => min (lower infty xs (i+1)) (lower infty xs i + w)

def lowers (infty C : Nat) : List Nat → List Nat
  | [] => [0]
  | w::ws => lowerNext infty C w (lowers infty C ws)

end FourthWindow


namespace FourthWindow

@[simp] theorem expand_empty : expanded empty = 0 := rfl
@[simp] theorem expand_shift (x : Window) (w : ℕ) : expanded (shift x w) = expanded x <<< w := by
  simp [expanded,shift,Nat.shiftLeft_add]

@[simp] theorem expand_union (x y : Window) : expanded (union x y) = expanded x ||| expanded y := by
  by_cases zeroX : x.bits=0
  · simp [union,zeroX,expanded]
  by_cases zeroY : y.bits=0
  · simp [union,zeroX,zeroY,expanded]
  simp only [union,zeroX,zeroY,if_false,expanded,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add]
  have a : x.offset - min x.offset y.offset + min x.offset y.offset = x.offset := Nat.sub_add_cancel (min_le_left ..)
  have b : y.offset - min x.offset y.offset + min x.offset y.offset = y.offset := Nat.sub_add_cancel (min_le_right ..)
  rw [a,b]

theorem trim_bit (x n q : ℕ) (h : q < n) : (trim x n).testBit q = x.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,h]

theorem crop_bit (x : Window) (n q : ℕ) (h : q < n) : (expanded (crop x n)).testBit q = (expanded x).testBit q := by
  simp only [expanded,crop,Nat.testBit_shiftLeft]
  by_cases b : x.offset ≤ q
  · simp [b, trim_bit x.bits (n-x.offset) (q-x.offset) (by omega)]
  · simp [b]

theorem before_get (c w : ℕ) (after : List ℕ) (k : ℕ) (hk : k ≤ c) :
    limit (before c w after) k = max (limit after k) (limit after (k+1)-w) := by
  have h : k < c+1 := by omega
  simp [limit,before,List.getElem?_range h]

theorem run_correct (c d : ℕ) (ws : List ℕ) (after : List ℕ) (k q : ℕ)
    (cd : c ≤ d) (hk : k ≤ c) (hq : q < limit after k) :
    (expanded (row (run c ws after) k)).testBit q = (FourthQuotientCount.lookup (FourthPaged.dense d ws) k).testBit q := by
  induction ws generalizing after k q with
  | nil => cases k <;> simp [run, FourthPaged.dense, row, FourthQuotientCount.lookup,expanded,empty]
  | cons w ws ih =>
    have h1 : k < c+1 := by omega
    have h2 : k < d+1 := by omega
    have old := ih (before c w after) k q hk (by rw [before_get _ _ _ _ hk]; omega)
    simp only [run,row,List.getElem?_map,List.getElem?_range h1,Option.map_some,Option.getD_some,
      FourthPaged.dense,FourthPaged.denseUp,FourthQuotientCount.lookup,List.getElem?_range h2]
    cases k with
    | zero =>
      change (expanded (crop _ _)).testBit q = _
      rw [crop_bit _ _ _ hq]
      exact old
    | succ k =>
      rw [next,expand_union, Nat.testBit_lor, crop_bit _ _ _ hq, crop_bit _ _ _ hq, expand_shift]
      change _ = (FourthQuotientCount.lookup (FourthPaged.dense d ws) (k+1) ||| FourthQuotientCount.lookup (FourthPaged.dense d ws) k <<< w).testBit q
      rw [Nat.testBit_lor,old,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
      by_cases bound : w ≤ q
      · have hk' : k ≤ c := by omega
        have hq' : q-w < limit (before c w after) k := by rw [before_get _ _ _ _ hk'];omega
        simp [bound,ih _ k (q-w) hk' hq']
      · simp [bound]

end FourthWindow


namespace FourthWindow

theorem forceNats_eq {β : Type} (xs acc : List ℕ) (cont : List ℕ → β) :
    forceNats xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceNats]
  | cons x xs ih => simp [forceNats,ih,List.append_assoc]

theorem forceWindows_eq {β : Type} (xs acc : List Window) (cont : List Window → β) :
    forceWindows xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceWindows]
  | cons x xs ih => simp [forceWindows,ih,List.append_assoc]

theorem strictRun_eq {β : Type} (C : ℕ) (ws : List ℕ) (after : List ℕ) (cont : List Window → β) :
    strictRun C ws after cont = cont (run C ws after) := by
  induction ws generalizing after cont with
  | nil => rfl
  | cons w ws ih => simp [strictRun,run,forceNats_eq,forceWindows_eq,ih]

theorem strictCount_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) :
    strictCount n c ws opts = count n c ws opts := by
  simp [strictCount,count,forceNats_eq,strictRun_eq,forceWindows_eq,row]

end FourthWindow


namespace FourthWinFast
open FourthWindow

def crop {β : Type} (w : Window) (n : Nat) (ret : Window → β) : β :=
  match w with
  | ⟨lo,x⟩ =>
    if n ≤ lo then ret ⟨lo,0⟩ else
    let width := n-lo
    if x >>> width = 0 then ret ⟨lo,x⟩ else
    FourthPaged.forceNat (x &&& ((1 <<< width)-1)) (fun v => ret ⟨lo,v⟩)

def unite {β : Type} (a b : Window) (ret : Window → β) : β :=
  match a,b with
  | ⟨s,x⟩,⟨t,y⟩ =>
    if x=0 then ret ⟨t,y⟩ else if y=0 then ret ⟨s,x⟩ else
    if s ≤ t then FourthPaged.forceNat (x ||| (y <<< (t-s))) (fun z => ret ⟨s,z⟩)
    else FourthPaged.forceNat ((x <<< (s-t)) ||| y) (fun z => ret ⟨t,z⟩)

def cell {β : Type} (w : Nat) (old : List Window) (after : List Nat) : Nat → (Window → β) → β
  | 0, ret => crop (row old 0) (limit after 0) ret
  | k+1, ret =>
    let hi := limit after (k+1)
    crop (row old (k+1)) hi (fun x => crop (shift (row old k) w) hi (fun y => unite x y ret))

def build {β : Type} (w : Nat) (old : List Window) (after : List Nat) : List Nat → List Window → (List Window → β) → β
  | [], acc, ret => ret acc.reverse
  | i::is, acc, ret => cell w old after i (fun a => build w old after is (a::acc) ret)

def table {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret [⟨0,1⟩]
  | w::ws, after, ret => forceNats (before C w after) [] (fun prev => table C ws prev (fun old => build w old after (List.range (C+1)) [] ret))

def pop (len x : Nat) :=
  FourthPaged.forceNat (FourthNative.missing x len) (fun holes =>
    FourthPaged.forceNat (((1 <<< (32*((len+31)/32)))-1)/4294967295) (fun mask =>
      FourthPaged.strictSum (fun i => ((holes >>> i) &&& mask) % 4294967295) (List.range 32) 0))

def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => table C ws after (fun pg =>
    forceWindows [merged pg opts] [] (fun xs =>
      let a := row xs 0
      min n a.offset + pop (n-a.offset) a.bits)))

end FourthWinFast


namespace FourthWinFast
open FourthWindow

theorem trim_zero (x : ℕ) : trim x 0 = 0 := by
  by_cases h : x=0 <;> simp [trim,h,Nat.mod_one]

@[simp] theorem crop_eq {β : Type} (a : Window) (n : ℕ) (ret : Window → β) : crop a n ret = ret (FourthWindow.crop a n) := by
  obtain ⟨lo,x⟩ := a
  by_cases h : n ≤ lo
  · simp [crop,FourthWindow.crop,h,Nat.sub_eq_zero_of_le h,trim_zero]
  · by_cases t : x >>> (n-lo) = 0
    · simp [crop,FourthWindow.crop,trim,h,t]
    · simp [crop,FourthWindow.crop,trim,h,t,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

@[simp] theorem unite_eq {β : Type} (a b : Window) (ret : Window → β) : unite a b ret = ret (union a b) := by
  obtain ⟨s,x⟩ := a; obtain ⟨t,y⟩ := b
  by_cases l : x=0
  · simp [unite,union,l]
  by_cases r : y=0
  · simp [unite,union,l,r]
  by_cases eq : s ≤ t
  · simp [unite,union,l,r,eq,min_eq_left eq]
  · simp [unite,union,l,r,eq,min_eq_right (by omega : t ≤ s)]

@[simp] theorem cell_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (k : ℕ) (ret : Window → β) :
    cell w old after k ret = ret (next w old after k) := by
  cases k <;> simp [cell,next]

theorem build_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (inds : List ℕ) (acc : List Window) (ret : List Window → β) :
    build w old after inds acc ret = ret (acc.reverse ++ inds.map (next w old after)) := by
  induction inds generalizing acc with
  | nil => simp [build]
  | cons i is ih => simp [build,ih,List.append_assoc]

theorem table_eq {β : Type} (c : ℕ) (ws after : List ℕ) (ret : List Window → β) :
    table c ws after ret = ret (run c ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [table,run,forceNats_eq,ih,build_eq]

theorem pop_eq (l x : ℕ) : pop l x = FourthNative.countBits ((l+31)/32) (FourthNative.missing x l) := by
  simp [pop,FourthNative.countBits,FourthNative.sumN,FourthPaged.strictSum_eq]

theorem count_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) : count n c ws opts = FourthWindow.strictCount n c ws opts := by
  simp [count,FourthWindow.strictCount_eq,FourthWindow.count,forceNats_eq,table_eq,forceWindows_eq,row,pop_eq,missingCount]

end FourthWinFast

namespace FourthWindow
open Finset

def rawMerge (v : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,z)::xs => (v k <<< z) ||| rawMerge v xs

theorem need_member (n k z : ℕ) (opts : List (ℕ × ℕ)) (mem : (k,z) ∈ opts) : n-z ≤ need n k opts := by
  induction opts with
  | nil => simp at mem
  | cons o os ih =>
    obtain ⟨j,e⟩ := o
    simp only [List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | mem
    · simp [need]
    · by_cases h : j=k <;> simp [need,h,ih mem]

theorem need_get (n c k : ℕ) (opts : List (ℕ × ℕ)) (hc : k ≤ c) : limit (needs n c opts) k = need n k opts := by
  have h : k < c+1 := by omega
  simp [limit,needs,List.getElem?_range h]

theorem merged_bit (pg : List Window) (v : ℕ → ℕ) (opts : List (ℕ × ℕ)) (n q : ℕ) (bound : q < n)
    (ok : ∀ k z, (k,z) ∈ opts → ∀ t, t < n-z → (expanded (row pg k)).testBit t = (v k).testBit t) :
    (expanded (merged pg opts)).testBit q = (rawMerge v opts).testBit q := by
  induction opts with
  | nil => simp [merged,rawMerge]
  | cons o os ih =>
    obtain ⟨k,z⟩ := o
    have tail := ih (fun a b hab => ok a b (List.mem_cons_of_mem _ hab))
    simp only [merged,rawMerge,expand_union,expand_shift,Nat.testBit_lor,Nat.testBit_shiftLeft,tail]
    by_cases inside : z ≤ q
    · have lt : q-z < n-z := by omega
      simp [inside,ok k z (by simp) (q-z) lt]
    · simp [inside]

theorem run_merged (c d n q : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (bound : q < n) (cd : c ≤ d)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) :
    (expanded (merged (run c ws (needs n c opts)) opts)).testBit q =
      (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense d ws)) opts).testBit q := by
  apply merged_bit _ _ _ n q bound
  intro k z mem t ht
  have hk := ks k z mem
  apply run_correct _ _ _ _ _ _ cd hk
  rw [need_get _ _ _ _ hk]
  exact lt_of_lt_of_le ht (need_member n k z opts mem)


theorem missing_eq (x : Window) (n : ℕ) (small : (n+31)/32 < 4294967295) :
    missingCount x n = ∑ q ∈ range n, (if (expanded x).testBit q = false then 1 else 0 : ℕ) := by
  rw [missingCount,FourthNative.bits_eq]
  change min n x.offset + FourthPop.fastCount ((n-x.offset+31)/32) (FourthAssembly.missing x.bits (n-x.offset)) = _
  rw [FourthAssembly.missing_count _ _ _ (by omega) (by omega)]
  by_cases h : x.offset ≤ n
  · rw [min_eq_right h]
    have splitLen : n = x.offset + (n-x.offset) := by omega
    conv_rhs => rw [splitLen, Finset.sum_range_add]
    have left : (∑ q ∈ range x.offset, (if (expanded x).testBit q = false then 1 else 0 : ℕ)) = x.offset := by
      calc
        _ = ∑ _q ∈ range x.offset, (1:ℕ) := by
          apply sum_congr rfl
          intro q hq
          have lo : ¬ x.offset ≤ q := by simpa using mem_range.mp hq
          simp [expanded,Nat.testBit_shiftLeft,lo]
        _ = _ := by simp
    rw [left]
    simp [expanded,Nat.testBit_shiftLeft]
  · have h' : n ≤ x.offset := by omega
    rw [min_eq_left h',Nat.sub_eq_zero_of_le h']
    simp only [range_zero,filter_empty,card_empty,Nat.add_zero]
    symm
    calc
      _ = ∑ _q ∈ range n, (1:ℕ) := by
        apply sum_congr rfl
        intro q hq
        have v := mem_range.mp hq
        have lo : ¬ x.offset ≤ q := by omega
        simp [expanded,Nat.testBit_shiftLeft,lo]
      _ = _ := by simp


end FourthWindow


namespace FourthLowEight
abbrev weights : List Nat := [14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tally : FourthWinFast.count 15976560 8 weights [(8,0)] = 749106 := by decide +kernel
end FourthLowEight

namespace NoeLowTally
open Finset FourthQuotientCount FourthWindow FourthPaged

def primes : List ℕ := [241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]

def weight (p : ℕ) := p^4/240

private theorem list_exact (C H : ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    ExactRows weight xs.toFinset C H (limited C H (xs.map weight)) := by
  induction xs with
  | nil => simpa [limited] using start_exact weight C H
  | cons p ps ih =>
    have pair := List.nodup_cons.mp nd
    rw [List.toFinset_cons, List.map_cons, limited]
    exact advance_exact (ih pair.2) (by simpa using pair.1)

private theorem primes_exact :
    primes.toFinset = (range 250).filter (fun p => p.Prime ∧ 7 ≤ p) := by
  decide +kernel

private theorem eight_iff (q : ℕ) (hq : q < 15976560) :
    (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
      (∑ p ∈ s, p^4/240) = q) ↔ Reach weight primes.toFinset 8 q := by
  rw [primes_exact]
  constructor
  · rintro ⟨s, pr, count, total⟩
    refine ⟨s, ?_, count, total⟩
    intro p hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, pr p hp⟩
    have contribution := single_le_sum (f := fun p : ℕ => p^4/240) (fun j _ => Nat.zero_le _) hp
    rw [total] at contribution
    by_contra high
    have lower := Nat.pow_le_pow_left (show 250 ≤ p by omega) 4
    have lowerDiv : 250^4/240 ≤ p^4/240 := Nat.div_le_div_right lower
    norm_num at lowerDiv
    omega
  · rintro ⟨s, sub, count, total⟩
    exact ⟨s, fun p hp => (mem_filter.mp (sub hp)).2, count, total⟩

private theorem certified :
    ((range 15976560).filter (fun q =>
      ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = 8 ∧
        (∑ p ∈ s, p^4/240) = q)).card = 749106 := by
  classical
  rw [← FourthLowEight.tally, FourthWinFast.count_eq, strictCount_eq, count]
  rw [missing_eq _ _ (by decide), card_filter]
  symm
  apply sum_congr rfl
  intro q hq
  have below := mem_range.mp hq
  have ws : primes.map weight = FourthLowEight.weights := by decide +kernel
  have exactBit :=
    list_exact 8 15976559 primes (by decide +kernel) 8 q (by decide) (by omega)
  rw [ws] at exactBit
  have cardBounds : ∀ k z : ℕ, (k,z) ∈ ([(8,0)] : List (ℕ × ℕ)) → k ≤ 8 := by
    intro k z h
    simpa using (show k = 8 ∧ z = 0 from by simpa using h).1.le
  rw [run_merged 8 8 15976560 q _ _ below (by decide) cardBounds]
  simp [rawMerge]
  rw [FourthPaged.dense_limited 8 15976559 _ 8 q (by decide) (by omega)]
  have hit := (eight_iff q below).trans exactBit.symm
  by_cases h : (lookup (limited 8 15976559 FourthLowEight.weights) 8).testBit q = true
  · simp [h, hit]
  · have z : (lookup (limited 8 15976559 FourthLowEight.weights) 8).testBit q = false :=
      Bool.eq_false_iff.mpr h
    simp [h, z, hit]

end NoeLowTally


namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1

private theorem reach_to_eight {q : ℕ} (h : FourthRep.Reach 8 q) : Eight q := by
  obtain ⟨s,sub,card,eq⟩ := h
  refine ⟨s, ?_, card, eq⟩
  intro p hp
  have good := (Finset.mem_filter.mp (sub hp)).2
  exact ⟨good.2,good.1⟩

set_option maxRecDepth 100000 in
private theorem prefix_minimum :
    (FourthRep.primes 170).card = 36 ∧
      (∑ p ∈ FourthRep.primes 170, FourthRep.weight p) = 22486799 := by
  decide +kernel

private theorem low_card {k q : ℕ} (h : FourthRep.Reach k q) (lim : q < 15976562) : k < 56 := by
  obtain ⟨s,sub,card,eq⟩ := h
  by_contra large
  have left (p : ℕ) (hp : p ∈ FourthRep.primes 170) : FourthRep.weight p ≤ FourthRep.weight 170 := by
    have small := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 4)
  have right (p : ℕ) (hp : p ∈ s \ FourthRep.primes 170) : FourthRep.weight 170 ≤ FourthRep.weight p := by
    have mem := Finset.mem_sdiff.mp hp
    have good := (Finset.mem_filter.mp (sub mem.1)).2
    have bound : 170 ≤ p := by
      by_contra small
      exact mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), good⟩)
    exact Nat.div_le_div_right (Nat.pow_le_pow_left bound 4)
  have bound : (FourthRep.primes 170).card ≤ s.card := by rw [prefix_minimum.1]; omega
  have contradiction := FourthRep.minimum_sum (FourthRep.primes 170) s FourthRep.weight
    (FourthRep.weight 170) left right bound
  rw [prefix_minimum.2,eq] at contradiction
  omega

private theorem low_classification : H1 := by
  constructor
  · intro q hq
    constructor
    · intro rep
      have top : 240*q+89 ≤ FourthRep.B := by omega
      obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff top).mp rep
      have small : t < 15976562 := by omega
      have card := low_card found small
      simp only [FourthRep.offsets, Finset.mem_insert, Finset.mem_singleton] at he
      have same : k = 8 ∧ t = q := by
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      obtain ⟨rfl,rfl⟩ := same
      exact reach_to_eight found
    · exact rep89 q
  · intro q hq
    constructor
    · intro rep
      have top : 240*q+153 ≤ FourthRep.B := by omega
      obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff top).mp rep
      have small : t < 15976562 := by omega
      have card := low_card found small
      simp only [FourthRep.offsets, Finset.mem_insert, Finset.mem_singleton] at he
      have same : k = 8 ∧ q = t + 2 := by
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      obtain ⟨rfl,rfl⟩ := same
      exact ⟨by omega, by simpa using reach_to_eight found⟩
    · rintro ⟨two, h⟩
      have eq : q-2+2=q := by omega
      simpa only [eq] using rep153 (q-2) h

section
open Finset FourthQuotientCount
open FourthQuotientCount.DAG.Audit.Data

set_option maxRecDepth 20000 in
private theorem indexed_primes (i : ℕ) (hi : i < 132) :
    (atPrime i).Prime ∧ 7 ≤ atPrime i := by
  have checked : (List.range 132).all (fun j => decide ((atPrime j).Prime ∧ 7 ≤ atPrime j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr hi))

set_option maxRecDepth 20000 in
private theorem indexed_prime_unique (i j : ℕ) (hi : i < 132) (hj : j < 132)
    (eq : atPrime i = atPrime j) : i = j := by
  have checked : (List.range 131).all (fun k => decide (atPrime k < atPrime (k+1))) = true := by
    decide +kernel
  have mono : StrictMono (fun k : Fin 132 => atPrime k.val) :=
    Fin.strictMono_iff_lt_succ.mpr fun k =>
      of_decide_eq_true (List.all_eq_true.mp checked k.val (List.mem_range.mpr k.isLt))
  have same : (⟨i,hi⟩ : Fin 132) = ⟨j,hj⟩ := mono.injective eq
  exact congrArg Fin.val same

private theorem indexed_to_eight (q : ℕ) (h : Reach weight (range 132) 8 q) : Eight q := by
  obtain ⟨s,sub,card,eq⟩ := h
  have bound (i : ℕ) (hi : i ∈ s) : i < 132 := mem_range.mp (sub hi)
  have injective (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (same : atPrime i = atPrime j) : i = j :=
    indexed_prime_unique i j (bound i hi) (bound j hj) same
  refine ⟨s.image atPrime, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact indexed_primes i (bound i hi)
  · rw [card_image_of_injOn (by intro i hi j hj; exact injective i hi j hj), card]
  · rw [sum_image injective]
    exact eq

private theorem central_coverage : H3 := by
  intro q lo hi
  obtain ⟨s,sub,card,eq⟩ := CentralPair.prefix72 q lo hi
  exact indexed_to_eight q ⟨s, sub.trans (range_mono (by decide : 72 ≤ 132)), card, eq⟩

private theorem late_coverage : H4 := by
  intro q lo hi
  exact indexed_to_eight q (FourthExchange.LowBlocks.all_remaining q (by omega) hi)

end

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H4 := by
  exact OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1.main
    OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1.low_classification
    NoeLowTally.certified
    OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1.central_coverage
    OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H4_R1.late_coverage
