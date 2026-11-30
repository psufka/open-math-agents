import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq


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

namespace FourthQuotientCount.DAG.Audit.Data
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data
namespace MixedEightIndex
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

private theorem primeImageGood0 :
    ∀ i ∈ range 12,
      atPrime (0+i) < 764 ∧ 7 ≤ atPrime (0+i) ∧ (atPrime (0+i)).Prime := by
  decide +kernel

private theorem primeImageGood12 :
    ∀ i ∈ range 12,
      atPrime (12+i) < 764 ∧ 7 ≤ atPrime (12+i) ∧ (atPrime (12+i)).Prime := by
  decide +kernel

private theorem primeImageGood24 :
    ∀ i ∈ range 12,
      atPrime (24+i) < 764 ∧ 7 ≤ atPrime (24+i) ∧ (atPrime (24+i)).Prime := by
  decide +kernel

private theorem primeImageGood36 :
    ∀ i ∈ range 12,
      atPrime (36+i) < 764 ∧ 7 ≤ atPrime (36+i) ∧ (atPrime (36+i)).Prime := by
  decide +kernel

private theorem primeImageGood48 :
    ∀ i ∈ range 12,
      atPrime (48+i) < 764 ∧ 7 ≤ atPrime (48+i) ∧ (atPrime (48+i)).Prime := by
  decide +kernel

private theorem primeImageGood60 :
    ∀ i ∈ range 12,
      atPrime (60+i) < 764 ∧ 7 ≤ atPrime (60+i) ∧ (atPrime (60+i)).Prime := by
  decide +kernel

private theorem primeImageGood72 :
    ∀ i ∈ range 12,
      atPrime (72+i) < 764 ∧ 7 ≤ atPrime (72+i) ∧ (atPrime (72+i)).Prime := by
  decide +kernel

private theorem primeImageGood84 :
    ∀ i ∈ range 12,
      atPrime (84+i) < 764 ∧ 7 ≤ atPrime (84+i) ∧ (atPrime (84+i)).Prime := by
  decide +kernel

private theorem primeImageGood96 :
    ∀ i ∈ range 12,
      atPrime (96+i) < 764 ∧ 7 ≤ atPrime (96+i) ∧ (atPrime (96+i)).Prime := by
  decide +kernel

private theorem primeImageGood108 :
    ∀ i ∈ range 12,
      atPrime (108+i) < 764 ∧ 7 ≤ atPrime (108+i) ∧ (atPrime (108+i)).Prime := by
  decide +kernel

private theorem primeImageGood120 :
    ∀ i ∈ range 12,
      atPrime (120+i) < 764 ∧ 7 ≤ atPrime (120+i) ∧ (atPrime (120+i)).Prime := by
  decide +kernel

private theorem primeImageGood (i : ℕ) (hi : i < 132) :
    atPrime i < 764 ∧ 7 ≤ atPrime i ∧ (atPrime i).Prime := by
  by_cases next0 : i < 12
  · have h := primeImageGood0 (i-0) (mem_range.mpr (by omega))
    rwa [show 0+(i-0)=i by omega] at h
  by_cases next12 : i < 24
  · have h := primeImageGood12 (i-12) (mem_range.mpr (by omega))
    rwa [show 12+(i-12)=i by omega] at h
  by_cases next24 : i < 36
  · have h := primeImageGood24 (i-24) (mem_range.mpr (by omega))
    rwa [show 24+(i-24)=i by omega] at h
  by_cases next36 : i < 48
  · have h := primeImageGood36 (i-36) (mem_range.mpr (by omega))
    rwa [show 36+(i-36)=i by omega] at h
  by_cases next48 : i < 60
  · have h := primeImageGood48 (i-48) (mem_range.mpr (by omega))
    rwa [show 48+(i-48)=i by omega] at h
  by_cases next60 : i < 72
  · have h := primeImageGood60 (i-60) (mem_range.mpr (by omega))
    rwa [show 60+(i-60)=i by omega] at h
  by_cases next72 : i < 84
  · have h := primeImageGood72 (i-72) (mem_range.mpr (by omega))
    rwa [show 72+(i-72)=i by omega] at h
  by_cases next84 : i < 96
  · have h := primeImageGood84 (i-84) (mem_range.mpr (by omega))
    rwa [show 84+(i-84)=i by omega] at h
  by_cases next96 : i < 108
  · have h := primeImageGood96 (i-96) (mem_range.mpr (by omega))
    rwa [show 96+(i-96)=i by omega] at h
  by_cases next108 : i < 120
  · have h := primeImageGood108 (i-108) (mem_range.mpr (by omega))
    rwa [show 108+(i-108)=i by omega] at h
  have h := primeImageGood120 (i-120) (mem_range.mpr (by omega))
  rwa [show 120+(i-120)=i by omega] at h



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

set_option maxRecDepth 20000 in
theorem indexed_to_reach (k q : ℕ) (h : Reach weight (range 132) k q) : FourthRep.Reach k q := by
  obtain ⟨s,sub,card,eq⟩ := h
  have bound (i : ℕ) (hi : i ∈ s) : i < 132 := mem_range.mp (sub hi)
  have injective (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (same : atPrime i = atPrime j) : i = j :=
    indexed_prime_unique i j (bound i hi) (bound j hj) same
  refine ⟨s.image atPrime, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨below, large, prime⟩ := primeImageGood i (bound i hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr below,large,prime⟩
  · rw [card_image_of_injOn (by intro i hi j hj; exact injective i hi j hj), card]
  · rw [sum_image injective]
    exact eq

end MixedEightIndex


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

def v67_5 := clip (mixPlain v66_5 v66_4 (wt 66)) 69846119

theorem h67_5 : CellOK wt 67 5 v67_5 := cell_cut (cell_step_plain wt 66 4 v66_5 v66_4 h66_5 h66_4) 69846119

def v67_6 := clip (mixPlain v66_6 v66_5 (wt 66)) 139055753

theorem h67_6 : CellOK wt 67 6 v67_6 := cell_cut (cell_step_plain wt 66 5 v66_6 v66_5 h66_6 h66_5) 139055753

def v67_7 := clip (mixPlain v66_7 v66_6 (wt 66)) 203753265

theorem h67_7 : CellOK wt 67 7 v67_7 := cell_cut (cell_step_plain wt 66 6 v66_7 v66_6 h66_7 h66_6) 203753265

def v67_8 := clip (mixPlain v66_8 v66_7 (wt 66)) 220000000

theorem h67_8 : CellOK wt 67 8 v67_8 := cell_cut (cell_step_plain wt 66 7 v66_8 v66_7 h66_8 h66_7) 220000000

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

def v69_5 := clip (mixPlain v68_5 0 (wt 68)) 47511576

theorem h69_5 : CellOK wt 69 5 v69_5 := cell_cut (cell_step_plain wt 68 4 v68_5 0 h68_5 (cell_empty wt 68 4)) 47511576

def v69_6 := clip (mixPlain v68_6 v68_5 (wt 68)) 128165237

theorem h69_6 : CellOK wt 69 6 v69_6 := cell_cut (cell_step_plain wt 68 5 v68_6 v68_5 h68_6 h68_5) 128165237

def v69_7 := clip (mixPlain v68_7 v68_6 (wt 68)) 203753265

theorem h69_7 : CellOK wt 69 7 v69_7 := cell_cut (cell_step_plain wt 68 6 v68_7 v68_6 h68_7 h68_6) 203753265

def v69_8 := clip (mixPlain v68_8 v68_7 (wt 68)) 220000000

theorem h69_8 : CellOK wt 69 8 v69_8 := cell_cut (cell_step_plain wt 68 7 v68_8 v68_7 h68_8 h68_7) 220000000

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

def v71_7 := clip (mixPlain v70_7 v70_6 (wt 70)) 203753265

theorem h71_7 : CellOK wt 71 7 v71_7 := cell_cut (cell_step_plain wt 70 6 v70_7 v70_6 h70_7 h70_6) 203753265

def v71_8 := clip (mixPlain v70_8 v70_7 (wt 70)) 220000000

theorem h71_8 : CellOK wt 71 8 v71_8 := cell_cut (cell_step_plain wt 70 7 v70_8 v70_7 h70_8 h70_7) 220000000

def v72_8 : ℕ := eval% (clip (mixPlain v71_8 v71_7 (wt 71)) 220000000)

theorem h72_8 : CellOK wt 72 8 v72_8 := by
  have checked : v72_8 = clip (mixPlain v71_8 v71_7 (wt 71)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 71 7 v71_8 v71_7 h71_8 h71_7) 220000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_72_8_15976560 : Good wt ⟨72,8,15976560,220000000⟩ := cell_band h72_8 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central

namespace Tail85
open FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data
def b865 : Band := ⟨72,8,15976560,220000000⟩
theorem g865 : Good weight b865 := Central.actual_72_8_15976560
def b11472 : Band := ⟨72,64,887161744,1091185184⟩
set_option maxRecDepth 20000 in
private theorem bind11472 : b11472 = flip weight b865 := by decide +kernel
theorem g11472 : Good weight b11472 := by rw [bind11472]; exact flip_good g865
def b11609 : Band := ⟨73,65,976818672,1180842112⟩
set_option maxRecDepth 20000 in
private theorem bind11609 : b11609 = move weight b11472 73 := by decide +kernel
theorem g11609 : Good weight b11609 := by rw [bind11609]; exact move_good g11472 73
def b11744 : Band := ⟨74,66,1072227193,1276250633⟩
set_option maxRecDepth 20000 in
private theorem bind11744 : b11744 = move weight b11609 74 := by decide +kernel
theorem g11744 : Good weight b11744 := by rw [bind11744]; exact move_good g11609 74
def b11877 : Band := ⟨75,67,1175729680,1379753120⟩
set_option maxRecDepth 20000 in
private theorem bind11877 : b11877 = move weight b11744 75 := by decide +kernel
theorem g11877 : Good weight b11877 := by rw [bind11877]; exact move_good g11744 75
def b12008 : Band := ⟨76,68,1283467020,1487490460⟩
set_option maxRecDepth 20000 in
private theorem bind12008 : b12008 = move weight b11877 76 := by decide +kernel
theorem g12008 : Good weight b12008 := by rw [bind12008]; exact move_good g11877 76
def b12137 : Band := ⟨77,69,1400062574,1604086014⟩
set_option maxRecDepth 20000 in
private theorem bind12137 : b12137 = move weight b12008 77 := by decide +kernel
theorem g12137 : Good weight b12137 := by rw [bind12137]; exact move_good g12008 77
set_option maxRecDepth 20000 in
private theorem tail_limit :
    b12137.n ≤ 132 ∧ b12137.k = 69 ∧ b12137.lo ≤ 1400062574 ∧ 1417710523 ≤ b12137.hi := by
  decide +kernel

end Tail85

open FourthQuotientCount.DAG.Audit.Data

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro q lo hi
  obtain ⟨inside, card, lower, upper⟩ := Tail85.tail_limit
  have indexed := Tail85.g12137 q (lower.trans lo) (by omega)
  rw [card] at indexed
  have onPrimes := MixedEightIndex.indexed_to_reach 69 q
    (FourthQuotientCount.DAG.on_larger_prefix inside indexed)
  change FourthRep.BRep (240*q+85)
  have cap : 240*q+85 ≤ FourthRep.B := by
    change 240*q+85 ≤ 340250525752
    omega
  have quotient : q ≤ FourthRep.B/240 := by
    change q ≤ 1417710523
    omega
  exact (FourthRep.rep_iff cap).mpr
    ⟨16,by decide,69,by decide,q,quotient,by omega,onPrimes⟩
