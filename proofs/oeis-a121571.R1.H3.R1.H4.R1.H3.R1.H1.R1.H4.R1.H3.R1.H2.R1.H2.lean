import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace Sparse148Arithmetic
open Finset
open scoped Classical

def sums : List ℕ → ℕ → List ℕ
  | [], 0 => [0]
  | [], _+1 => []
  | _::_, 0 => [0]
  | w::ws,k+1 => sums ws (k+1) ++ (sums ws k).map (·+w)

def clipped : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | w::ws, k+1, lo, hi =>
    clipped ws (k+1) lo hi ++
      (if w<hi then (clipped ws k (lo-w) (hi-w)).map (·+w) else [])

theorem clipped_iff (ws : List ℕ) (k lo hi q : ℕ) :
    q∈clipped ws k lo hi ↔ lo≤q ∧ q<hi ∧ q∈sums ws k := by
  induction ws generalizing k lo hi q with
  | nil =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k => simp [clipped,sums]
  | cons w ws ih =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k =>
      simp only [clipped,sums,List.mem_append,List.mem_map,ih]
      by_cases valid : w<hi
      · simp only [if_pos valid,List.mem_map,ih]
        constructor
        · rintro (⟨low,up,old⟩ | ⟨v,⟨low,up,found⟩,eq⟩)
          · exact ⟨low,up,Or.inl old⟩
          · exact ⟨by omega,by omega,Or.inr ⟨v,found,eq⟩⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact Or.inl ⟨low,up,old⟩
          · exact Or.inr ⟨v,⟨by omega,by omega,hit⟩,eq⟩
      · simp only [if_neg valid,List.not_mem_nil,or_false]
        constructor
        · rintro ⟨low,up,old⟩
          exact ⟨low,up,Or.inl old⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact ⟨low,up,old⟩
          · omega


def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240

theorem sums_eq (indices : List ℕ) (w : ℕ → ℕ) (k : ℕ) :
    sums (indices.map w) k = (indices.sublistsLen k).map (fun s => (s.map w).sum) := by
  induction indices generalizing k with
  | nil =>
    cases k <;> simp [sums,List.sublistsLen_zero,List.sublistsLen_succ_nil]
  | cons i is ih =>
    cases k with
    | zero => simp [sums,List.sublistsLen_zero]
    | succ k =>
      simp [sums,List.sublistsLen_succ_cons,ih,List.map_append,List.map_map,
        Function.comp_def,Nat.add_comm]

def lowValues (a b : ℕ) :=
  (clipped ((List.range 89).map v) 3 (a-2) (b-2)).map (·+2)

private def highValues (a b : ℕ) :=
  (List.range 8).flatMap (fun k =>
    let ups := (List.range' 51 22).map (fun i => v i - v 50)
    let downs := (List.range 51).map (fun i => v 50 - v i)
    (sums ups k).flatMap (fun u =>
      if u < b-156659319 then
        (clipped downs k (a-(156659319+u)) (b-(156659319+u))).map (fun d => 156659319+d+u)
      else []))

def low (q : ℕ) : Prop := ∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2
def high (q : ℕ) : Prop := ∃ k ≤ 7, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum

theorem low_mem (a b q : ℕ) (lo2 : 2 ≤ a) :
    q ∈ lowValues a b ↔ (a ≤ q ∧ q < b) ∧ low q := by
  simp only [lowValues, List.mem_map, clipped_iff, sums_eq, low]
  constructor
  · rintro ⟨x,⟨lo,hi,t,mem,eq⟩,qeq⟩
    exact ⟨⟨by omega,by omega⟩,t,mem,by omega⟩
  · rintro ⟨⟨lo,hi⟩,t,mem,eq⟩
    exact ⟨q-2,⟨by omega,by omega,t,mem,by omega⟩,by omega⟩

private theorem high_mem (a b q : ℕ) :
    q ∈ highValues a b ↔ (a ≤ q ∧ q < b) ∧ high q := by
  simp only [highValues,List.mem_flatMap,List.mem_range,sums_eq,List.mem_map,high]
  constructor
  · rintro ⟨k,hk,u,⟨y,hy,uy⟩,found⟩
    split at found
    · obtain ⟨d,hd,eq⟩ := List.mem_map.mp found
      rw [clipped_iff,sums_eq,List.mem_map] at hd
      obtain ⟨lo,hi,x,hx,xd⟩ := hd
      exact ⟨⟨by omega,by omega⟩,k,by omega,x,hx,y,hy,by omega⟩
    · exact False.elim (List.not_mem_nil found)
  · rintro ⟨⟨lo,hi⟩,k,hk,x,hx,y,hy,eq⟩
    let d := (x.map (fun i => v 50-v i)).sum
    let u := (y.map (fun i => v i-v 50)).sum
    have total : q = 156659319+d+u := eq
    refine ⟨k,by omega,u,⟨y,hy,rfl⟩,?_⟩
    rw [if_pos (show u < b-156659319 by omega)]
    apply List.mem_map.mpr
    refine ⟨d,?_ ,total.symm⟩
    rw [clipped_iff,sums_eq,List.mem_map]
    exact ⟨by omega,by omega,x,hx,rfl⟩

private def smallCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ∈ xs then smallCount xs else smallCount xs + 1

private theorem smallCount_eq (xs : List ℕ) : smallCount xs = xs.toFinset.card := by
  induction xs with
  | nil => simp [smallCount]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have mem : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      simp [smallCount, h, ih, Finset.insert_eq_of_mem mem]
    · have absent : x ∉ xs.toFinset := fun m => h (List.mem_toFinset.mp m)
      simp [smallCount, h, ih, Finset.card_insert_of_notMem absent]

private def half (k : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => x.testBit k == b

private theorem half_mem (k : ℕ) (b : Bool) (xs : List ℕ) (x : ℕ) :
    x ∈ (half k b xs).toFinset ↔ x ∈ xs ∧ x.testBit k = b := by
  simp [half]

def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
  induction k generalizing xs with
  | zero => exact smallCount_eq xs
  | succ k ih =>
    have disj : Disjoint (half k false xs).toFinset (half k true xs).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have l := ((half_mem k false xs x).mp hl).2
      have r := ((half_mem k true xs x).mp hr).2
      simp [l] at r
    have cover : (half k false xs).toFinset ∪ (half k true xs).toFinset = xs.toFinset := by
      ext x
      rw [Finset.mem_union, half_mem, half_mem, List.mem_toFinset]
      cases x.testBit k <;> simp
    change tally k (half k false xs) + tally k (half k true xs) = _
    rw [ih, ih, ← Finset.card_union_of_disjoint disj, cover]



end Sparse148Arithmetic
namespace AbsenceRows

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

def trim (v cap : ℕ) := if v >>> (cap + 1) = 0 then v else v % (1 <<< (cap + 1))

theorem trim_bit (v cap q : ℕ) (inside : q≤cap) : (trim v cap).testBit q=v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,show q<cap+1 by omega]

end AbsenceRows
namespace CappedRows

abbrev capAt (caps : List ℕ) (k : ℕ) := AbsenceRows.lookup caps k

private def cell (caps : List ℕ) (w : ℕ) (state : List ℕ) : ℕ → ℕ
  | 0 => AbsenceRows.lookup state 0
  | k+1 =>
    let bound := capAt caps (k+1)
    if w≤bound then AbsenceRows.lookup state (k+1) |||
      (AbsenceRows.trim (AbsenceRows.lookup state k) (bound-w) <<< w)
    else AbsenceRows.lookup state (k+1)

private def advance (rank : ℕ) (caps : List ℕ) (w : ℕ) (state : List ℕ) : List ℕ :=
  (List.range (rank+1)).map (cell caps w state)

def run (rank : ℕ) (caps : List ℕ) (state : List ℕ) (ws : List ℕ) : List ℕ :=
  ws.foldl (fun table w => advance rank caps w table) state

private def forceNat {α : Type} (x : ℕ) (cont : ℕ → α) : α :=
  match x with
  | 0 => cont 0
  | n + 1 => cont (n + 1)

@[simp] private theorem forceNat_eq {α : Type} (x : ℕ) (cont : ℕ → α) :
    forceNat x cont = cont x := by
  cases x <;> rfl

private def forceRows : List ℕ → List ℕ → (List ℕ → List ℕ) → List ℕ
  | [], acc, cont => cont acc.reverse
  | row :: rows, acc, cont => forceNat row (fun value => forceRows rows (value :: acc) cont)

private theorem forceRows_eq (rows acc : List ℕ) (cont : List ℕ → List ℕ) :
    forceRows rows acc cont = cont (acc.reverse ++ rows) := by
  induction rows generalizing acc with
  | nil => simp [forceRows]
  | cons row rows ih => simp [forceRows, ih, List.append_assoc]

def runStrict (rank : ℕ) (caps : List ℕ) (state : List ℕ) (work : List ℕ) : List ℕ :=
  match work with
  | [] => state
  | w :: rest =>
    forceRows (advance rank caps w state) [] (fun next => runStrict rank caps next rest)
termination_by structural work

theorem runStrict_eq (rank : ℕ) (caps state work : List ℕ) :
    runStrict rank caps state work = run rank caps state work := by
  induction work generalizing state with
  | nil => rfl
  | cons w rest ih =>
    rw [runStrict, forceRows_eq, List.reverse_nil, List.nil_append, ih]
    rfl

def Exact (rank : ℕ) (caps state ws : List ℕ) : Prop :=
  ∀ k≤rank, ∀ q≤capAt caps k, (AbsenceRows.lookup state k).testBit q=true ↔ q∈Sparse148Arithmetic.sums ws k

def Decreasing (rank : ℕ) (caps : List ℕ) : Prop :=
  ∀ k∈Finset.range rank, capAt caps (k+1) ≤ capAt caps k

theorem base (rank : ℕ) (caps : List ℕ) : Exact rank caps [1] [] := by
  intro k _ q _
  cases k <;> simp [AbsenceRows.lookup,Sparse148Arithmetic.sums,Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem sums_zero (ws : List ℕ) : Sparse148Arithmetic.sums ws 0 = [0] := by
  cases ws <;> rfl

theorem step (rank : ℕ) (caps : List ℕ) (w : ℕ) (state ws : List ℕ)
    (order : Decreasing rank caps) (h : Exact rank caps state ws) :
    Exact rank caps (advance rank caps w state) (w::ws) := by
  intro k hk q hq
  have atCell : AbsenceRows.lookup (advance rank caps w state) k = cell caps w state k := by
    simp [AbsenceRows.lookup,advance,List.getElem?_range (show k<rank+1 by omega)]
  rw [atCell]
  cases k with
  | zero => simpa only [cell,sums_zero] using h 0 hk q hq
  | succ k =>
    have smaller : k≤rank := by omega
    have order' := order k (Finset.mem_range.mpr (by omega))
    by_cases reach : w≤q
    · have good : w≤capAt caps (k+1) := reach.trans hq
      have index : q-w≤capAt caps (k+1)-w := Nat.sub_le_sub_right hq _
      have before : q-w≤capAt caps k := (Nat.sub_le q w).trans (hq.trans order')
      rw [cell,if_pos good,Nat.testBit_lor,Nat.testBit_shiftLeft,AbsenceRows.trim_bit _ _ _ index]
      simp only [decide_eq_true reach,Bool.true_and,Bool.or_eq_true,h (k+1) hk q hq,
        h k smaller (q-w) before,Sparse148Arithmetic.sums,List.mem_append,List.mem_map]
      refine or_congr Iff.rfl ?_
      constructor
      · intro yes
        exact ⟨q-w,yes,by omega⟩
      · rintro ⟨t,mem,eq⟩
        rwa [show q-w=t by omega]
    · have right_empty : ¬ ∃ t∈Sparse148Arithmetic.sums ws k, t+w=q := by
        rintro ⟨t,_,eq⟩
        omega
      by_cases okay : w≤capAt caps (k+1)
      · simp only [cell,if_pos okay,Nat.testBit_lor,Nat.testBit_shiftLeft,decide_eq_false reach,
          Bool.false_and,Bool.or_false,h (k+1) hk q hq,Sparse148Arithmetic.sums,List.mem_append,
          List.mem_map,right_empty,or_false]
      · simp only [cell,if_neg okay,h (k+1) hk q hq,Sparse148Arithmetic.sums,List.mem_append,
          List.mem_map,right_empty,or_false]

theorem run_exact (rank : ℕ) (caps state ws more : List ℕ)
    (order : Decreasing rank caps) (h : Exact rank caps state ws) :
    Exact rank caps (run rank caps state more) (more.reverse ++ ws) := by
  induction more generalizing state ws with
  | nil => exact h
  | cons w more ih =>
    simpa only [run,List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (advance rank caps w state) (w::ws) (step rank caps w state ws order h)

end CappedRows
namespace RankMinimum1
open Finset Sparse148Arithmetic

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



theorem minimumList (xs : List ℕ) (nodup : xs.Nodup) (f : ℕ → ℕ)
    (c k val : ℕ) (A : Finset ℕ)
    (asc : ∀ i ∈ A, f i ≤ c) (high : ∀ i ∈ xs.toFinset \ A, c≤f i)
    (ac : A.card=k) (total : ∑ i ∈ A, f i = val)
    (s : List ℕ) (h : s∈xs.sublistsLen k) :
    val ≤ (s.map f).sum := by
  obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp h
  have sd := List.Sublist.nodup sub nodup
  have sc : s.toFinset.card=k := (List.toFinset_card_of_nodup sd).trans len
  have bound := minimum_sum A s.toFinset f c asc
    (fun i hi => high i (Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1)),
        (Finset.mem_sdiff.mp hi).2⟩)) (by rw [ac,sc])
  rw [total,List.sum_toFinset f sd] at bound
  exact bound

def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 50 1).toFinset
private def cheapU : Finset ℕ := (List.range' 51 1).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 1) :
    0 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 0 1 0 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 1) :
    1638935 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 1638935 1 1638935 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum1
namespace RankMinimum2
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 49 2).toFinset
private def cheapU : Finset ℕ := (List.range' 51 2).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 2) :
    2482181 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 2482181 2 2482181 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 2) :
    5035704 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 3396769 2 5035704 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum2
namespace RankMinimum3
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 48 3).toFinset
private def cheapU : Finset ℕ := (List.range' 51 3).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 3) :
    5425170 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 2942989 3 5425170 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 3) :
    10314822 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 5279118 3 10314822 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum3
namespace RankMinimum4
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 47 4).toFinset
private def cheapU : Finset ℕ := (List.range' 51 4).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 4) :
    9682797 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 4257627 4 9682797 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 4) :
    16250049 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 5935227 4 16250049 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum4
namespace RankMinimum5
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 46 5).toFinset
private def cheapU : Finset ℕ := (List.range' 51 5).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 5) :
    14762245 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 5079448 5 14762245 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 5) :
    24242605 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 7992556 5 24242605 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum5
namespace RankMinimum6
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 45 6).toFinset
private def cheapU : Finset ℕ := (List.range' 51 6).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 6) :
    20236779 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 5474534 6 20236779 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 6) :
    33683078 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 9440473 6 33683078 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum6
namespace RankMinimum7
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 44 7).toFinset
private def cheapU : Finset ℕ := (List.range' 51 7).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 7) :
    26470748 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 6233969 7 26470748 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 7) :
    43871086 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 10188008 7 43871086 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum7
namespace PageBitmap

inductive Tree
  | leaf : ℕ → Tree
  | branch : Tree → Tree → Tree
  deriving DecidableEq

private def treeExpr : Tree → Lean.Expr
  | .leaf bits => Lean.mkApp (Lean.mkConst ``Tree.leaf) (Lean.toExpr bits)
  | .branch left right =>
    Lean.mkApp2 (Lean.mkConst ``Tree.branch) (treeExpr left) (treeExpr right)

instance : Lean.ToExpr Tree where
  toExpr := treeExpr
  toTypeExpr := Lean.mkConst ``Tree

private def width : ℕ → ℕ
  | 0 => 65536
  | n + 1 => 2 * width n

private def slow : ℕ → ℕ → Tree
  | 0, bits => .leaf bits
  | n+1, bits =>
    .branch (slow n (bits % (1 <<< width n))) (slow n (bits >>> width n))

private def forceNat {α : Type} (bits : ℕ) (cont : ℕ → α) : α :=
  match bits with
  | 0 => cont 0
  | n+1 => cont (n+1)

@[simp] private theorem forceNat_eq {α : Type} (bits : ℕ) (cont : ℕ → α) :
    forceNat bits cont = cont bits := by
  cases bits <;> rfl

private def build {α : Type} : ℕ → ℕ → (Tree → α) → α
  | 0, bits, cont => cont (.leaf bits)
  | n+1, bits, cont =>
    forceNat (bits % (1 <<< width n)) (fun low =>
      build n low (fun left =>
        forceNat (bits >>> width n) (fun high =>
          build n high (fun right => cont (.branch left right)))))

private theorem build_eq {α : Type} (d bits : ℕ) (cont : Tree → α) :
    build d bits cont = cont (slow d bits) := by
  induction d generalizing bits cont with
  | zero => rfl
  | succ d ih => simp [build, slow, forceNat_eq, ih]

private def query : ℕ → Tree → ℕ → Bool
  | 0, .leaf bits, q => bits.testBit q
  | n+1, .branch left right, q =>
    if q < width n then query n left q else query n right (q - width n)
  | _, _, _ => false

private theorem query_slow (d bits q : ℕ) (bound : q < width d) :
    query d (slow d bits) q = bits.testBit q := by
  induction d generalizing bits q with
  | zero => rfl
  | succ d ih =>
    rw [slow, query]
    by_cases inside : q < width d
    · rw [if_pos inside, ih _ _ inside, Nat.one_shiftLeft, Nat.testBit_mod_two_pow]
      simp only [decide_eq_true inside, Bool.true_and]
    · have full := bound
      rw [width] at full
      have remaining : q - width d < width d := by omega
      rw [if_neg inside, ih _ _ remaining, Nat.testBit_shiftRight]
      exact congrArg (bits.testBit) (by omega)

def pages (bits : ℕ) : Tree := build 10 bits id
def contains (tree : Tree) (q : ℕ) : Bool := query 10 tree q

theorem contains_pages (bits q : ℕ) (bound : q < 67108864) :
    contains (pages bits) q = bits.testBit q := by
  unfold contains pages
  rw [build_eq, id_eq]
  exact query_slow 10 bits q bound

end PageBitmap

namespace PointHits
open Finset Sparse148Arithmetic
open scoped Classical

def hits (L ups : List ℕ) (findBit : ℕ → Bool) : List ℕ :=
  L.filter (fun q => ups.any (fun u =>
    decide (156659319+u≤q) && findBit (q-156659319-u)))

theorem covers_rank (L : List ℕ) (k q uLimit rowLimit : ℕ) (findBit : ℕ → Bool)
    (inside : q∈L)
    (lowUpper : ∀ l∈(List.range 51).sublistsLen k,
      ∀ h∈(List.range' 51 22).sublistsLen k,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum →
      (l.map (fun i => v 50-v i)).sum≤rowLimit ∧ (h.map (fun i => v i-v 50)).sum<uLimit)
    (before : ∀ h∈(List.range' 51 22).sublistsLen k, 156659319+(h.map (fun i => v i-v 50)).sum≤q →
      q-156659319-(h.map (fun i => v i-v 50)).sum≤rowLimit)
    (bit : ∀ d≤rowLimit, findBit d=true ↔
      ∃ l∈(List.range 51).sublistsLen k, (l.map (fun i => v 50-v i)).sum=d) :
    q∈hits L (clipped ((List.range' 51 22).map (fun i => v i-v 50)) k 0 uLimit) findBit ↔
    ∃ l∈(List.range 51).sublistsLen k, ∃ h∈(List.range' 51 22).sublistsLen k,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  constructor
  · intro hq
    obtain ⟨u,hu,found⟩ := List.any_eq_true.mp (List.mem_filter.mp hq).2
    have c := (clipped_iff _ _ _ _ _).mp hu
    rw [sums_eq,List.mem_map] at c
    obtain ⟨h,hh,rfl⟩ := c.2.2
    let u := (h.map (fun i => v i-v 50)).sum
    have good : 156659319+u≤q ∧ findBit (q-156659319-u)=true := by simpa only [Bool.and_eq_true,decide_eq_true_eq] using found
    obtain ⟨l,hl,eq⟩ := (bit (q-156659319-u) (before h hh good.1)).mp good.2
    exact ⟨l,hl,h,hh,by omega⟩
  · rintro ⟨l,hl,h,hh,eq⟩
    let u := (h.map (fun i => v i-v 50)).sum
    let d := (l.map (fun i => v 50-v i)).sum
    have total : q=156659319+d+u := eq
    have c := lowUpper l hl h hh eq
    apply List.mem_filter.mpr
    refine ⟨inside,List.any_eq_true.mpr ⟨u,?_,?_⟩⟩
    · apply (clipped_iff _ _ _ _ _).mpr
      refine ⟨Nat.zero_le _,c.2,?_⟩
      rw [sums_eq]
      exact List.mem_map.mpr ⟨h,hh,rfl⟩
    · have got := (bit d c.1).mpr ⟨l,hl,rfl⟩
      rw [show q-156659319-u=d by omega]
      simp only [decide_eq_true (show 156659319+u≤q by omega),got,Bool.true_and]

theorem page_card (a b n m ans : ℕ) (L H : List ℕ)
    (a2 : 2≤a) (l : lowValues a b=L)
    (coverage : ∀ q, q∈H ↔ q∈L ∧ high q)
    (lowCount : tally 12 L=n) (hitCount : tally 12 H=m) (number : ans+m=n) :
    ((range b).filter (fun q => a≤q ∧ low q ∧ ¬high q)).card=ans := by
  have subset : H.toFinset ⊆ L.toFinset := fun q h =>
    List.mem_toFinset.mpr ((coverage q).mp (List.mem_toFinset.mp h)).1
  have same : (range b).filter (fun q => a≤q ∧ low q ∧ ¬high q) =
      L.toFinset \ H.toFinset := by
    apply Finset.ext
    intro q
    constructor
    · intro member
      obtain ⟨bounded,above,hit,absent⟩ := mem_filter.mp member
      have lower := (low_mem a b q a2).mpr ⟨⟨above,mem_range.mp bounded⟩,hit⟩
      exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (l ▸ lower),fun h =>
        absent ((coverage q).mp (List.mem_toFinset.mp h)).2⟩
    · intro member
      obtain ⟨here,no⟩ := mem_sdiff.mp member
      have raw : q∈lowValues a b := l.symm ▸ List.mem_toFinset.mp here
      obtain ⟨⟨above,within⟩,hit⟩ := (low_mem a b q a2).mp raw
      exact mem_filter.mpr ⟨mem_range.mpr within,above,hit,fun yes =>
        no (List.mem_toFinset.mpr ((coverage q).mpr ⟨List.mem_toFinset.mp here,yes⟩))⟩
  have eqL : L.toFinset.card=n := (tally_eq 12 _).symm.trans lowCount
  have eqH : H.toFinset.card=m := (tally_eq 12 _).symm.trans hitCount
  have cards := Finset.card_sdiff_add_card_eq_card subset
  rw [eqL,eqH] at cards
  exact (congrArg Finset.card same).trans (Nat.add_right_cancel (cards.trans number.symm))

end PointHits

namespace BandThree
open Finset Sparse148Arithmetic PointHits

private def caps : List ℕ := [67108863,65469928,62073159,56794041,50858814,42866258,33425785,23237777]
private def order : CappedRows.Decreasing 7 caps := by
  unfold CappedRows.Decreasing
  decide +kernel
private def down_check : (List.range 51).map (fun i => v 50-v i)=[16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by decide +kernel

private def delta1 : List ℕ := [0,2482181,2942989,4257627,5079448,5474534,6233969,8279194,10003695,10262448,10756825,10992761]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def state1 : List ℕ := eval% CappedRows.runStrict 7 caps [1] delta1
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def save1 : CappedRows.runStrict 7 caps [1] delta1=state1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem exact1 : CappedRows.Exact 7 caps state1 [10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have h := CappedRows.run_exact 7 caps [1] [] delta1 order (CappedRows.base 7 caps)
  rw [← CappedRows.runStrict_eq, save1] at h
  exact h

private def delta2 : List ℕ := [12066012,12260418,12805754,13297207,13596726,14006470,14371835,14484340,14982604,15070211,15310942,15454089]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def state2 : List ℕ := eval% CappedRows.runStrict 7 caps state1 delta2
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def save2 : CappedRows.runStrict 7 caps state1 delta2=state2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem exact2 : CappedRows.Exact 7 caps state2 [15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have h := CappedRows.run_exact 7 caps state1 [10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] delta2 order (exact1)
  rw [← CappedRows.runStrict_eq, save2] at h
  exact h

private def delta3 : List ℕ := [15858661,15949866,15991860,16069063,16104440,16169153,16276599,16340282,16375733,16419699,16432143,16454062]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def state3 : List ℕ := eval% CappedRows.runStrict 7 caps state2 delta3
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def save3 : CappedRows.runStrict 7 caps state2 delta3=state3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem exact3 : CappedRows.Exact 7 caps state3 [16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have h := CappedRows.run_exact 7 caps state2 [15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] delta3 order (exact2)
  rw [← CappedRows.runStrict_eq, save3] at h
  exact h

private def delta4 : List ℕ := [16480334,16487536,16505148,16517693,16523780,16526251,16530216,16534177,16535078,16536859,16537482,16537677]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def state4 : List ℕ := eval% CappedRows.runStrict 7 caps state3 delta4
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def save4 : CappedRows.runStrict 7 caps state3 delta4=state4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem exact4 : CappedRows.Exact 7 caps state4 [16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have h := CappedRows.run_exact 7 caps state3 [16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] delta4 order (exact3)
  rw [← CappedRows.runStrict_eq, save4] at h
  exact h

private def delta5 : List ℕ := [16537906,16537964,16538015]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def state5 : List ℕ := eval% CappedRows.runStrict 7 caps state4 delta5
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def save5 : CappedRows.runStrict 7 caps state4 delta5=state5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem exact5 : CappedRows.Exact 7 caps state5 [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have h := CappedRows.run_exact 7 caps state4 [16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] delta5 order (exact4)
  rw [← CappedRows.runStrict_eq, save5] at h
  exact h

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def L : List ℕ := eval% lowValues 215379575 223768183
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedL : lowValues 215379575 223768183=L := by decide +kernel

private theorem inside (q : ℕ) (mem : q∈L) : 215379575≤q ∧ q<223768183 := by
  have raw : q∈lowValues 215379575 223768183 := verifiedL.symm ▸ mem
  exact ((low_mem 215379575 223768183 q (by decide)).mp raw).1

private def querySlice0 : List ℕ := (L.drop 0).take 128

private def querySlice1 : List ℕ := (L.drop 128).take 128

private def querySlice2 : List ℕ := (L.drop 256).take 128

private def querySlice3 : List ℕ := (L.drop 384).take 128

private def querySlice4 : List ℕ := (L.drop 512).take 128

private def querySlice5 : List ℕ := (L.drop 640).take 128

private def querySlice6 : List ℕ := (L.drop 768).take 128

private def querySlice7 : List ℕ := (L.drop 896).take 128

private def querySlice8 : List ℕ := (L.drop 1024).take 128

private def querySlice9 : List ℕ := (L.drop 1152).take 128

private def querySlice10 : List ℕ := (L.drop 1280).take 128

private def querySlice11 : List ℕ := (L.drop 1408).take 128

private def querySlice12 : List ℕ := (L.drop 1536).take 128

private def querySlice13 : List ℕ := (L.drop 1664).take 128

private def querySlice14 : List ℕ := (L.drop 1792).take 128

private def querySlice15 : List ℕ := (L.drop 1920).take 128

private def querySlice16 : List ℕ := (L.drop 2048).take 128

private def querySlice17 : List ℕ := (L.drop 2176).take 128

private def querySlice18 : List ℕ := (L.drop 2304)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def querySlicesComplete : querySlice0 ++ querySlice1 ++ querySlice2 ++ querySlice3 ++ querySlice4 ++ querySlice5 ++ querySlice6 ++ querySlice7 ++ querySlice8 ++ querySlice9 ++ querySlice10 ++ querySlice11 ++ querySlice12 ++ querySlice13 ++ querySlice14 ++ querySlice15 ++ querySlice16 ++ querySlice17 ++ querySlice18 = L := by decide +kernel

private theorem hitsAppend (first rest ups : List ℕ) (findBit : ℕ → Bool) :
    hits (first ++ rest) ups findBit = hits first ups findBit ++ hits rest ups findBit := by
  simp only [hits, List.filter_append]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages1 : PageBitmap.Tree := eval% PageBitmap.pages (AbsenceRows.lookup state5 1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages1Correct : PageBitmap.pages (AbsenceRows.lookup state5 1) = rowPages1 := by decide +kernel

private def upperInput1 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 1 0 67108864
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups1 : List ℕ := eval% upperInput1
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper1 : upperInput1 = ups1 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits0 : List ℕ := eval% hits querySlice0 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits0Correct : hits querySlice0 ups1 (PageBitmap.contains rowPages1) = rank1Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits1 : List ℕ := eval% hits querySlice1 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits1Correct : hits querySlice1 ups1 (PageBitmap.contains rowPages1) = rank1Hits1 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits2 : List ℕ := eval% hits querySlice2 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits2Correct : hits querySlice2 ups1 (PageBitmap.contains rowPages1) = rank1Hits2 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits3 : List ℕ := eval% hits querySlice3 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits3Correct : hits querySlice3 ups1 (PageBitmap.contains rowPages1) = rank1Hits3 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits4 : List ℕ := eval% hits querySlice4 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits4Correct : hits querySlice4 ups1 (PageBitmap.contains rowPages1) = rank1Hits4 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits5 : List ℕ := eval% hits querySlice5 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits5Correct : hits querySlice5 ups1 (PageBitmap.contains rowPages1) = rank1Hits5 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits6 : List ℕ := eval% hits querySlice6 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits6Correct : hits querySlice6 ups1 (PageBitmap.contains rowPages1) = rank1Hits6 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits7 : List ℕ := eval% hits querySlice7 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits7Correct : hits querySlice7 ups1 (PageBitmap.contains rowPages1) = rank1Hits7 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits8 : List ℕ := eval% hits querySlice8 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits8Correct : hits querySlice8 ups1 (PageBitmap.contains rowPages1) = rank1Hits8 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits9 : List ℕ := eval% hits querySlice9 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits9Correct : hits querySlice9 ups1 (PageBitmap.contains rowPages1) = rank1Hits9 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits10 : List ℕ := eval% hits querySlice10 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits10Correct : hits querySlice10 ups1 (PageBitmap.contains rowPages1) = rank1Hits10 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits11 : List ℕ := eval% hits querySlice11 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits11Correct : hits querySlice11 ups1 (PageBitmap.contains rowPages1) = rank1Hits11 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits12 : List ℕ := eval% hits querySlice12 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits12Correct : hits querySlice12 ups1 (PageBitmap.contains rowPages1) = rank1Hits12 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits13 : List ℕ := eval% hits querySlice13 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits13Correct : hits querySlice13 ups1 (PageBitmap.contains rowPages1) = rank1Hits13 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits14 : List ℕ := eval% hits querySlice14 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits14Correct : hits querySlice14 ups1 (PageBitmap.contains rowPages1) = rank1Hits14 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits15 : List ℕ := eval% hits querySlice15 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits15Correct : hits querySlice15 ups1 (PageBitmap.contains rowPages1) = rank1Hits15 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits16 : List ℕ := eval% hits querySlice16 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits16Correct : hits querySlice16 ups1 (PageBitmap.contains rowPages1) = rank1Hits16 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits17 : List ℕ := eval% hits querySlice17 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits17Correct : hits querySlice17 ups1 (PageBitmap.contains rowPages1) = rank1Hits17 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits18 : List ℕ := eval% hits querySlice18 ups1 (PageBitmap.contains rowPages1)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank1Hits18Correct : hits querySlice18 ups1 (PageBitmap.contains rowPages1) = rank1Hits18 := by decide +kernel

private def H1 : List ℕ := rank1Hits0 ++ rank1Hits1 ++ rank1Hits2 ++ rank1Hits3 ++ rank1Hits4 ++ rank1Hits5 ++ rank1Hits6 ++ rank1Hits7 ++ rank1Hits8 ++ rank1Hits9 ++ rank1Hits10 ++ rank1Hits11 ++ rank1Hits12 ++ rank1Hits13 ++ rank1Hits14 ++ rank1Hits15 ++ rank1Hits16 ++ rank1Hits17 ++ rank1Hits18

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved1 : hits L ups1 (PageBitmap.contains rowPages1) = H1 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank1Hits0Correct, rank1Hits1Correct, rank1Hits2Correct, rank1Hits3Correct, rank1Hits4Correct, rank1Hits5Correct, rank1Hits6Correct, rank1Hits7Correct, rank1Hits8Correct, rank1Hits9Correct, rank1Hits10Correct, rank1Hits11Correct, rank1Hits12Correct, rank1Hits13Correct, rank1Hits14Correct, rank1Hits15Correct, rank1Hits16Correct, rank1Hits17Correct, rank1Hits18Correct, H1]

set_option maxRecDepth 10000 in
private theorem spec1 (q : ℕ) (mem : q∈L) :
    q∈H1 ↔ ∃ l ∈ (List.range 51).sublistsLen 1, ∃ h ∈ (List.range' 51 22).sublistsLen 1,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved1, ← verifiedUpper1]
  apply covers_rank L 1 q 67108864 65469928 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum1.costDown).sum
    let u := (h.map RankMinimum1.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum1.floorD l hl
    have high := RankMinimum1.floorU h hh
    change d≤65469928 ∧ u<67108864
    omega
  · intro h hh payable
    let u := (h.map RankMinimum1.costUp).sum
    have floor : 1638935≤u := RankMinimum1.floorU h hh
    change q-156659319-u≤65469928
    omega
  · intro x hx
    rw [← rowPages1Correct, PageBitmap.contains_pages _ _ (by omega)]
    have result :=  exact5 1 (by decide) x hx
    rw [← down_check,sums_eq,List.mem_map] at result
    exact result

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages2 : PageBitmap.Tree := eval% PageBitmap.pages (AbsenceRows.lookup state5 2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages2Correct : PageBitmap.pages (AbsenceRows.lookup state5 2) = rowPages2 := by decide +kernel

private def upperInput2 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 2 0 64626683
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups2 : List ℕ := eval% upperInput2
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper2 : upperInput2 = ups2 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits0 : List ℕ := eval% hits querySlice0 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits0Correct : hits querySlice0 ups2 (PageBitmap.contains rowPages2) = rank2Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits1 : List ℕ := eval% hits querySlice1 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits1Correct : hits querySlice1 ups2 (PageBitmap.contains rowPages2) = rank2Hits1 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits2 : List ℕ := eval% hits querySlice2 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits2Correct : hits querySlice2 ups2 (PageBitmap.contains rowPages2) = rank2Hits2 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits3 : List ℕ := eval% hits querySlice3 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits3Correct : hits querySlice3 ups2 (PageBitmap.contains rowPages2) = rank2Hits3 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits4 : List ℕ := eval% hits querySlice4 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits4Correct : hits querySlice4 ups2 (PageBitmap.contains rowPages2) = rank2Hits4 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits5 : List ℕ := eval% hits querySlice5 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits5Correct : hits querySlice5 ups2 (PageBitmap.contains rowPages2) = rank2Hits5 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits6 : List ℕ := eval% hits querySlice6 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits6Correct : hits querySlice6 ups2 (PageBitmap.contains rowPages2) = rank2Hits6 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits7 : List ℕ := eval% hits querySlice7 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits7Correct : hits querySlice7 ups2 (PageBitmap.contains rowPages2) = rank2Hits7 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits8 : List ℕ := eval% hits querySlice8 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits8Correct : hits querySlice8 ups2 (PageBitmap.contains rowPages2) = rank2Hits8 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits9 : List ℕ := eval% hits querySlice9 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits9Correct : hits querySlice9 ups2 (PageBitmap.contains rowPages2) = rank2Hits9 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits10 : List ℕ := eval% hits querySlice10 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits10Correct : hits querySlice10 ups2 (PageBitmap.contains rowPages2) = rank2Hits10 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits11 : List ℕ := eval% hits querySlice11 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits11Correct : hits querySlice11 ups2 (PageBitmap.contains rowPages2) = rank2Hits11 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits12 : List ℕ := eval% hits querySlice12 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits12Correct : hits querySlice12 ups2 (PageBitmap.contains rowPages2) = rank2Hits12 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits13 : List ℕ := eval% hits querySlice13 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits13Correct : hits querySlice13 ups2 (PageBitmap.contains rowPages2) = rank2Hits13 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits14 : List ℕ := eval% hits querySlice14 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits14Correct : hits querySlice14 ups2 (PageBitmap.contains rowPages2) = rank2Hits14 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits15 : List ℕ := eval% hits querySlice15 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits15Correct : hits querySlice15 ups2 (PageBitmap.contains rowPages2) = rank2Hits15 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits16 : List ℕ := eval% hits querySlice16 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits16Correct : hits querySlice16 ups2 (PageBitmap.contains rowPages2) = rank2Hits16 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits17 : List ℕ := eval% hits querySlice17 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits17Correct : hits querySlice17 ups2 (PageBitmap.contains rowPages2) = rank2Hits17 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits18 : List ℕ := eval% hits querySlice18 ups2 (PageBitmap.contains rowPages2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank2Hits18Correct : hits querySlice18 ups2 (PageBitmap.contains rowPages2) = rank2Hits18 := by decide +kernel

private def H2 : List ℕ := rank2Hits0 ++ rank2Hits1 ++ rank2Hits2 ++ rank2Hits3 ++ rank2Hits4 ++ rank2Hits5 ++ rank2Hits6 ++ rank2Hits7 ++ rank2Hits8 ++ rank2Hits9 ++ rank2Hits10 ++ rank2Hits11 ++ rank2Hits12 ++ rank2Hits13 ++ rank2Hits14 ++ rank2Hits15 ++ rank2Hits16 ++ rank2Hits17 ++ rank2Hits18

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved2 : hits L ups2 (PageBitmap.contains rowPages2) = H2 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank2Hits0Correct, rank2Hits1Correct, rank2Hits2Correct, rank2Hits3Correct, rank2Hits4Correct, rank2Hits5Correct, rank2Hits6Correct, rank2Hits7Correct, rank2Hits8Correct, rank2Hits9Correct, rank2Hits10Correct, rank2Hits11Correct, rank2Hits12Correct, rank2Hits13Correct, rank2Hits14Correct, rank2Hits15Correct, rank2Hits16Correct, rank2Hits17Correct, rank2Hits18Correct, H2]

set_option maxRecDepth 10000 in
private theorem spec2 (q : ℕ) (mem : q∈L) :
    q∈H2 ↔ ∃ l ∈ (List.range 51).sublistsLen 2, ∃ h ∈ (List.range' 51 22).sublistsLen 2,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved2, ← verifiedUpper2]
  apply covers_rank L 2 q 64626683 62073159 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum2.costDown).sum
    let u := (h.map RankMinimum2.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum2.floorD l hl
    have high := RankMinimum2.floorU h hh
    change d≤62073159 ∧ u<64626683
    omega
  · intro h hh payable
    let u := (h.map RankMinimum2.costUp).sum
    have floor : 5035704≤u := RankMinimum2.floorU h hh
    change q-156659319-u≤62073159
    omega
  · intro x hx
    rw [← rowPages2Correct, PageBitmap.contains_pages _ _ (by omega)]
    have result :=  exact5 2 (by decide) x hx
    rw [← down_check,sums_eq,List.mem_map] at result
    exact result

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages3 : PageBitmap.Tree := eval% PageBitmap.pages (AbsenceRows.lookup state5 3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages3Correct : PageBitmap.pages (AbsenceRows.lookup state5 3) = rowPages3 := by decide +kernel

private def upperInput3 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 3 0 61683694
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups3 : List ℕ := eval% upperInput3
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper3 : upperInput3 = ups3 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits0 : List ℕ := eval% hits querySlice0 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits0Correct : hits querySlice0 ups3 (PageBitmap.contains rowPages3) = rank3Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits1 : List ℕ := eval% hits querySlice1 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits1Correct : hits querySlice1 ups3 (PageBitmap.contains rowPages3) = rank3Hits1 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits2 : List ℕ := eval% hits querySlice2 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits2Correct : hits querySlice2 ups3 (PageBitmap.contains rowPages3) = rank3Hits2 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits3 : List ℕ := eval% hits querySlice3 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits3Correct : hits querySlice3 ups3 (PageBitmap.contains rowPages3) = rank3Hits3 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits4 : List ℕ := eval% hits querySlice4 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits4Correct : hits querySlice4 ups3 (PageBitmap.contains rowPages3) = rank3Hits4 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits5 : List ℕ := eval% hits querySlice5 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits5Correct : hits querySlice5 ups3 (PageBitmap.contains rowPages3) = rank3Hits5 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits6 : List ℕ := eval% hits querySlice6 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits6Correct : hits querySlice6 ups3 (PageBitmap.contains rowPages3) = rank3Hits6 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits7 : List ℕ := eval% hits querySlice7 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits7Correct : hits querySlice7 ups3 (PageBitmap.contains rowPages3) = rank3Hits7 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits8 : List ℕ := eval% hits querySlice8 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits8Correct : hits querySlice8 ups3 (PageBitmap.contains rowPages3) = rank3Hits8 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits9 : List ℕ := eval% hits querySlice9 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits9Correct : hits querySlice9 ups3 (PageBitmap.contains rowPages3) = rank3Hits9 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits10 : List ℕ := eval% hits querySlice10 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits10Correct : hits querySlice10 ups3 (PageBitmap.contains rowPages3) = rank3Hits10 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits11 : List ℕ := eval% hits querySlice11 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits11Correct : hits querySlice11 ups3 (PageBitmap.contains rowPages3) = rank3Hits11 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits12 : List ℕ := eval% hits querySlice12 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits12Correct : hits querySlice12 ups3 (PageBitmap.contains rowPages3) = rank3Hits12 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits13 : List ℕ := eval% hits querySlice13 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits13Correct : hits querySlice13 ups3 (PageBitmap.contains rowPages3) = rank3Hits13 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits14 : List ℕ := eval% hits querySlice14 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits14Correct : hits querySlice14 ups3 (PageBitmap.contains rowPages3) = rank3Hits14 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits15 : List ℕ := eval% hits querySlice15 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits15Correct : hits querySlice15 ups3 (PageBitmap.contains rowPages3) = rank3Hits15 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits16 : List ℕ := eval% hits querySlice16 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits16Correct : hits querySlice16 ups3 (PageBitmap.contains rowPages3) = rank3Hits16 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits17 : List ℕ := eval% hits querySlice17 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits17Correct : hits querySlice17 ups3 (PageBitmap.contains rowPages3) = rank3Hits17 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits18 : List ℕ := eval% hits querySlice18 ups3 (PageBitmap.contains rowPages3)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank3Hits18Correct : hits querySlice18 ups3 (PageBitmap.contains rowPages3) = rank3Hits18 := by decide +kernel

private def H3 : List ℕ := rank3Hits0 ++ rank3Hits1 ++ rank3Hits2 ++ rank3Hits3 ++ rank3Hits4 ++ rank3Hits5 ++ rank3Hits6 ++ rank3Hits7 ++ rank3Hits8 ++ rank3Hits9 ++ rank3Hits10 ++ rank3Hits11 ++ rank3Hits12 ++ rank3Hits13 ++ rank3Hits14 ++ rank3Hits15 ++ rank3Hits16 ++ rank3Hits17 ++ rank3Hits18

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved3 : hits L ups3 (PageBitmap.contains rowPages3) = H3 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank3Hits0Correct, rank3Hits1Correct, rank3Hits2Correct, rank3Hits3Correct, rank3Hits4Correct, rank3Hits5Correct, rank3Hits6Correct, rank3Hits7Correct, rank3Hits8Correct, rank3Hits9Correct, rank3Hits10Correct, rank3Hits11Correct, rank3Hits12Correct, rank3Hits13Correct, rank3Hits14Correct, rank3Hits15Correct, rank3Hits16Correct, rank3Hits17Correct, rank3Hits18Correct, H3]

set_option maxRecDepth 10000 in
private theorem spec3 (q : ℕ) (mem : q∈L) :
    q∈H3 ↔ ∃ l ∈ (List.range 51).sublistsLen 3, ∃ h ∈ (List.range' 51 22).sublistsLen 3,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved3, ← verifiedUpper3]
  apply covers_rank L 3 q 61683694 56794041 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum3.costDown).sum
    let u := (h.map RankMinimum3.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum3.floorD l hl
    have high := RankMinimum3.floorU h hh
    change d≤56794041 ∧ u<61683694
    omega
  · intro h hh payable
    let u := (h.map RankMinimum3.costUp).sum
    have floor : 10314822≤u := RankMinimum3.floorU h hh
    change q-156659319-u≤56794041
    omega
  · intro x hx
    rw [← rowPages3Correct, PageBitmap.contains_pages _ _ (by omega)]
    have result :=  exact5 3 (by decide) x hx
    rw [← down_check,sums_eq,List.mem_map] at result
    exact result

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages4 : PageBitmap.Tree := eval% PageBitmap.pages (AbsenceRows.lookup state5 4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages4Correct : PageBitmap.pages (AbsenceRows.lookup state5 4) = rowPages4 := by decide +kernel

private def upperInput4 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 4 0 57426067
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups4 : List ℕ := eval% upperInput4
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper4 : upperInput4 = ups4 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits0 : List ℕ := eval% hits querySlice0 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits0Correct : hits querySlice0 ups4 (PageBitmap.contains rowPages4) = rank4Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits1 : List ℕ := eval% hits querySlice1 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits1Correct : hits querySlice1 ups4 (PageBitmap.contains rowPages4) = rank4Hits1 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits2 : List ℕ := eval% hits querySlice2 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits2Correct : hits querySlice2 ups4 (PageBitmap.contains rowPages4) = rank4Hits2 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits3 : List ℕ := eval% hits querySlice3 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits3Correct : hits querySlice3 ups4 (PageBitmap.contains rowPages4) = rank4Hits3 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits4 : List ℕ := eval% hits querySlice4 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits4Correct : hits querySlice4 ups4 (PageBitmap.contains rowPages4) = rank4Hits4 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits5 : List ℕ := eval% hits querySlice5 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits5Correct : hits querySlice5 ups4 (PageBitmap.contains rowPages4) = rank4Hits5 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits6 : List ℕ := eval% hits querySlice6 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits6Correct : hits querySlice6 ups4 (PageBitmap.contains rowPages4) = rank4Hits6 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits7 : List ℕ := eval% hits querySlice7 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits7Correct : hits querySlice7 ups4 (PageBitmap.contains rowPages4) = rank4Hits7 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits8 : List ℕ := eval% hits querySlice8 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits8Correct : hits querySlice8 ups4 (PageBitmap.contains rowPages4) = rank4Hits8 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits9 : List ℕ := eval% hits querySlice9 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits9Correct : hits querySlice9 ups4 (PageBitmap.contains rowPages4) = rank4Hits9 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits10 : List ℕ := eval% hits querySlice10 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits10Correct : hits querySlice10 ups4 (PageBitmap.contains rowPages4) = rank4Hits10 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits11 : List ℕ := eval% hits querySlice11 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits11Correct : hits querySlice11 ups4 (PageBitmap.contains rowPages4) = rank4Hits11 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits12 : List ℕ := eval% hits querySlice12 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits12Correct : hits querySlice12 ups4 (PageBitmap.contains rowPages4) = rank4Hits12 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits13 : List ℕ := eval% hits querySlice13 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits13Correct : hits querySlice13 ups4 (PageBitmap.contains rowPages4) = rank4Hits13 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits14 : List ℕ := eval% hits querySlice14 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits14Correct : hits querySlice14 ups4 (PageBitmap.contains rowPages4) = rank4Hits14 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits15 : List ℕ := eval% hits querySlice15 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits15Correct : hits querySlice15 ups4 (PageBitmap.contains rowPages4) = rank4Hits15 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits16 : List ℕ := eval% hits querySlice16 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits16Correct : hits querySlice16 ups4 (PageBitmap.contains rowPages4) = rank4Hits16 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits17 : List ℕ := eval% hits querySlice17 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits17Correct : hits querySlice17 ups4 (PageBitmap.contains rowPages4) = rank4Hits17 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits18 : List ℕ := eval% hits querySlice18 ups4 (PageBitmap.contains rowPages4)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank4Hits18Correct : hits querySlice18 ups4 (PageBitmap.contains rowPages4) = rank4Hits18 := by decide +kernel

private def H4 : List ℕ := rank4Hits0 ++ rank4Hits1 ++ rank4Hits2 ++ rank4Hits3 ++ rank4Hits4 ++ rank4Hits5 ++ rank4Hits6 ++ rank4Hits7 ++ rank4Hits8 ++ rank4Hits9 ++ rank4Hits10 ++ rank4Hits11 ++ rank4Hits12 ++ rank4Hits13 ++ rank4Hits14 ++ rank4Hits15 ++ rank4Hits16 ++ rank4Hits17 ++ rank4Hits18

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved4 : hits L ups4 (PageBitmap.contains rowPages4) = H4 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank4Hits0Correct, rank4Hits1Correct, rank4Hits2Correct, rank4Hits3Correct, rank4Hits4Correct, rank4Hits5Correct, rank4Hits6Correct, rank4Hits7Correct, rank4Hits8Correct, rank4Hits9Correct, rank4Hits10Correct, rank4Hits11Correct, rank4Hits12Correct, rank4Hits13Correct, rank4Hits14Correct, rank4Hits15Correct, rank4Hits16Correct, rank4Hits17Correct, rank4Hits18Correct, H4]

set_option maxRecDepth 10000 in
private theorem spec4 (q : ℕ) (mem : q∈L) :
    q∈H4 ↔ ∃ l ∈ (List.range 51).sublistsLen 4, ∃ h ∈ (List.range' 51 22).sublistsLen 4,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved4, ← verifiedUpper4]
  apply covers_rank L 4 q 57426067 50858814 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum4.costDown).sum
    let u := (h.map RankMinimum4.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum4.floorD l hl
    have high := RankMinimum4.floorU h hh
    change d≤50858814 ∧ u<57426067
    omega
  · intro h hh payable
    let u := (h.map RankMinimum4.costUp).sum
    have floor : 16250049≤u := RankMinimum4.floorU h hh
    change q-156659319-u≤50858814
    omega
  · intro x hx
    rw [← rowPages4Correct, PageBitmap.contains_pages _ _ (by omega)]
    have result :=  exact5 4 (by decide) x hx
    rw [← down_check,sums_eq,List.mem_map] at result
    exact result

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages5 : PageBitmap.Tree := eval% PageBitmap.pages (AbsenceRows.lookup state5 5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages5Correct : PageBitmap.pages (AbsenceRows.lookup state5 5) = rowPages5 := by decide +kernel

private def upperInput5 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 5 0 52346619
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups5 : List ℕ := eval% upperInput5
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper5 : upperInput5 = ups5 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits0 : List ℕ := eval% hits querySlice0 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits0Correct : hits querySlice0 ups5 (PageBitmap.contains rowPages5) = rank5Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits1 : List ℕ := eval% hits querySlice1 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits1Correct : hits querySlice1 ups5 (PageBitmap.contains rowPages5) = rank5Hits1 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits2 : List ℕ := eval% hits querySlice2 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits2Correct : hits querySlice2 ups5 (PageBitmap.contains rowPages5) = rank5Hits2 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits3 : List ℕ := eval% hits querySlice3 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits3Correct : hits querySlice3 ups5 (PageBitmap.contains rowPages5) = rank5Hits3 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits4 : List ℕ := eval% hits querySlice4 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits4Correct : hits querySlice4 ups5 (PageBitmap.contains rowPages5) = rank5Hits4 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits5 : List ℕ := eval% hits querySlice5 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits5Correct : hits querySlice5 ups5 (PageBitmap.contains rowPages5) = rank5Hits5 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits6 : List ℕ := eval% hits querySlice6 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits6Correct : hits querySlice6 ups5 (PageBitmap.contains rowPages5) = rank5Hits6 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits7 : List ℕ := eval% hits querySlice7 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits7Correct : hits querySlice7 ups5 (PageBitmap.contains rowPages5) = rank5Hits7 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits8 : List ℕ := eval% hits querySlice8 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits8Correct : hits querySlice8 ups5 (PageBitmap.contains rowPages5) = rank5Hits8 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits9 : List ℕ := eval% hits querySlice9 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits9Correct : hits querySlice9 ups5 (PageBitmap.contains rowPages5) = rank5Hits9 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits10 : List ℕ := eval% hits querySlice10 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits10Correct : hits querySlice10 ups5 (PageBitmap.contains rowPages5) = rank5Hits10 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits11 : List ℕ := eval% hits querySlice11 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits11Correct : hits querySlice11 ups5 (PageBitmap.contains rowPages5) = rank5Hits11 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits12 : List ℕ := eval% hits querySlice12 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits12Correct : hits querySlice12 ups5 (PageBitmap.contains rowPages5) = rank5Hits12 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits13 : List ℕ := eval% hits querySlice13 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits13Correct : hits querySlice13 ups5 (PageBitmap.contains rowPages5) = rank5Hits13 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits14 : List ℕ := eval% hits querySlice14 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits14Correct : hits querySlice14 ups5 (PageBitmap.contains rowPages5) = rank5Hits14 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits15 : List ℕ := eval% hits querySlice15 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits15Correct : hits querySlice15 ups5 (PageBitmap.contains rowPages5) = rank5Hits15 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits16 : List ℕ := eval% hits querySlice16 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits16Correct : hits querySlice16 ups5 (PageBitmap.contains rowPages5) = rank5Hits16 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits17 : List ℕ := eval% hits querySlice17 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits17Correct : hits querySlice17 ups5 (PageBitmap.contains rowPages5) = rank5Hits17 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits18 : List ℕ := eval% hits querySlice18 ups5 (PageBitmap.contains rowPages5)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank5Hits18Correct : hits querySlice18 ups5 (PageBitmap.contains rowPages5) = rank5Hits18 := by decide +kernel

private def H5 : List ℕ := rank5Hits0 ++ rank5Hits1 ++ rank5Hits2 ++ rank5Hits3 ++ rank5Hits4 ++ rank5Hits5 ++ rank5Hits6 ++ rank5Hits7 ++ rank5Hits8 ++ rank5Hits9 ++ rank5Hits10 ++ rank5Hits11 ++ rank5Hits12 ++ rank5Hits13 ++ rank5Hits14 ++ rank5Hits15 ++ rank5Hits16 ++ rank5Hits17 ++ rank5Hits18

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved5 : hits L ups5 (PageBitmap.contains rowPages5) = H5 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank5Hits0Correct, rank5Hits1Correct, rank5Hits2Correct, rank5Hits3Correct, rank5Hits4Correct, rank5Hits5Correct, rank5Hits6Correct, rank5Hits7Correct, rank5Hits8Correct, rank5Hits9Correct, rank5Hits10Correct, rank5Hits11Correct, rank5Hits12Correct, rank5Hits13Correct, rank5Hits14Correct, rank5Hits15Correct, rank5Hits16Correct, rank5Hits17Correct, rank5Hits18Correct, H5]

set_option maxRecDepth 10000 in
private theorem spec5 (q : ℕ) (mem : q∈L) :
    q∈H5 ↔ ∃ l ∈ (List.range 51).sublistsLen 5, ∃ h ∈ (List.range' 51 22).sublistsLen 5,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved5, ← verifiedUpper5]
  apply covers_rank L 5 q 52346619 42866258 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum5.costDown).sum
    let u := (h.map RankMinimum5.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum5.floorD l hl
    have high := RankMinimum5.floorU h hh
    change d≤42866258 ∧ u<52346619
    omega
  · intro h hh payable
    let u := (h.map RankMinimum5.costUp).sum
    have floor : 24242605≤u := RankMinimum5.floorU h hh
    change q-156659319-u≤42866258
    omega
  · intro x hx
    rw [← rowPages5Correct, PageBitmap.contains_pages _ _ (by omega)]
    have result :=  exact5 5 (by decide) x hx
    rw [← down_check,sums_eq,List.mem_map] at result
    exact result

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages6 : PageBitmap.Tree := eval% PageBitmap.pages (AbsenceRows.lookup state5 6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages6Correct : PageBitmap.pages (AbsenceRows.lookup state5 6) = rowPages6 := by decide +kernel

private def upperInput6 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 6 0 46872085
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups6 : List ℕ := eval% upperInput6
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper6 : upperInput6 = ups6 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits0 : List ℕ := eval% hits querySlice0 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits0Correct : hits querySlice0 ups6 (PageBitmap.contains rowPages6) = rank6Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits1 : List ℕ := eval% hits querySlice1 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits1Correct : hits querySlice1 ups6 (PageBitmap.contains rowPages6) = rank6Hits1 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits2 : List ℕ := eval% hits querySlice2 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits2Correct : hits querySlice2 ups6 (PageBitmap.contains rowPages6) = rank6Hits2 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits3 : List ℕ := eval% hits querySlice3 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits3Correct : hits querySlice3 ups6 (PageBitmap.contains rowPages6) = rank6Hits3 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits4 : List ℕ := eval% hits querySlice4 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits4Correct : hits querySlice4 ups6 (PageBitmap.contains rowPages6) = rank6Hits4 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits5 : List ℕ := eval% hits querySlice5 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits5Correct : hits querySlice5 ups6 (PageBitmap.contains rowPages6) = rank6Hits5 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits6 : List ℕ := eval% hits querySlice6 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits6Correct : hits querySlice6 ups6 (PageBitmap.contains rowPages6) = rank6Hits6 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits7 : List ℕ := eval% hits querySlice7 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits7Correct : hits querySlice7 ups6 (PageBitmap.contains rowPages6) = rank6Hits7 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits8 : List ℕ := eval% hits querySlice8 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits8Correct : hits querySlice8 ups6 (PageBitmap.contains rowPages6) = rank6Hits8 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits9 : List ℕ := eval% hits querySlice9 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits9Correct : hits querySlice9 ups6 (PageBitmap.contains rowPages6) = rank6Hits9 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits10 : List ℕ := eval% hits querySlice10 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits10Correct : hits querySlice10 ups6 (PageBitmap.contains rowPages6) = rank6Hits10 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits11 : List ℕ := eval% hits querySlice11 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits11Correct : hits querySlice11 ups6 (PageBitmap.contains rowPages6) = rank6Hits11 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits12 : List ℕ := eval% hits querySlice12 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits12Correct : hits querySlice12 ups6 (PageBitmap.contains rowPages6) = rank6Hits12 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits13 : List ℕ := eval% hits querySlice13 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits13Correct : hits querySlice13 ups6 (PageBitmap.contains rowPages6) = rank6Hits13 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits14 : List ℕ := eval% hits querySlice14 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits14Correct : hits querySlice14 ups6 (PageBitmap.contains rowPages6) = rank6Hits14 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits15 : List ℕ := eval% hits querySlice15 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits15Correct : hits querySlice15 ups6 (PageBitmap.contains rowPages6) = rank6Hits15 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits16 : List ℕ := eval% hits querySlice16 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits16Correct : hits querySlice16 ups6 (PageBitmap.contains rowPages6) = rank6Hits16 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits17 : List ℕ := eval% hits querySlice17 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits17Correct : hits querySlice17 ups6 (PageBitmap.contains rowPages6) = rank6Hits17 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits18 : List ℕ := eval% hits querySlice18 ups6 (PageBitmap.contains rowPages6)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits18Correct : hits querySlice18 ups6 (PageBitmap.contains rowPages6) = rank6Hits18 := by decide +kernel

private def H6 : List ℕ := rank6Hits0 ++ rank6Hits1 ++ rank6Hits2 ++ rank6Hits3 ++ rank6Hits4 ++ rank6Hits5 ++ rank6Hits6 ++ rank6Hits7 ++ rank6Hits8 ++ rank6Hits9 ++ rank6Hits10 ++ rank6Hits11 ++ rank6Hits12 ++ rank6Hits13 ++ rank6Hits14 ++ rank6Hits15 ++ rank6Hits16 ++ rank6Hits17 ++ rank6Hits18

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved6 : hits L ups6 (PageBitmap.contains rowPages6) = H6 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank6Hits0Correct, rank6Hits1Correct, rank6Hits2Correct, rank6Hits3Correct, rank6Hits4Correct, rank6Hits5Correct, rank6Hits6Correct, rank6Hits7Correct, rank6Hits8Correct, rank6Hits9Correct, rank6Hits10Correct, rank6Hits11Correct, rank6Hits12Correct, rank6Hits13Correct, rank6Hits14Correct, rank6Hits15Correct, rank6Hits16Correct, rank6Hits17Correct, rank6Hits18Correct, H6]

set_option maxRecDepth 10000 in
private theorem spec6 (q : ℕ) (mem : q∈L) :
    q∈H6 ↔ ∃ l ∈ (List.range 51).sublistsLen 6, ∃ h ∈ (List.range' 51 22).sublistsLen 6,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved6, ← verifiedUpper6]
  apply covers_rank L 6 q 46872085 33425785 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum6.costDown).sum
    let u := (h.map RankMinimum6.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum6.floorD l hl
    have high := RankMinimum6.floorU h hh
    change d≤33425785 ∧ u<46872085
    omega
  · intro h hh payable
    let u := (h.map RankMinimum6.costUp).sum
    have floor : 33683078≤u := RankMinimum6.floorU h hh
    change q-156659319-u≤33425785
    omega
  · intro x hx
    rw [← rowPages6Correct, PageBitmap.contains_pages _ _ (by omega)]
    have result :=  exact5 6 (by decide) x hx
    rw [← down_check,sums_eq,List.mem_map] at result
    exact result

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages7 : PageBitmap.Tree := eval% PageBitmap.pages (AbsenceRows.lookup state5 7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rowPages7Correct : PageBitmap.pages (AbsenceRows.lookup state5 7) = rowPages7 := by decide +kernel

private def upperInput7 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 7 0 40638116
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups7 : List ℕ := eval% upperInput7
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper7 : upperInput7 = ups7 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits0 : List ℕ := eval% hits querySlice0 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits0Correct : hits querySlice0 ups7 (PageBitmap.contains rowPages7) = rank7Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits1 : List ℕ := eval% hits querySlice1 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits1Correct : hits querySlice1 ups7 (PageBitmap.contains rowPages7) = rank7Hits1 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits2 : List ℕ := eval% hits querySlice2 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits2Correct : hits querySlice2 ups7 (PageBitmap.contains rowPages7) = rank7Hits2 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits3 : List ℕ := eval% hits querySlice3 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits3Correct : hits querySlice3 ups7 (PageBitmap.contains rowPages7) = rank7Hits3 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits4 : List ℕ := eval% hits querySlice4 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits4Correct : hits querySlice4 ups7 (PageBitmap.contains rowPages7) = rank7Hits4 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits5 : List ℕ := eval% hits querySlice5 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits5Correct : hits querySlice5 ups7 (PageBitmap.contains rowPages7) = rank7Hits5 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits6 : List ℕ := eval% hits querySlice6 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits6Correct : hits querySlice6 ups7 (PageBitmap.contains rowPages7) = rank7Hits6 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits7 : List ℕ := eval% hits querySlice7 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits7Correct : hits querySlice7 ups7 (PageBitmap.contains rowPages7) = rank7Hits7 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits8 : List ℕ := eval% hits querySlice8 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits8Correct : hits querySlice8 ups7 (PageBitmap.contains rowPages7) = rank7Hits8 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits9 : List ℕ := eval% hits querySlice9 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits9Correct : hits querySlice9 ups7 (PageBitmap.contains rowPages7) = rank7Hits9 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits10 : List ℕ := eval% hits querySlice10 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits10Correct : hits querySlice10 ups7 (PageBitmap.contains rowPages7) = rank7Hits10 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits11 : List ℕ := eval% hits querySlice11 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits11Correct : hits querySlice11 ups7 (PageBitmap.contains rowPages7) = rank7Hits11 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits12 : List ℕ := eval% hits querySlice12 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits12Correct : hits querySlice12 ups7 (PageBitmap.contains rowPages7) = rank7Hits12 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits13 : List ℕ := eval% hits querySlice13 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits13Correct : hits querySlice13 ups7 (PageBitmap.contains rowPages7) = rank7Hits13 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits14 : List ℕ := eval% hits querySlice14 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits14Correct : hits querySlice14 ups7 (PageBitmap.contains rowPages7) = rank7Hits14 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits15 : List ℕ := eval% hits querySlice15 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits15Correct : hits querySlice15 ups7 (PageBitmap.contains rowPages7) = rank7Hits15 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits16 : List ℕ := eval% hits querySlice16 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits16Correct : hits querySlice16 ups7 (PageBitmap.contains rowPages7) = rank7Hits16 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits17 : List ℕ := eval% hits querySlice17 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits17Correct : hits querySlice17 ups7 (PageBitmap.contains rowPages7) = rank7Hits17 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits18 : List ℕ := eval% hits querySlice18 ups7 (PageBitmap.contains rowPages7)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank7Hits18Correct : hits querySlice18 ups7 (PageBitmap.contains rowPages7) = rank7Hits18 := by decide +kernel

private def H7 : List ℕ := rank7Hits0 ++ rank7Hits1 ++ rank7Hits2 ++ rank7Hits3 ++ rank7Hits4 ++ rank7Hits5 ++ rank7Hits6 ++ rank7Hits7 ++ rank7Hits8 ++ rank7Hits9 ++ rank7Hits10 ++ rank7Hits11 ++ rank7Hits12 ++ rank7Hits13 ++ rank7Hits14 ++ rank7Hits15 ++ rank7Hits16 ++ rank7Hits17 ++ rank7Hits18

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved7 : hits L ups7 (PageBitmap.contains rowPages7) = H7 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank7Hits0Correct, rank7Hits1Correct, rank7Hits2Correct, rank7Hits3Correct, rank7Hits4Correct, rank7Hits5Correct, rank7Hits6Correct, rank7Hits7Correct, rank7Hits8Correct, rank7Hits9Correct, rank7Hits10Correct, rank7Hits11Correct, rank7Hits12Correct, rank7Hits13Correct, rank7Hits14Correct, rank7Hits15Correct, rank7Hits16Correct, rank7Hits17Correct, rank7Hits18Correct, H7]

set_option maxRecDepth 10000 in
private theorem spec7 (q : ℕ) (mem : q∈L) :
    q∈H7 ↔ ∃ l ∈ (List.range 51).sublistsLen 7, ∃ h ∈ (List.range' 51 22).sublistsLen 7,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved7, ← verifiedUpper7]
  apply covers_rank L 7 q 40638116 23237777 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum7.costDown).sum
    let u := (h.map RankMinimum7.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum7.floorD l hl
    have high := RankMinimum7.floorU h hh
    change d≤23237777 ∧ u<40638116
    omega
  · intro h hh payable
    let u := (h.map RankMinimum7.costUp).sum
    have floor : 43871086≤u := RankMinimum7.floorU h hh
    change q-156659319-u≤23237777
    omega
  · intro x hx
    rw [← rowPages7Correct, PageBitmap.contains_pages _ _ (by omega)]
    have result :=  exact5 7 (by decide) x hx
    rw [← down_check,sums_eq,List.mem_map] at result
    exact result

private def H : List ℕ := ((((((H1 ++ H2) ++ H3) ++ H4) ++ H5) ++ H6) ++ H7)

set_option maxRecDepth 10000 in
private theorem allHits (q : ℕ) : q∈H ↔ q∈L ∧ high q := by
  by_cases mem : q∈L
  · simp only [H,List.mem_append,spec1 q mem,spec2 q mem,spec3 q mem,spec4 q mem,spec5 q mem,spec6 q mem,spec7 q mem,mem,true_and,high]
    constructor
    · intro hit
      rcases hit with ((((((h | h) | h) | h) | h) | h) | h)
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,h⟩
      · exact ⟨3,by decide,h⟩
      · exact ⟨4,by decide,h⟩
      · exact ⟨5,by decide,h⟩
      · exact ⟨6,by decide,h⟩
      · exact ⟨7,by decide,h⟩
    · rintro ⟨k,upper,l,hl,h,hh,eq⟩
      have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
      rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have ln : l=[] := by simpa only [List.sublistsLen_zero,List.mem_singleton] using hl
        have hn : h=[] := by simpa only [List.sublistsLen_zero,List.mem_singleton] using hh
        simp only [ln,hn,List.map_nil,List.sum_nil,Nat.add_zero] at eq
        have within := (inside q mem).1
        omega
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨l,hl,h,hh,eq⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l,hl,h,hh,eq⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l,hl,h,hh,eq⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨l,hl,h,hh,eq⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨l,hl,h,hh,eq⟩))
      · exact Or.inl (Or.inr ⟨l,hl,h,hh,eq⟩)
      · exact Or.inr ⟨l,hl,h,hh,eq⟩
  · have no (ups : List ℕ) (findBit : ℕ → Bool) : q∉hits L ups findBit :=
      fun h => mem (List.mem_filter.mp h).1
    simp only [H,← saved1 ,← saved2 ,← saved3 ,← saved4 ,← saved5 ,← saved6 ,← saved7,List.mem_append,no,mem,false_and,or_false]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def tallyL : tally 12 L=2359 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def tallyH : tally 12 H=594 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  have count := page_card 215379575 223768183 2359 594 1765 L H (by decide) verifiedL allHits tallyL tallyH (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2
  refine (congrArg Finset.card ?_).trans count
  apply Finset.ext
  intro q
  simp only [mem_filter] <;> rfl

end BandThree

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := BandThree.result
