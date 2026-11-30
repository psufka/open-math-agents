import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Eval

namespace FourthQuotientCount
def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0
end FourthQuotientCount
namespace FourthPaged
def denseCell (w : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => FourthQuotientCount.lookup old 0
  | k+1 => FourthQuotientCount.lookup old (k+1) ||| (FourthQuotientCount.lookup old k <<< w)

def denseUp (C w : ℕ) (old : List ℕ) := (List.range (C+1)).map (denseCell w old)

def dense (C : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => denseUp C w (dense C ws)

end FourthPaged
namespace FourthPaged
universe u
def forceNat {β : Type u} (x : Nat) (cont : Nat → β) : β :=
  match x with | 0 => cont 0 | n+1 => cont (n+1)

@[simp] theorem forceNat_eq {β : Type u} (x : ℕ) (cont : ℕ → β) : forceNat x cont = cont x := by
  cases x <;> rfl


def strictSum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x::xs, acc => forceNat (acc+f x) (fun value => strictSum f xs value)

theorem strictSum_eq (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
    strictSum f xs acc = acc+(xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp [strictSum]
  | cons x xs ih => simp [strictSum,ih,Nat.add_assoc]



end FourthPaged
namespace FourthNative
def sumN (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

def countBits (n x : Nat) : Nat :=
  let m := ((1 <<< (32*n))-1)/4294967295
  sumN 32 (fun i => ((x >>> i) &&& m) % 4294967295)

def missing (v l : Nat) := (v % (1 <<< l)) ^^^ ((1 <<< l)-1)

end FourthNative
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

def missingCount (w : Window) (n : Nat) :=
  let l := n-w.offset
  min n w.offset + FourthNative.countBits ((l+31)/32) (FourthNative.missing w.bits l)

def forceWindows {β : Type} : List Window → List Window → (List Window → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x.offset (fun lo => FourthPaged.forceNat x.bits
      (fun bits => forceWindows xs (⟨lo,bits⟩::acc) cont))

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

theorem forceWindows_eq {β : Type} (xs acc : List Window) (cont : List Window → β) :
    forceWindows xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceWindows]
  | cons x xs ih => simp [forceWindows,ih,List.append_assoc]

end FourthWindow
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
theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem bits_eq (n x : ℕ) : countBits n x=FourthPop.fastCount n x := by
  simp [countBits,FourthPop.fastCount,FourthPop.fastMask,sumN_eq]

end FourthNative
namespace FourthWinFast
def pop (len x : Nat) :=
  FourthPaged.forceNat (FourthNative.missing x len) (fun holes =>
    FourthPaged.forceNat (((1 <<< (32*((len+31)/32)))-1)/4294967295) (fun mask =>
      FourthPaged.strictSum (fun i => ((holes >>> i) &&& mask) % 4294967295) (List.range 32) 0))

theorem pop_eq (l x : ℕ) : pop l x = FourthNative.countBits ((l+31)/32) (FourthNative.missing x l) := by
  simp [pop,FourthNative.countBits,FourthNative.sumN,FourthPaged.strictSum_eq]

end FourthWinFast
namespace FourthWindow
open Finset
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
namespace FourthWindow
open Finset
def missingSum (x n : ℕ) := ∑ q ∈ range n, (if x.testBit q=false then 1 else 0 : ℕ)

end FourthWindow
namespace FourthWindowCheckpoint
open FourthWindow
abbrev Saved := List (Nat × Nat)
def pack (rows : List Window) : Saved := rows.map fun a => (a.offset,a.bits)
def unpack (rows : Saved) : List Window := rows.map fun a => ⟨a.1,a.2⟩
def seed : Saved := [(0,1)]

@[simp] theorem unpack_pack (xs : List Window) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp only [pack,unpack,List.map_cons,List.cons.injEq,true_and] at ih ⊢; exact ih

end FourthWindowCheckpoint
def r152QuarterWeights : List ℕ := [279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

namespace SevenBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount

private def clip (win : Window) (lo hi : ℕ) : Window :=
  let start := max lo win.offset
  ⟨start,FourthWindow.trim (win.bits >>> (start-win.offset)) (hi-start)⟩

private theorem clip_bit (win : Window) {lo hi q : ℕ} (inside : lo≤q) (under : q<hi) :
    (expanded (clip win lo hi)).testBit q = (expanded win).testBit q := by
  by_cases here : win.offset≤q
  · have reach : max lo win.offset≤q := max_le inside here
    have small : q-max lo win.offset < hi-max lo win.offset := by omega
    simp only [clip,expanded,Nat.testBit_shiftLeft,decide_eq_true reach,decide_eq_true here,
      Bool.true_and,FourthWindow.trim_bit _ _ _ small,Nat.testBit_shiftRight]
    rw [show (max lo win.offset-win.offset)+(q-max lo win.offset)=q-win.offset by omega]
  · have outside : ¬ max lo win.offset≤q := by omega
    simp [clip,expanded,Nat.testBit_shiftLeft,here,outside]

structure Step where
  weight : ℕ
  lo : List ℕ
  hi : List ℕ

private def next (s : Saved) (t : Step) : ℕ → Window
  | 0 => clip (row (unpack s) 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (row (unpack s) (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (row (unpack s) i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def runOne (s : Saved) (t : Step) : Saved :=
  forceWindows ((List.range 8).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤7) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<8 by omega),Option.map_some,Option.getD_some]

def Exact (ws lo hi : List ℕ) (s : Saved) : Prop :=
  ∀ k≤7, ∀ q, limit lo k≤q → q<limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup (FourthPaged.dense 7 ws) k).testBit q

private def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 8).all fun i => decide (
    (limit t.hi i ≤ limit t.lo i ∨
      (limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i)) ∧
    (i<7 → limit lo i ≤ limit t.lo (i+1)-t.weight ∧ limit t.hi (i+1)-t.weight ≤ limit hi i))

def fits (lo hi : List ℕ) : List Step → Bool
  | [] => true
  | t::ts => fitsOne lo hi t && fits t.lo t.hi ts

private def weights : List Step → List ℕ
  | [] => []
  | t::ts => weights ts ++ [t.weight]

private def lastLo (lo : List ℕ) : List Step → List ℕ
  | [] => lo
  | t::ts => lastLo t.lo ts

private def lastHi (hi : List ℕ) : List Step → List ℕ
  | [] => hi
  | t::ts => lastHi t.hi ts

private theorem dense_step (c w : ℕ) (ws : List ℕ) (k : ℕ) (h : k≤c) :
    lookup (FourthPaged.dense c (w::ws)) k = FourthPaged.denseCell w (FourthPaged.dense c ws) k := by
  simp [FourthPaged.dense,FourthPaged.denseUp,lookup,List.getElem?_range (show k<c+1 by omega)]

theorem lift_dense (ws : List ℕ) (k : ℕ) (h : k≤7) :
    lookup (FourthPaged.dense 7 ws) k=lookup (FourthPaged.dense 75 ws) k := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    rw [dense_step 7 w ws k h,dense_step 75 w ws k (by omega)]
    cases k with
    | zero => simpa only [FourthPaged.denseCell] using ih 0 (by decide)
    | succ i =>
      simp only [FourthPaged.denseCell]
      rw [ih (i+1) h,ih i (by omega)]

private theorem one (ws lo hi : List ℕ) (s : Saved) (t : Step)
    (legal : fitsOne lo hi t=true) (old : Exact ws lo hi s) :
    Exact (t.weight::ws) t.lo t.hi (runOne s t) := by
  intro k hk q lower upper
  have demand (i : ℕ) (iBound : i≤7) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have sameBounds : limit lo k ≤ q ∧ q < limit hi k := by
    rcases (demand k hk).1 with empty | bounds
    · omega
    · omega
  have same := old k hk q sameBounds.1 sameBounds.2
  rw [at_row _ _ _ hk,dense_step 7 _ _ _ hk]
  cases k with
  | zero =>
    rw [next,FourthPaged.denseCell,clip_bit _ lower upper,same]
  | succ k =>
    simp only [next,FourthPaged.denseCell,expand_union,Nat.testBit_lor,clip_bit _ lower upper,
      same,expand_shift,Nat.testBit_shiftLeft]
    by_cases shiftOK : t.weight≤q
    · have prev := (demand k (by omega)).2 (by omega)
      have prevLow : limit lo k≤q-t.weight := le_trans prev.1 (Nat.sub_le_sub_right lower _)
      have prevHigh : q-t.weight<limit hi k :=
        lt_of_lt_of_le (by omega : q-t.weight<limit t.hi (k+1)-t.weight) prev.2
      rw [old k (by omega) (q-t.weight) prevLow prevHigh]
    · simp [shiftOK]

theorem run_exact (steps : List Step) (ws lo hi : List ℕ) (s : Saved)
    (legal : fits lo hi steps=true) (old : Exact ws lo hi s) :
    Exact (weights steps++ws) (lastLo lo steps) (lastHi hi steps) (run s steps) := by
  induction steps generalizing ws lo hi s with
  | nil => simpa only [weights,List.nil_append,lastLo,lastHi,run] using old
  | cons t ts ih =>
    have both := Bool.and_eq_true_iff.mp legal
    have updated := one ws lo hi s t both.1 old
    simpa only [weights,List.append_assoc,List.singleton_append,lastLo,lastHi,run] using
      ih (t.weight::ws) t.lo t.hi (runOne s t) both.2 updated

theorem init (lo hi : List ℕ) : Exact [] lo hi seed := by
  intro k hk q h w
  cases k with
  | zero => simp [seed,row,unpack,expanded,lookup,FourthPaged.dense]
  | succ k => simp [seed,row,unpack,expanded,empty,lookup,FourthPaged.dense]

private def around (load : ℕ → Window) (t : Step) : ℕ → Window
  | 0 => clip (load 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (load (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (load i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def rankAfter (s : Saved) : List Step → ℕ → Window
  | [], k => row (unpack s) k
  | t::ts, k => around (fun i => rankAfter s ts i) t k

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤7) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤7 := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤7) :
    rankAfter s ts.reverse k = row (unpack (run s ts)) k := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.reverse_cons, rank_append s ts.reverse t k hk, run]
    exact ih (runOne s t)

private def rankPair (w : Window) : ℕ × ℕ := (w.offset, w.bits)

private theorem unpack_pair (w : Window) : (⟨(rankPair w).1,(rankPair w).2⟩ : Window) = w := by
  cases w
  rfl

private theorem transfer_rows {s t : Saved} {ws lo hi : List ℕ}
    (same : ∀ k≤7, row (unpack s) k = row (unpack t) k)
    (sound : Exact ws lo hi t) : Exact ws lo hi s := by
  intro k hk q lower upper
  rw [same k hk]
  exact sound k hk q lower upper

end SevenBand


namespace SevenBand
open FourthWindow FourthWindowCheckpoint FourthQuotientCount
private def gapWeights : List ℕ := [712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def seedLo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def seedHi : List ℕ := [687860662,687863609,687864775,687865318,687865666,687865785,687865846,687865856]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def profile1Steps : List Step := [⟨10,[0,0,0,0,0,0,10537882,671088640],[687856824,687860672,687863619,687864785,687865328,687865676,687865795,687865856]⟩,⟨61,[0,0,0,0,0,0,10537882,671088640],[687849076,687856885,687860733,687863680,687864846,687865389,687865737,687865856]⟩,⟨119,[0,0,0,0,0,0,10537882,671088640],[687837421,687849195,687857004,687860852,687863799,687864965,687865508,687865856]⟩,⟨348,[0,0,0,0,0,0,10537882,671088640],[687823524,687837769,687849543,687857352,687861200,687864147,687865313,687865856]⟩,⟨543,[0,0,0,0,0,0,10537882,671088640],[687803735,687824067,687838312,687850086,687857895,687861743,687864690,687865856]⟩,⟨1166,[0,0,0,0,0,0,10537882,671088640],[687772024,687804901,687825233,687839478,687851252,687859061,687862909,687865856]⟩]
private def profile1Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile1Hi : List ℕ := [687772024,687804901,687825233,687839478,687851252,687859061,687862909,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile1State : Saved := eval% run seed profile1Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile1Edge : run seed profile1Steps=profile1State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile1Good : Exact [1166,543,348,119,61,10] profile1Lo profile1Hi profile1State := by
  have legal : fits seedLo seedHi profile1Steps=true := by decide +kernel
  have valid := run_exact profile1Steps [] seedLo seedHi seed legal good0
  rw [profile1Edge] at valid
  exact valid

private def profile2Steps : List Step := [⟨2947,[0,0,0,0,0,0,10537882,671088640],[687724482,687774971,687807848,687828180,687842425,687854199,687862008,687865856]⟩,⟨3848,[0,0,0,0,0,0,10537882,671088640],[687670639,687728330,687778819,687811696,687832028,687846273,687858047,687865856]⟩,⟨7809,[0,0,0,0,0,0,10537882,671088640],[687594485,687678448,687736139,687786628,687819505,687839837,687854082,687865856]⟩,⟨11774,[0,0,0,0,0,0,10537882,671088640],[687500377,687606259,687690222,687747913,687798402,687831279,687851611,687865856]⟩,⟨14245,[0,0,0,0,0,0,10537882,671088640],[687396296,687514622,687620504,687704467,687762158,687812647,687845524,687865856]⟩,⟨20332,[0,0,0,0,0,0,10537882,671088640],[687254336,687416628,687534954,687640836,687724799,687782490,687832979,687865856]⟩,⟨32877,[0,0,0,0,0,0,10537882,671088640],[687089470,687287213,687449505,687567831,687673713,687757676,687815367,687865856]⟩,⟨50489,[0,0,0,0,0,0,10537882,671088640],[686878533,687139959,687337702,687499994,687618320,687724202,687808165,687865856]⟩,⟨57691,[0,0,0,0,0,0,10537882,671088640],[686567352,686936224,687197650,687395393,687557685,687676011,687781893,687865856]⟩,⟨83963,[0,0,0,0,0,0,10537882,671088640],[686217730,686651315,687020187,687281613,687479356,687641648,687759974,687865856]⟩,⟨105882,[0,0,0,0,0,0,10537882,671088640],[685854650,686323612,686757197,687126069,687387495,687585238,687747530,687865856]⟩,⟨118326,[0,0,0,0,0,0,10537882,671088640],[685426811,685972976,686441938,686875523,687244395,687505821,687703564,687865856]⟩]
private def profile2Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile2Hi : List ℕ := [685426811,685972976,686441938,686875523,687244395,687505821,687703564,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile2State : Saved := eval% run profile1State profile2Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile2Edge : run profile1State profile2Steps=profile2State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile2Good : Exact [118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile2Lo profile2Hi profile2State := by
  have legal : fits profile1Lo profile1Hi profile2Steps=true := by decide +kernel
  have valid := run_exact profile2Steps [1166,543,348,119,61,10] profile1Lo profile1Hi profile1State legal profile1Good
  rw [profile2Edge] at valid
  exact valid

private def profile3Steps : List Step := [⟨162292,[0,0,0,0,0,0,10537882,671088640],[685000944,685589103,686135268,686604230,687037815,687406687,687668113,687865856]⟩,⟨197743,[0,0,0,0,0,0,10537882,671088640],[684519323,685198687,685786846,686333011,686801973,687235558,687604430,687865856]⟩,⟨261426,[0,0,0,0,0,0,10537882,671088640],[683696813,684780749,685460113,686048272,686594437,687063399,687496984,687865856]⟩,⟨368872,[0,0,0,0,0,0,10537882,671088640],[682838602,684065685,685149621,685828985,686417144,686963309,687432271,687865856]⟩,⟨433585,[0,0,0,0,0,0,10537882,671088640],[681804373,683272187,684499270,685583206,686262570,686850729,687396894,687865856]⟩,⟨468962,[0,0,0,0,0,0,10537882,671088640],[680717914,682273335,683741149,684968232,686052168,686731532,687319691,687865856]⟩,⟨546165,[0,0,0,0,0,0,10537882,671088640],[679210394,681264079,682819500,684287314,685514397,686598333,687277697,687865856]⟩,⟨588159,[0,0,0,0,0,0,10537882,671088640],[677632363,679798553,681852238,683407659,684875473,686102556,687186492,687865856]⟩,⟨679364,[0,0,0,0,0,0,10537882,671088640],[675780172,678311727,680477917,682531602,684087023,685554837,686781920,687865856]⟩,⟨1083936,[0,0,0,0,0,0,10537882,671088640],[673922809,676864108,679395663,681561853,683615538,685170959,686638773,687865856]⟩,⟨1227083,[0,0,0,0,0,0,10537882,671088640],[671909074,675149892,678091191,680622746,682788936,684842621,686398042,687865856]⟩,⟨1467814,[0,0,0,0,0,0,10537882,671088640],[669644617,673376888,676617706,679559005,682090560,684256750,686310435,687865856]⟩]
private def profile3Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile3Hi : List ℕ := [669644617,673376888,676617706,679559005,682090560,684256750,686310435,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile3State : Saved := eval% run profile2State profile3Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile3Edge : run profile2State profile3Steps=profile3State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile3Good : Exact [1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile3Lo profile3Hi profile3State := by
  have legal : fits profile2Lo profile2Hi profile3Steps=true := by decide +kernel
  have valid := run_exact profile3Steps [118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile2Lo profile2Hi profile2State legal profile2Good
  rw [profile3Edge] at valid
  exact valid

private def profile4Steps : List Step := [⟨1555421,[0,0,0,0,0,0,10537882,671088640],[666922431,671200038,674932309,678173127,681114426,683645981,685812171,687865856]⟩,⟨2053685,[0,0,0,0,0,0,10537882,671088640],[664504103,668976116,673253723,676985994,680226812,683168111,685699666,687865856]⟩,⟨2166190,[0,0,0,0,0,0,10537882,671088640],[661125029,666670293,671142306,675419913,679152184,682393002,685334301,687865856]⟩,⟨2531555,[0,0,0,0,0,0,10537882,671088640],[657875384,663656584,669201848,673673861,677951468,681683739,684924557,687865856]⟩,⟨2941299,[0,0,0,0,0,0,10537882,671088640],[654541106,660816683,666597883,672143147,676615160,680892767,684625038,687865856]⟩,⟨3240818,[0,0,0,0,0,0,10537882,671088640],[651247594,657781924,664057501,669838701,675383965,679855978,684133585,687865856]⟩,⟨3732271,[0,0,0,0,0,0,10537882,671088640],[646721034,654979865,661514195,667789772,673570972,679116236,683588249,687865856]⟩,⟨4277607,[0,0,0,0,0,0,10537882,671088640],[640694585,650998641,659257472,665791802,672067379,677848579,683393843,687865856]⟩,⟨4472013,[0,0,0,0,0,0,10537882,671088640],[634103107,645166598,655470654,663729485,670263815,676539392,682320592,687865856]⟩,⟨5545264,[0,0,0,0,0,0,10537882,671088640],[628189794,639648371,650711862,661015918,669274749,675809079,682084656,687865856]⟩,⟨5781200,[0,0,0,0,0,0,10537882,671088640],[621690596,633970994,645429571,656493062,666797118,675055949,681590279,687865856]⟩,⟨6275577,[0,0,0,0,0,0,10537882,671088640],[614371137,627966173,640246571,651705148,662768639,673072695,681331526,687865856]⟩]
private def profile4Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile4Hi : List ℕ := [614371137,627966173,640246571,651705148,662768639,673072695,681331526,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile4State : Saved := eval% run profile3State profile4Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile4Edge : run profile3State profile4Steps=profile4State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile4Good : Exact [6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile4Lo profile4Hi profile4State := by
  have legal : fits profile3Lo profile3Hi profile4Steps=true := by decide +kernel
  have valid := run_exact profile4Steps [1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile3Lo profile3Hi profile3State legal profile3Good
  rw [profile4Edge] at valid
  exact valid

private def profile5Steps : List Step := [⟨6534330,[0,0,0,0,0,0,10537882,671088640],[606849623,620905467,634500503,646780901,658239478,669302969,679607025,687865856]⟩,⟨8258831,[0,0,0,0,0,0,10537882,671088640],[598570429,615108454,629164298,642759334,655039732,666498309,677561800,687865856]⟩,⟨10304056,[0,0,0,0,0,0,10537882,671088640],[590697525,608874485,625412510,639468354,653063390,665343788,676802365,687865856]⟩,⟨11063491,[0,0,0,0,0,0,10537882,671088640],[581826222,601761016,619937976,636476001,650531845,664126881,676407279,687865856]⟩,⟨11458577,[0,0,0,0,0,0,10537882,671088640],[571467656,593284799,613219593,631396553,647934578,661990422,675585458,687865856]⟩,⟨12280398,[0,0,0,0,0,0,10537882,671088640],[561274802,583748054,605565197,625499991,643676951,660214976,674270820,687865856]⟩,⟨13595036,[0,0,0,0,0,0,10537882,671088640],[550339257,574869838,597343090,619160233,639095027,657271987,673810012,687865856]⟩,⟨14055844,[0,0,0,0,0,0,10537882,671088640],[538416603,564395101,588925682,611398934,633216077,653150871,671327831,687865856]⟩,⟨16538025,[0,0,0,0,0,0,10537882,671088640],[528228595,554954628,580933126,605463707,627936959,649754102,669688896,687865856]⟩,⟨18176960,[0,0,0,0,0,0,10537882,671088640],[515697010,546405555,573131588,599110086,623640667,646113919,667931062,687865856]⟩,⟨19934794,[0,0,0,0,0,0,10537882,671088640],[498619829,535631804,566340349,593066382,619044880,643575461,666048713,687865856]⟩,⟨21817143,[0,0,0,0,0,0,10537882,671088640],[481458006,520436972,557448947,588157492,614883525,640862023,665392604,687865856]⟩]
private def profile5Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile5Hi : List ℕ := [481458006,520436972,557448947,588157492,614883525,640862023,665392604,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile5State : Saved := eval% run profile4State profile5Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile5Edge : run profile4State profile5Steps=profile5State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile5Good : Exact [21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile5Lo profile5Hi profile5State := by
  have legal : fits profile4Lo profile4Hi profile5Steps=true := by decide +kernel
  have valid := run_exact profile5Steps [6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile4Lo profile4Hi profile4State legal profile4Good
  rw [profile5Edge] at valid
  exact valid

private def profile6Steps : List Step := [⟨22473252,[0,0,0,0,0,0,10537882,671088640],[463939904,503931258,542910224,579922199,610630744,637356777,663335275,687865856]⟩,⟨24530581,[0,0,0,0,0,0,10537882,671088640],[446395322,488470485,528461839,567440805,604452780,635161325,661887358,687865856]⟩,⟨25978498,[0,0,0,0,0,0,10537882,671088640],[422358767,472373820,514448983,554440337,593419303,630431278,661139823,687865856]⟩,⟨26726033,[0,0,0,0,0,0,10537882,671088640],[395343476,449084800,499099853,541175016,581166370,620145336,657157311,687865856]⟩]
private def profile6Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile6Hi : List ℕ := [395343476,449084800,499099853,541175016,581166370,620145336,657157311,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile6State : Saved := eval% run profile5State profile6Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile6Edge : run profile5State profile6Steps=profile6State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile6Good : Exact [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile6Lo profile6Hi profile6State := by
  have legal : fits profile5Lo profile5Hi profile6Steps=true := by decide +kernel
  have valid := run_exact profile6Steps [21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile5Lo profile5Hi profile5State legal profile5Good
  rw [profile6Edge] at valid
  exact valid

private def profile7Steps : List Step := [⟨30708545,[0,0,0,0,0,0,10537882,671088640],[365642324,426052021,479793345,529808398,571883561,611874915,650853881,687865856]⟩,⟨37011975,[0,0,0,0,0,0,10537882,671088640],[340839784,402654299,463063996,516805320,566820373,608895536,648886890,687865856]⟩,⟨38978966,[0,0,0,0,0,0,10537882,671088640],[315121238,379818750,441633265,502042962,555784286,605799339,647874502,687865856]⟩]
private def profile7Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile7Hi : List ℕ := [315121238,379818750,441633265,502042962,555784286,605799339,647874502,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank0Eq : rankPair (rankAfter profile6State profile7Steps.reverse 0)=profile7Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank1Eq : rankPair (rankAfter profile6State profile7Steps.reverse 1)=profile7Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank2Eq : rankPair (rankAfter profile6State profile7Steps.reverse 2)=profile7Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank3Eq : rankPair (rankAfter profile6State profile7Steps.reverse 3)=profile7Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank4Eq : rankPair (rankAfter profile6State profile7Steps.reverse 4)=profile7Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank5Eq : rankPair (rankAfter profile6State profile7Steps.reverse 5)=profile7Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank6Eq : rankPair (rankAfter profile6State profile7Steps.reverse 6)=profile7Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile6State profile7Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rank7Eq : rankPair (rankAfter profile6State profile7Steps.reverse 7)=profile7Rank7 := by decide +kernel
private def profile7State : Saved := [profile7Rank0,profile7Rank1,profile7Rank2,profile7Rank3,profile7Rank4,profile7Rank5,profile7Rank6,profile7Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile7State) k = row (unpack (run profile6State profile7Steps)) k := by
  have point : row (unpack profile7State) k = rankAfter profile6State profile7Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile7Rank0.1,profile7Rank0.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile7Rank1.1,profile7Rank1.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile7Rank2.1,profile7Rank2.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile7Rank3.1,profile7Rank3.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile7Rank4.1,profile7Rank4.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile7Rank5.1,profile7Rank5.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile7Rank6.1,profile7Rank6.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile7Rank7.1,profile7Rank7.2⟩ : Window) =
        rankAfter profile6State profile7Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile7Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile6State profile7Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Good : Exact [38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile7Lo profile7Hi profile7State := by
  have legal : fits profile6Lo profile6Hi profile7Steps=true := by decide +kernel
  have valid := run_exact profile7Steps [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile6Lo profile6Hi profile6State legal profile6Good
  exact transfer_rows profile7Rows valid

private def profile8Steps : List Step := [⟨39991354,[0,0,0,0,0,0,10537882,671088640],[285902958,355112592,419810104,481624619,542034316,595775640,645790693,687865856]⟩,⟨42075163,[0,0,0,0,0,0,10537882,671088640],[252390093,327978121,397187755,461885267,523699782,584109479,637850803,687865856]⟩,⟨50015053,[0,0,0,0,0,0,10537882,671088640],[221751485,302405146,377993174,447202808,511900320,573714835,634124532,687865856]⟩]
private def profile8Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile8Hi : List ℕ := [221751485,302405146,377993174,447202808,511900320,573714835,634124532,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank0Eq : rankPair (rankAfter profile7State profile8Steps.reverse 0)=profile8Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank1Eq : rankPair (rankAfter profile7State profile8Steps.reverse 1)=profile8Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank2Eq : rankPair (rankAfter profile7State profile8Steps.reverse 2)=profile8Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank3Eq : rankPair (rankAfter profile7State profile8Steps.reverse 3)=profile8Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank4Eq : rankPair (rankAfter profile7State profile8Steps.reverse 4)=profile8Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank5Eq : rankPair (rankAfter profile7State profile8Steps.reverse 5)=profile8Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank6Eq : rankPair (rankAfter profile7State profile8Steps.reverse 6)=profile8Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile7State profile8Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rank7Eq : rankPair (rankAfter profile7State profile8Steps.reverse 7)=profile8Rank7 := by decide +kernel
private def profile8State : Saved := [profile8Rank0,profile8Rank1,profile8Rank2,profile8Rank3,profile8Rank4,profile8Rank5,profile8Rank6,profile8Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile8State) k = row (unpack (run profile7State profile8Steps)) k := by
  have point : row (unpack profile8State) k = rankAfter profile7State profile8Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile8Rank0.1,profile8Rank0.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile8Rank1.1,profile8Rank1.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile8Rank2.1,profile8Rank2.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile8Rank3.1,profile8Rank3.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile8Rank4.1,profile8Rank4.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile8Rank5.1,profile8Rank5.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile8Rank6.1,profile8Rank6.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile8Rank7.1,profile8Rank7.2⟩ : Window) =
        rankAfter profile7State profile8Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile8Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile7State profile8Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Good : Exact [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile8Lo profile8Hi profile8State := by
  have legal : fits profile7Lo profile7Hi profile8Steps=true := by decide +kernel
  have valid := run_exact profile8Steps [38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile7Lo profile7Hi profile7State legal profile7Good
  exact transfer_rows profile8Rows valid

private def profile9Steps : List Step := [⟨53741324,[0,0,0,0,0,0,10537882,671088640],[189523072,275492809,356146470,431734498,500944132,565641644,627456159,687865856]⟩,⟨60409697,[0,0,0,0,0,0,10537882,671088640],[160275841,249932769,335902506,416556167,492144195,561353829,626051341,687865856]⟩,⟨61814515,[0,0,0,0,0,0,10537882,671088640],[126681835,222090356,311747284,397717021,478370682,553958710,623168344,687865856]⟩]
private def profile9Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile9Hi : List ℕ := [126681835,222090356,311747284,397717021,478370682,553958710,623168344,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank0Eq : rankPair (rankAfter profile8State profile9Steps.reverse 0)=profile9Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank1Eq : rankPair (rankAfter profile8State profile9Steps.reverse 1)=profile9Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank2Eq : rankPair (rankAfter profile8State profile9Steps.reverse 2)=profile9Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank3Eq : rankPair (rankAfter profile8State profile9Steps.reverse 3)=profile9Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank4Eq : rankPair (rankAfter profile8State profile9Steps.reverse 4)=profile9Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank5Eq : rankPair (rankAfter profile8State profile9Steps.reverse 5)=profile9Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank6Eq : rankPair (rankAfter profile8State profile9Steps.reverse 6)=profile9Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile8State profile9Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rank7Eq : rankPair (rankAfter profile8State profile9Steps.reverse 7)=profile9Rank7 := by decide +kernel
private def profile9State : Saved := [profile9Rank0,profile9Rank1,profile9Rank2,profile9Rank3,profile9Rank4,profile9Rank5,profile9Rank6,profile9Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile9State) k = row (unpack (run profile8State profile9Steps)) k := by
  have point : row (unpack profile9State) k = rankAfter profile8State profile9Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile9Rank0.1,profile9Rank0.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile9Rank1.1,profile9Rank1.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile9Rank2.1,profile9Rank2.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile9Rank3.1,profile9Rank3.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile9Rank4.1,profile9Rank4.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile9Rank5.1,profile9Rank5.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile9Rank6.1,profile9Rank6.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile9Rank7.1,profile9Rank7.2⟩ : Window) =
        rankAfter profile8State profile9Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile9Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile8State profile9Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Good : Exact [61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile9Lo profile9Hi profile9State := by
  have legal : fits profile8Lo profile8Hi profile9Steps=true := by decide +kernel
  have valid := run_exact profile9Steps [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile8Lo profile8Hi profile8State legal profile8Good
  exact transfer_rows profile9Rows valid

private def profile10Steps : List Step := [⟨64697512,[0,0,0,0,0,0,10537882,671088640],[87876860,191379347,286787868,376444796,462414533,543068194,618656222,687865856]⟩,⟨69209634,[0,0,0,0,0,0,10537882,671088640],[49349154,157086494,260588981,355997502,445654430,531624167,612277828,687865856]⟩,⟨75588028,[0,0,0,0,0,0,10537882,671088640],[8341628,124937182,232674522,336177009,431585530,521242458,607212195,687865856]⟩]
private def profile10Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile10Hi : List ℕ := [8341628,124937182,232674522,336177009,431585530,521242458,607212195,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank0Eq : rankPair (rankAfter profile9State profile10Steps.reverse 0)=profile10Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank1Eq : rankPair (rankAfter profile9State profile10Steps.reverse 1)=profile10Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank2Eq : rankPair (rankAfter profile9State profile10Steps.reverse 2)=profile10Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank3Eq : rankPair (rankAfter profile9State profile10Steps.reverse 3)=profile10Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank4Eq : rankPair (rankAfter profile9State profile10Steps.reverse 4)=profile10Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank5Eq : rankPair (rankAfter profile9State profile10Steps.reverse 5)=profile10Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank6Eq : rankPair (rankAfter profile9State profile10Steps.reverse 6)=profile10Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile9State profile10Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rank7Eq : rankPair (rankAfter profile9State profile10Steps.reverse 7)=profile10Rank7 := by decide +kernel
private def profile10State : Saved := [profile10Rank0,profile10Rank1,profile10Rank2,profile10Rank3,profile10Rank4,profile10Rank5,profile10Rank6,profile10Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile10State) k = row (unpack (run profile9State profile10Steps)) k := by
  have point : row (unpack profile10State) k = rankAfter profile9State profile10Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile10Rank0.1,profile10Rank0.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile10Rank1.1,profile10Rank1.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile10Rank2.1,profile10Rank2.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile10Rank3.1,profile10Rank3.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile10Rank4.1,profile10Rank4.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile10Rank5.1,profile10Rank5.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile10Rank6.1,profile10Rank6.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile10Rank7.1,profile10Rank7.2⟩ : Window) =
        rankAfter profile9State profile10Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile10Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile9State profile10Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Good : Exact [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile10Lo profile10Hi profile10State := by
  have legal : fits profile9Lo profile9Hi profile10Steps=true := by decide +kernel
  have valid := run_exact profile10Steps [61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile9Lo profile9Hi profile9State legal profile9Good
  exact transfer_rows profile10Rows valid

private def profile11Steps : List Step := [⟨80653661,[0,0,0,0,0,0,10537882,671088640],[0,88995289,205590843,313328183,416830670,512239191,601896119,687865856]⟩,⟨85969737,[0,0,0,0,0,0,10537882,671088640],[0,46541423,174965026,291560580,399297920,502800407,598208928,687865856]⟩,⟨89656928,[0,0,0,0,0,0,10537882,671088640],[0,5305134,136198351,264621954,381217508,488954848,592457335,687865856]⟩]
private def profile11Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile11Hi : List ℕ := [0,5305134,136198351,264621954,381217508,488954848,592457335,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank0Eq : rankPair (rankAfter profile10State profile11Steps.reverse 0)=profile11Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank1Eq : rankPair (rankAfter profile10State profile11Steps.reverse 1)=profile11Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank2Eq : rankPair (rankAfter profile10State profile11Steps.reverse 2)=profile11Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank3Eq : rankPair (rankAfter profile10State profile11Steps.reverse 3)=profile11Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank4Eq : rankPair (rankAfter profile10State profile11Steps.reverse 4)=profile11Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank5Eq : rankPair (rankAfter profile10State profile11Steps.reverse 5)=profile11Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank6Eq : rankPair (rankAfter profile10State profile11Steps.reverse 6)=profile11Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile10State profile11Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rank7Eq : rankPair (rankAfter profile10State profile11Steps.reverse 7)=profile11Rank7 := by decide +kernel
private def profile11State : Saved := [profile11Rank0,profile11Rank1,profile11Rank2,profile11Rank3,profile11Rank4,profile11Rank5,profile11Rank6,profile11Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile11State) k = row (unpack (run profile10State profile11Steps)) k := by
  have point : row (unpack profile11State) k = rankAfter profile10State profile11Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile11Rank0.1,profile11Rank0.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile11Rank1.1,profile11Rank1.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile11Rank2.1,profile11Rank2.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile11Rank3.1,profile11Rank3.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile11Rank4.1,profile11Rank4.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile11Rank5.1,profile11Rank5.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile11Rank6.1,profile11Rank6.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile11Rank7.1,profile11Rank7.2⟩ : Window) =
        rankAfter profile10State profile11Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile11Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile10State profile11Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Good : Exact [89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile11Lo profile11Hi profile11State := by
  have legal : fits profile10Lo profile10Hi profile11Steps=true := by decide +kernel
  have valid := run_exact profile11Steps [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile10Lo profile10Hi profile10State legal profile10Good
  exact transfer_rows profile11Rows valid

private def profile12Steps : List Step := [⟨95408521,[0,0,0,0,0,0,10537882,671088640],[0,0,100713655,231606872,360030475,476626029,584363369,687865856]⟩,⟨103502487,[0,0,0,0,0,0,10537882,671088640],[0,0,60436354,204216142,335109359,463532962,580128516,687865856]⟩,⟨107737340,[0,0,0,0,0,0,10537882,671088640],[0,0,21706506,168173694,311953482,442846699,571270302,687865856]⟩]
private def profile12Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile12Hi : List ℕ := [0,0,21706506,168173694,311953482,442846699,571270302,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank0Eq : rankPair (rankAfter profile11State profile12Steps.reverse 0)=profile12Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank1Eq : rankPair (rankAfter profile11State profile12Steps.reverse 1)=profile12Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank2Eq : rankPair (rankAfter profile11State profile12Steps.reverse 2)=profile12Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank3Eq : rankPair (rankAfter profile11State profile12Steps.reverse 3)=profile12Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank4Eq : rankPair (rankAfter profile11State profile12Steps.reverse 4)=profile12Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank5Eq : rankPair (rankAfter profile11State profile12Steps.reverse 5)=profile12Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank6Eq : rankPair (rankAfter profile11State profile12Steps.reverse 6)=profile12Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile11State profile12Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rank7Eq : rankPair (rankAfter profile11State profile12Steps.reverse 7)=profile12Rank7 := by decide +kernel
private def profile12State : Saved := [profile12Rank0,profile12Rank1,profile12Rank2,profile12Rank3,profile12Rank4,profile12Rank5,profile12Rank6,profile12Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile12State) k = row (unpack (run profile11State profile12Steps)) k := by
  have point : row (unpack profile12State) k = rankAfter profile11State profile12Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile12Rank0.1,profile12Rank0.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile12Rank1.1,profile12Rank1.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile12Rank2.1,profile12Rank2.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile12Rank3.1,profile12Rank3.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile12Rank4.1,profile12Rank4.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile12Rank5.1,profile12Rank5.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile12Rank6.1,profile12Rank6.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile12Rank7.1,profile12Rank7.2⟩ : Window) =
        rankAfter profile11State profile12Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile12Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile11State profile12Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Good : Exact [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile12Lo profile12Hi profile12State := by
  have legal : fits profile11Lo profile11Hi profile12Steps=true := by decide +kernel
  have valid := run_exact profile12Steps [89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile11Lo profile11Hi profile11State legal profile11Good
  exact transfer_rows profile12Rows valid

private def profile13Steps : List Step := [⟨116595554,[0,0,0,0,0,0,10537882,671088640],[0,0,0,138302060,284769248,428549036,559442253,687865856]⟩,⟨128423603,[0,0,0,0,0,0,10537882,671088640],[0,0,0,111969897,266725663,413192851,556972639,687865856]⟩,⟨130893217,[0,0,0,0,0,0,10537882,671088640],[0,0,0,82389489,242863114,397618880,544086068,687865856]⟩]
private def profile13Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile13Hi : List ℕ := [0,0,0,82389489,242863114,397618880,544086068,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank0Eq : rankPair (rankAfter profile12State profile13Steps.reverse 0)=profile13Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank1Eq : rankPair (rankAfter profile12State profile13Steps.reverse 1)=profile13Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank2Eq : rankPair (rankAfter profile12State profile13Steps.reverse 2)=profile13Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank3Eq : rankPair (rankAfter profile12State profile13Steps.reverse 3)=profile13Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank4Eq : rankPair (rankAfter profile12State profile13Steps.reverse 4)=profile13Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank5Eq : rankPair (rankAfter profile12State profile13Steps.reverse 5)=profile13Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank6Eq : rankPair (rankAfter profile12State profile13Steps.reverse 6)=profile13Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile12State profile13Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rank7Eq : rankPair (rankAfter profile12State profile13Steps.reverse 7)=profile13Rank7 := by decide +kernel
private def profile13State : Saved := [profile13Rank0,profile13Rank1,profile13Rank2,profile13Rank3,profile13Rank4,profile13Rank5,profile13Rank6,profile13Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile13State) k = row (unpack (run profile12State profile13Steps)) k := by
  have point : row (unpack profile13State) k = rankAfter profile12State profile13Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile13Rank0.1,profile13Rank0.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile13Rank1.1,profile13Rank1.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile13Rank2.1,profile13Rank2.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile13Rank3.1,profile13Rank3.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile13Rank4.1,profile13Rank4.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile13Rank5.1,profile13Rank5.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile13Rank6.1,profile13Rank6.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile13Rank7.1,profile13Rank7.2⟩ : Window) =
        rankAfter profile12State profile13Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile13Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile12State profile13Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Good : Exact [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile13Lo profile13Hi profile13State := by
  have legal : fits profile12Lo profile12Hi profile13Steps=true := by decide +kernel
  have valid := run_exact profile13Steps [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile12Lo profile12Hi profile12State legal profile12Good
  exact transfer_rows profile13Rows valid

private def profile14Steps : List Step := [⟨143779788,[0,0,0,0,0,0,10537882,671088640],[0,0,0,56823597,226169277,386642902,541398668,687865856]⟩,⟨146467188,[0,0,0,0,0,0,10537882,671088640],[0,0,0,21549515,203290785,372636465,533110090,687865856]⟩,⟨154755766,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,176305281,358046551,527392231,687865856]⟩]
private def profile14Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile14Hi : List ℕ := [0,0,0,0,176305281,358046551,527392231,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank0Eq : rankPair (rankAfter profile13State profile14Steps.reverse 0)=profile14Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank1Eq : rankPair (rankAfter profile13State profile14Steps.reverse 1)=profile14Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank2Eq : rankPair (rankAfter profile13State profile14Steps.reverse 2)=profile14Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank3Eq : rankPair (rankAfter profile13State profile14Steps.reverse 3)=profile14Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank4Eq : rankPair (rankAfter profile13State profile14Steps.reverse 4)=profile14Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank5Eq : rankPair (rankAfter profile13State profile14Steps.reverse 5)=profile14Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank6Eq : rankPair (rankAfter profile13State profile14Steps.reverse 6)=profile14Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile13State profile14Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rank7Eq : rankPair (rankAfter profile13State profile14Steps.reverse 7)=profile14Rank7 := by decide +kernel
private def profile14State : Saved := [profile14Rank0,profile14Rank1,profile14Rank2,profile14Rank3,profile14Rank4,profile14Rank5,profile14Rank6,profile14Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile14State) k = row (unpack (run profile13State profile14Steps)) k := by
  have point : row (unpack profile14State) k = rankAfter profile13State profile14Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile14Rank0.1,profile14Rank0.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile14Rank1.1,profile14Rank1.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile14Rank2.1,profile14Rank2.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile14Rank3.1,profile14Rank3.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile14Rank4.1,profile14Rank4.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile14Rank5.1,profile14Rank5.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile14Rank6.1,profile14Rank6.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile14Rank7.1,profile14Rank7.2⟩ : Window) =
        rankAfter profile13State profile14Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile14Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile13State profile14Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Good : Exact [154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile14Lo profile14Hi profile14State := by
  have legal : fits profile13Lo profile13Hi profile14Steps=true := by decide +kernel
  have valid := run_exact profile14Steps [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile13Lo profile13Hi profile13State legal profile13Good
  exact transfer_rows profile14Rows valid

private def profile15Steps : List Step := [⟨160473625,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,148590675,336778906,518520176,687865856]⟩,⟨169345680,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,126461071,317936355,506124586,687865856]⟩,⟨181741270,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,110023958,308202341,499677625,687865856]⟩]
private def profile15Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile15Hi : List ℕ := [0,0,0,0,110023958,308202341,499677625,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank0Eq : rankPair (rankAfter profile14State profile15Steps.reverse 0)=profile15Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank1Eq : rankPair (rankAfter profile14State profile15Steps.reverse 1)=profile15Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank2Eq : rankPair (rankAfter profile14State profile15Steps.reverse 2)=profile15Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank3Eq : rankPair (rankAfter profile14State profile15Steps.reverse 3)=profile15Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank4Eq : rankPair (rankAfter profile14State profile15Steps.reverse 4)=profile15Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank5Eq : rankPair (rankAfter profile14State profile15Steps.reverse 5)=profile15Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank6Eq : rankPair (rankAfter profile14State profile15Steps.reverse 6)=profile15Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile15Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile14State profile15Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rank7Eq : rankPair (rankAfter profile14State profile15Steps.reverse 7)=profile15Rank7 := by decide +kernel
private def profile15State : Saved := [profile15Rank0,profile15Rank1,profile15Rank2,profile15Rank3,profile15Rank4,profile15Rank5,profile15Rank6,profile15Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile15State) k = row (unpack (run profile14State profile15Steps)) k := by
  have point : row (unpack profile15State) k = rankAfter profile14State profile15Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile15Rank0.1,profile15Rank0.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile15Rank1.1,profile15Rank1.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile15Rank2.1,profile15Rank2.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile15Rank3.1,profile15Rank3.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile15Rank4.1,profile15Rank4.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile15Rank5.1,profile15Rank5.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile15Rank6.1,profile15Rank6.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile15Rank7.1,profile15Rank7.2⟩ : Window) =
        rankAfter profile14State profile15Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile15Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile14State profile15Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile15Good : Exact [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile15Lo profile15Hi profile15State := by
  have legal : fits profile14Lo profile14Hi profile15Steps=true := by decide +kernel
  have valid := run_exact profile15Steps [154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile14Lo profile14Hi profile14State legal profile14Good
  exact transfer_rows profile15Rows valid

private def profile16Steps : List Step := [⟨188188231,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,78865637,298212189,496390572,687865856]⟩,⟨191475284,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,35969527,270340921,489687473,687865856]⟩,⟨198178383,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,234147910,468519304,687865856]⟩]
private def profile16Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile16Hi : List ℕ := [0,0,0,0,0,234147910,468519304,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank0Eq : rankPair (rankAfter profile15State profile16Steps.reverse 0)=profile16Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank1Eq : rankPair (rankAfter profile15State profile16Steps.reverse 1)=profile16Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank2Eq : rankPair (rankAfter profile15State profile16Steps.reverse 2)=profile16Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank3Eq : rankPair (rankAfter profile15State profile16Steps.reverse 3)=profile16Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank4Eq : rankPair (rankAfter profile15State profile16Steps.reverse 4)=profile16Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank5Eq : rankPair (rankAfter profile15State profile16Steps.reverse 5)=profile16Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank6Eq : rankPair (rankAfter profile15State profile16Steps.reverse 6)=profile16Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile16Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile15State profile16Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rank7Eq : rankPair (rankAfter profile15State profile16Steps.reverse 7)=profile16Rank7 := by decide +kernel
private def profile16State : Saved := [profile16Rank0,profile16Rank1,profile16Rank2,profile16Rank3,profile16Rank4,profile16Rank5,profile16Rank6,profile16Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile16State) k = row (unpack (run profile15State profile16Steps)) k := by
  have point : row (unpack profile16State) k = rankAfter profile15State profile16Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile16Rank0.1,profile16Rank0.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile16Rank1.1,profile16Rank1.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile16Rank2.1,profile16Rank2.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile16Rank3.1,profile16Rank3.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile16Rank4.1,profile16Rank4.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile16Rank5.1,profile16Rank5.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile16Rank6.1,profile16Rank6.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile16Rank7.1,profile16Rank7.2⟩ : Window) =
        rankAfter profile15State profile16Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile16Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile15State profile16Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile16Good : Exact [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile16Lo profile16Hi profile16State := by
  have legal : fits profile15Lo profile15Hi profile16Steps=true := by decide +kernel
  have valid := run_exact profile16Steps [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile15Lo profile15Hi profile15State legal profile15Good
  exact transfer_rows profile16Rows valid

private def profile17Steps : List Step := [⟨219346552,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,211327593,453494462,687865856]⟩,⟨234371394,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,187359412,445698987,687865856]⟩,⟨242166869,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,162803139,429526281,687865856]⟩]
private def profile17Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile17Hi : List ℕ := [0,0,0,0,0,162803139,429526281,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank0 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank0Eq : rankPair (rankAfter profile16State profile17Steps.reverse 0)=profile17Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank1 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank1Eq : rankPair (rankAfter profile16State profile17Steps.reverse 1)=profile17Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank2 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank2Eq : rankPair (rankAfter profile16State profile17Steps.reverse 2)=profile17Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank3 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank3Eq : rankPair (rankAfter profile16State profile17Steps.reverse 3)=profile17Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank4 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank4Eq : rankPair (rankAfter profile16State profile17Steps.reverse 4)=profile17Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank5 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank5Eq : rankPair (rankAfter profile16State profile17Steps.reverse 5)=profile17Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank6 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank6Eq : rankPair (rankAfter profile16State profile17Steps.reverse 6)=profile17Rank6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile17Rank7 : ℕ × ℕ := eval% rankPair (rankAfter profile16State profile17Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rank7Eq : rankPair (rankAfter profile16State profile17Steps.reverse 7)=profile17Rank7 := by decide +kernel
private def profile17State : Saved := [profile17Rank0,profile17Rank1,profile17Rank2,profile17Rank3,profile17Rank4,profile17Rank5,profile17Rank6,profile17Rank7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Rows (k : ℕ) (hk : k≤7) :
    row (unpack profile17State) k = row (unpack (run profile16State profile17Steps)) k := by
  have point : row (unpack profile17State) k = rankAfter profile16State profile17Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨profile17Rank0.1,profile17Rank0.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile17Rank1.1,profile17Rank1.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile17Rank2.1,profile17Rank2.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile17Rank3.1,profile17Rank3.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile17Rank4.1,profile17Rank4.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile17Rank5.1,profile17Rank5.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile17Rank6.1,profile17Rank6.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank6Eq.symm).trans
        (unpack_pair _)
    · change (⟨profile17Rank7.1,profile17Rank7.2⟩ : Window) =
        rankAfter profile16State profile17Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) profile17Rank7Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match profile16State profile17Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile17Good : Exact [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile17Lo profile17Hi profile17State := by
  have legal : fits profile16Lo profile16Hi profile17Steps=true := by decide +kernel
  have valid := run_exact profile17Steps [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile16Lo profile16Hi profile16State legal profile16Good
  exact transfer_rows profile17Rows valid

private def profile18Steps : List Step := [⟨258339575,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,141463695,421142714,687865856]⟩,⟨266723142,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,101185935,408186837,687865856]⟩,⟨279679019,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,69122813,380864954,687865856]⟩,⟨307000902,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,19198016,376123715,687865856]⟩]
private def profile18Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile18Hi : List ℕ := [0,0,0,0,0,19198016,376123715,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile18State : Saved := eval% run profile17State profile18Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile18Edge : run profile17State profile18Steps=profile18State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile18Good : Exact [307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile18Lo profile18Hi profile18State := by
  have legal : fits profile17Lo profile17Hi profile18Steps=true := by decide +kernel
  have valid := run_exact profile18Steps [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile17Lo profile17Hi profile17State legal profile17Good
  rw [profile18Edge] at valid
  exact valid

private def profile19Steps : List Step := [⟨311742141,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,330940157,687865856]⟩,⟨356925699,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,314840749,687865856]⟩,⟨373025107,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,286805681,687865856]⟩,⟨401060175,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,269243577,687865856]⟩]
private def profile19Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile19Hi : List ℕ := [0,0,0,0,0,0,269243577,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile19State : Saved := eval% run profile18State profile19Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile19Edge : run profile18State profile19Steps=profile19State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile19Good : Exact [401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile19Lo profile19Hi profile19State := by
  have legal : fits profile18Lo profile18Hi profile19Steps=true := by decide +kernel
  have valid := run_exact profile19Steps [307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile18Lo profile18Hi profile18State legal profile18Good
  rw [profile19Edge] at valid
  exact valid

private def profile20Steps : List Step := [⟨418622279,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,251110918,687865856]⟩,⟨436754938,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,244937799,687865856]⟩,⟨442928057,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,226025360,687865856]⟩,⟨461840496,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,193166707,687865856]⟩,⟨494699149,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,172628276,687865856]⟩,⟨515237580,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,151456866,687865856]⟩,⟨536408990,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,144256846,687865856]⟩,⟨543609010,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,122221416,687865856]⟩,⟨565644440,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,99522767,687865856]⟩,⟨588343089,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,84015378,687865856]⟩,⟨603850478,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,76147723,687865856]⟩,⟨611718133,[0,0,0,0,0,0,10537882,671088640],[0,0,0,0,0,0,27315098,687865856]⟩]
private def profile20Lo : List ℕ := [0,0,0,0,0,0,10537882,671088640]
private def profile20Hi : List ℕ := [0,0,0,0,0,0,27315098,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile20State : Saved := eval% run profile19State profile20Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile20Edge : run profile19State profile20Steps=profile20State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile20Good : Exact [611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile20Lo profile20Hi profile20State := by
  have legal : fits profile19Lo profile19Hi profile20Steps=true := by decide +kernel
  have valid := run_exact profile20Steps [401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile19Lo profile19Hi profile19State legal profile19Good
  rw [profile20Edge] at valid
  exact valid

private def profile21Steps : List Step := [⟨660550758,[0,0,0,0,0,0,0,671088640],[0,0,0,0,0,0,0,687865856]⟩,⟨703429984,[0,0,0,0,0,0,0,671088640],[0,0,0,0,0,0,0,687865856]⟩,⟨712250315,[0,0,0,0,0,0,0,671088640],[0,0,0,0,0,0,0,687865856]⟩]
private def profile21Lo : List ℕ := [0,0,0,0,0,0,0,671088640]
private def profile21Hi : List ℕ := [0,0,0,0,0,0,0,687865856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile21State : Saved := eval% run profile20State profile21Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile21Edge : run profile20State profile21Steps=profile21State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile21Good : Exact gapWeights profile21Lo profile21Hi profile21State := by
  have legal : fits profile20Lo profile20Hi profile21Steps=true := by decide +kernel
  have valid := run_exact profile21Steps [611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile20Lo profile20Hi profile20State legal profile20Good
  rw [profile21Edge] at valid
  exact valid

abbrev terminal : Window := row (unpack profile21State) 7
theorem bounds (q : ℕ) (lo : 671088640≤q) (hi : q<687865856) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 7 gapWeights) 7).testBit q :=
  profile21Good 7 (by decide) q lo hi
end SevenBand

namespace Pilot
open Finset FourthQuotientCount

private def publicBit := (fun (ws : List ℕ) (q : ℕ) =>
  let row := fun (table : List ℕ) (k : ℕ) => table[k]?.getD 0
  let step := fun (w : ℕ) (old : List ℕ) =>
    (List.range 8).map fun
      | 0 => row old 0
      | k+1 => row old (k+1) ||| (row old k <<< w)
  (row (ws.foldr step [1]) 7).testBit q = true)

private theorem dense_fold (ws : List ℕ) :
    FourthPaged.dense 7 ws = ws.foldr
      (fun w (old : List ℕ) => (List.range 8).map fun
        | 0 => old[0]?.getD 0
        | k+1 => old[k+1]?.getD 0 ||| (old[k]?.getD 0 <<< w)) [1] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [FourthPaged.dense,List.foldr_cons,← ih] <;> rfl

private theorem publicBit_iff (ws : List ℕ) (q : ℕ) :
    publicBit ws q ↔ (lookup (FourthPaged.dense 7 ws) 7).testBit q = true := by
  rw [dense_fold] <;> rfl

open Finset FourthWindow
open scoped Classical

private def slice (v offset start width : ℕ) : ℕ :=
  if offset ≤ start then FourthWindow.trim (v >>> (start-offset)) width
  else if width < offset-start then 0
  else FourthWindow.trim ((FourthWindow.trim v width) <<< (offset-start)) width

private theorem sevenWindowSlice_bit (v offset start width q : ℕ) (hq : q < width) :
    (slice v offset start width).testBit q = (v <<< offset).testBit (start+q) := by
  unfold slice
  by_cases before : offset ≤ start
  · simp only [if_pos before,trim_bit _ _ _ hq,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    have reaches : offset ≤ start+q := by omega
    simp [reaches, show (start-offset)+q=start+q-offset by omega]
  · simp only [if_neg before]
    by_cases reach : offset-start ≤ q
    · have within : ¬ width < offset-start := by omega
      have later : offset ≤ start+q := by omega
      have inner : q-(offset-start)<width := by omega
      simp only [if_neg within, trim_bit _ _ _ hq, Nat.testBit_shiftLeft,
        decide_eq_true reach, decide_eq_true later, Bool.true_and]
      rw [trim_bit _ _ _ inner]
      rw [show q-(offset-start)=start+q-offset by omega]
    · have earlier : ¬ offset ≤ start+q := by omega
      by_cases far : width < offset-start
      · simp [far, Nat.testBit_shiftLeft, earlier]
      · simp [far,trim_bit _ _ _ hq,Nat.testBit_shiftLeft,reach,earlier]


def indicated (start len : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: rest =>
    if start≤x ∧ x<start+len then (1 <<< (x-start)) ||| indicated start len rest
    else indicated start len rest

theorem indicated_bit (start len i : ℕ) (xs : List ℕ) (h : i<len) :
    (indicated start len xs).testBit i=true ↔ start+i∈xs := by
  induction xs with
  | nil => simp [indicated]
  | cons x xs ih =>
    by_cases z : start≤x ∧ x<start+len
    · have eq : x-start=i ↔ start+i=x := by omega
      simp only [indicated,if_pos z,Nat.testBit_lor,Nat.one_shiftLeft,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq,ih,eq,List.mem_cons]
    · have ne : start+i≠x := by omega
      simp [indicated,z,ih,ne]


private def gaps : List ℕ := [388498007,389522875,391161148,391879749,399211736,410530160,413608543,414745605,418103479,420568071,422699694,428024152,431057615,432595785,439125311,445181192,446192930,446201640,449768788,453245352,453511215,455712154,487527236,488176612,518067655,547945620,549925117,557827601,575889081,660329645,716306293]

private def omittedTile (v offset a n : ℕ) := slice v offset a n ^^^ ((1 <<< n)-1)

private theorem omittedTile_bit (v offset a n i : ℕ) (h : i<n) :
    (omittedTile v offset a n).testBit i=true ↔ (v <<< offset).testBit (a+i)=false := by
  simp only [omittedTile,Nat.testBit_xor,sevenWindowSlice_bit _ _ _ _ _ h,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one,h,decide_true]
  cases (v <<< offset).testBit (a+i) <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def firstHalf :
    omittedTile SevenBand.terminal.bits SevenBand.terminal.offset 671088640 8388608 =
      indicated 671088640 8388608 gaps := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def latterHalf :
    omittedTile SevenBand.terminal.bits SevenBand.terminal.offset 679477248 8388608 =
      indicated 679477248 8388608 gaps := by decide +kernel

private theorem exactTile (v offset a n : ℕ) (q : ℕ)
    (lo : a≤q) (hi : q<a+n)
    (eq : omittedTile v offset a n = indicated a n gaps) :
    (v <<< offset).testBit q=false ↔ q∈gaps := by
  have within : q-a<n := by omega
  have restore : a+(q-a)=q := by omega
  have bits := omittedTile_bit v offset a n (q-a) within
  rw [eq,indicated_bit _ _ _ _ within,restore] at bits
  exact bits.symm

private theorem not_true_iff_false_bit (bit : Bool) :
    (¬ bit = true) ↔ bit = false := by
  cases bit <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro q lo hi
  have localHit : (SevenBand.terminal.bits <<< SevenBand.terminal.offset).testBit q=false ↔ q∈gaps := by
    by_cases left : q<679477248
    · exact exactTile _ _ 671088640 8388608 q lo (by omega) firstHalf
    · exact exactTile _ _ 679477248 8388608 q (by omega) (by omega) latterHalf
  have actual := SevenBand.bounds q lo hi
  change (SevenBand.terminal.bits <<< SevenBand.terminal.offset).testBit q =
    (lookup (FourthPaged.dense 7 SevenBand.gapWeights) 7).testBit q at actual
  rw [actual] at localHit
  change (¬ publicBit (([643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)) q) ↔ q ∈ ((([2622039,1024868,1638273,718601,7331987,11318424,3078383,1137062,3357874,2464592,2131623,5324458,3033463,1538170,6529526,6055881,1011738,8710,3567148,3476564,265863,2200939,31815082,649376,29891043,29877965,1979497,7902484,18061480,84440564,55976648] : List ℕ).foldl (fun (s : ℕ × List ℕ) d => (s.1+d,(s.1+d)::s.2)) (385875968,[])).2.reverse).toFinset
  have exactWeights : (([643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)) = SevenBand.gapWeights := by decide +kernel
  have exactGaps : ((([2622039,1024868,1638273,718601,7331987,11318424,3078383,1137062,3357874,2464592,2131623,5324458,3033463,1538170,6529526,6055881,1011738,8710,3567148,3476564,265863,2200939,31815082,649376,29891043,29877965,1979497,7902484,18061480,84440564,55976648] : List ℕ).foldl (fun (s : ℕ × List ℕ) d => (s.1+d,(s.1+d)::s.2)) (385875968,[])).2.reverse) = gaps := by decide +kernel
  rw [exactWeights,exactGaps,publicBit_iff,List.mem_toFinset]
  exact (not_true_iff_false_bit _).trans localHit

end Pilot

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := Pilot.result
