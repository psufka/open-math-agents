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
    limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i ∧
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
  have current := demand k hk
  have same := old k hk q (current.1.trans lower) (lt_of_lt_of_le upper current.2.1)
  rw [at_row _ _ _ hk,dense_step 7 _ _ _ hk]
  cases k with
  | zero =>
    rw [next,FourthPaged.denseCell,clip_bit _ lower upper,same]
  | succ k =>
    simp only [next,FourthPaged.denseCell,expand_union,Nat.testBit_lor,clip_bit _ lower upper,
      same,expand_shift,Nat.testBit_shiftLeft]
    by_cases shiftOK : t.weight≤q
    · have prev := (demand k (by omega)).2.2 (by omega)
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
private def seedLo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def seedHi : List ℕ := [704637878,704640825,704641991,704642534,704642882,704643001,704643062,704643072]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def profile1Steps : List Step := [⟨10,[0,0,0,0,0,0,0,687865856],[704634040,704637888,704640835,704642001,704642544,704642892,704643011,704643072]⟩,⟨61,[0,0,0,0,0,0,0,687865856],[704626292,704634101,704637949,704640896,704642062,704642605,704642953,704643072]⟩,⟨119,[0,0,0,0,0,0,0,687865856],[704614637,704626411,704634220,704638068,704641015,704642181,704642724,704643072]⟩,⟨348,[0,0,0,0,0,0,0,687865856],[704600740,704614985,704626759,704634568,704638416,704641363,704642529,704643072]⟩,⟨543,[0,0,0,0,0,0,0,687865856],[704580951,704601283,704615528,704627302,704635111,704638959,704641906,704643072]⟩,⟨1166,[0,0,0,0,0,0,0,687865856],[704549240,704582117,704602449,704616694,704628468,704636277,704640125,704643072]⟩]
private def profile1Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile1Hi : List ℕ := [704549240,704582117,704602449,704616694,704628468,704636277,704640125,704643072]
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

private def profile2Steps : List Step := [⟨2947,[0,0,0,0,0,0,0,687865856],[704501698,704552187,704585064,704605396,704619641,704631415,704639224,704643072]⟩,⟨3848,[0,0,0,0,0,0,0,687865856],[704447855,704505546,704556035,704588912,704609244,704623489,704635263,704643072]⟩,⟨7809,[0,0,0,0,0,0,0,687865856],[704371701,704455664,704513355,704563844,704596721,704617053,704631298,704643072]⟩,⟨11774,[0,0,0,0,0,0,0,687865856],[704277593,704383475,704467438,704525129,704575618,704608495,704628827,704643072]⟩,⟨14245,[0,0,0,0,0,0,0,687865856],[704173512,704291838,704397720,704481683,704539374,704589863,704622740,704643072]⟩,⟨20332,[0,0,0,0,0,0,0,687865856],[704031552,704193844,704312170,704418052,704502015,704559706,704610195,704643072]⟩,⟨32877,[0,0,0,0,0,0,0,687865856],[703866686,704064429,704226721,704345047,704450929,704534892,704592583,704643072]⟩,⟨50489,[0,0,0,0,0,0,0,687865856],[703655749,703917175,704114918,704277210,704395536,704501418,704585381,704643072]⟩,⟨57691,[0,0,0,0,0,0,0,687865856],[703344568,703713440,703974866,704172609,704334901,704453227,704559109,704643072]⟩,⟨83963,[0,0,0,0,0,0,0,687865856],[702994946,703428531,703797403,704058829,704256572,704418864,704537190,704643072]⟩,⟨105882,[0,0,0,0,0,0,0,687865856],[702631866,703100828,703534413,703903285,704164711,704362454,704524746,704643072]⟩,⟨118326,[0,0,0,0,0,0,0,687865856],[702204027,702750192,703219154,703652739,704021611,704283037,704480780,704643072]⟩]
private def profile2Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile2Hi : List ℕ := [702204027,702750192,703219154,703652739,704021611,704283037,704480780,704643072]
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

private def profile3Steps : List Step := [⟨162292,[0,0,0,0,0,0,0,687865856],[701778160,702366319,702912484,703381446,703815031,704183903,704445329,704643072]⟩,⟨197743,[0,0,0,0,0,0,0,687865856],[701296539,701975903,702564062,703110227,703579189,704012774,704381646,704643072]⟩,⟨261426,[0,0,0,0,0,0,0,687865856],[700474029,701557965,702237329,702825488,703371653,703840615,704274200,704643072]⟩,⟨368872,[0,0,0,0,0,0,0,687865856],[699615818,700842901,701926837,702606201,703194360,703740525,704209487,704643072]⟩,⟨433585,[0,0,0,0,0,0,0,687865856],[698581589,700049403,701276486,702360422,703039786,703627945,704174110,704643072]⟩,⟨468962,[0,0,0,0,0,0,0,687865856],[697495130,699050551,700518365,701745448,702829384,703508748,704096907,704643072]⟩,⟨546165,[0,0,0,0,0,0,0,687865856],[695987610,698041295,699596716,701064530,702291613,703375549,704054913,704643072]⟩,⟨588159,[0,0,0,0,0,0,0,687865856],[694409579,696575769,698629454,700184875,701652689,702879772,703963708,704643072]⟩,⟨679364,[0,0,0,0,0,0,0,687865856],[692557388,695088943,697255133,699308818,700864239,702332053,703559136,704643072]⟩,⟨1083936,[0,0,0,0,0,0,0,687865856],[690700025,693641324,696172879,698339069,700392754,701948175,703415989,704643072]⟩,⟨1227083,[0,0,0,0,0,0,0,687865856],[688686290,691927108,694868407,697399962,699566152,701619837,703175258,704643072]⟩,⟨1467814,[0,0,0,0,0,0,0,687865856],[686421833,690154104,693394922,696336221,698867776,701033966,703087651,704643072]⟩]
private def profile3Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile3Hi : List ℕ := [686421833,690154104,693394922,696336221,698867776,701033966,703087651,704643072]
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

private def profile4Steps : List Step := [⟨1555421,[0,0,0,0,0,0,0,687865856],[683699647,687977254,691709525,694950343,697891642,700423197,702589387,704643072]⟩,⟨2053685,[0,0,0,0,0,0,0,687865856],[681281319,685753332,690030939,693763210,697004028,699945327,702476882,704643072]⟩,⟨2166190,[0,0,0,0,0,0,0,687865856],[677902245,683447509,687919522,692197129,695929400,699170218,702111517,704643072]⟩,⟨2531555,[0,0,0,0,0,0,0,687865856],[674652600,680433800,685979064,690451077,694728684,698460955,701701773,704643072]⟩,⟨2941299,[0,0,0,0,0,0,0,687865856],[671318322,677593899,683375099,688920363,693392376,697669983,701402254,704643072]⟩,⟨3240818,[0,0,0,0,0,0,0,687865856],[668024810,674559140,680834717,686615917,692161181,696633194,700910801,704643072]⟩,⟨3732271,[0,0,0,0,0,0,0,687865856],[663498250,671757081,678291411,684566988,690348188,695893452,700365465,704643072]⟩,⟨4277607,[0,0,0,0,0,0,0,687865856],[657471801,667775857,676034688,682569018,688844595,694625795,700171059,704643072]⟩,⟨4472013,[0,0,0,0,0,0,0,687865856],[650880323,661943814,672247870,680506701,687041031,693316608,699097808,704643072]⟩,⟨5545264,[0,0,0,0,0,0,0,687865856],[644967010,656425587,667489078,677793134,686051965,692586295,698861872,704643072]⟩,⟨5781200,[0,0,0,0,0,0,0,687865856],[638467812,650748210,662206787,673270278,683574334,691833165,698367495,704643072]⟩,⟨6275577,[0,0,0,0,0,0,0,687865856],[631148353,644743389,657023787,668482364,679545855,689849911,698108742,704643072]⟩]
private def profile4Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile4Hi : List ℕ := [631148353,644743389,657023787,668482364,679545855,689849911,698108742,704643072]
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

private def profile5Steps : List Step := [⟨6534330,[0,0,0,0,0,0,0,687865856],[623626839,637682683,651277719,663558117,675016694,686080185,696384241,704643072]⟩,⟨8258831,[0,0,0,0,0,0,0,687865856],[615347645,631885670,645941514,659536550,671816948,683275525,694339016,704643072]⟩,⟨10304056,[0,0,0,0,0,0,0,687865856],[607474741,625651701,642189726,656245570,669840606,682121004,693579581,704643072]⟩,⟨11063491,[0,0,0,0,0,0,0,687865856],[598603438,618538232,636715192,653253217,667309061,680904097,693184495,704643072]⟩,⟨11458577,[0,0,0,0,0,0,0,687865856],[588244872,610062015,629996809,648173769,664711794,678767638,692362674,704643072]⟩,⟨12280398,[0,0,0,0,0,0,0,687865856],[578052018,600525270,622342413,642277207,660454167,676992192,691048036,704643072]⟩,⟨13595036,[0,0,0,0,0,0,0,687865856],[567116473,591647054,614120306,635937449,655872243,674049203,690587228,704643072]⟩,⟨14055844,[0,0,0,0,0,0,0,687865856],[555193819,581172317,605702898,628176150,649993293,669928087,688105047,704643072]⟩,⟨16538025,[0,0,0,0,0,0,0,687865856],[545005811,571731844,597710342,622240923,644714175,666531318,686466112,704643072]⟩,⟨18176960,[0,0,0,0,0,0,0,687865856],[532474226,563182771,589908804,615887302,640417883,662891135,684708278,704643072]⟩,⟨19934794,[0,0,0,0,0,0,0,687865856],[515397045,552409020,583117565,609843598,635822096,660352677,682825929,704643072]⟩,⟨21817143,[0,0,0,0,0,0,0,687865856],[498235222,537214188,574226163,604934708,631660741,657639239,682169820,704643072]⟩]
private def profile5Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile5Hi : List ℕ := [498235222,537214188,574226163,604934708,631660741,657639239,682169820,704643072]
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

private def profile6Steps : List Step := [⟨22473252,[0,0,0,0,0,0,0,687865856],[480717120,520708474,559687440,596699415,627407960,654133993,680112491,704643072]⟩,⟨24530581,[0,0,0,0,0,0,0,687865856],[463172538,505247701,545239055,584218021,621229996,651938541,678664574,704643072]⟩,⟨25978498,[0,0,0,0,0,0,0,687865856],[439135983,489151036,531226199,571217553,610196519,647208494,677917039,704643072]⟩,⟨26726033,[0,0,0,0,0,0,0,687865856],[412120692,465862016,515877069,557952232,597943586,636922552,673934527,704643072]⟩]
private def profile6Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile6Hi : List ℕ := [412120692,465862016,515877069,557952232,597943586,636922552,673934527,704643072]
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

private def profile7Steps : List Step := [⟨30708545,[0,0,0,0,0,0,0,687865856],[382419540,442829237,496570561,546585614,588660777,628652131,667631097,704643072]⟩,⟨37011975,[0,0,0,0,0,0,0,687865856],[357617000,419431515,479841212,533582536,583597589,625672752,665664106,704643072]⟩,⟨38978966,[0,0,0,0,0,0,0,687865856],[331898454,396595966,458410481,518820178,572561502,622576555,664651718,704643072]⟩]
private def profile7Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile7Hi : List ℕ := [331898454,396595966,458410481,518820178,572561502,622576555,664651718,704643072]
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

private def profile8Steps : List Step := [⟨39991354,[0,0,0,0,0,0,0,687865856],[302680174,371889808,436587320,498401835,558811532,612552856,662567909,704643072]⟩,⟨42075163,[0,0,0,0,0,0,0,687865856],[269167309,344755337,413964971,478662483,540476998,600886695,654628019,704643072]⟩,⟨50015053,[0,0,0,0,0,0,0,687865856],[238528701,319182362,394770390,463980024,528677536,590492051,650901748,704643072]⟩]
private def profile8Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile8Hi : List ℕ := [238528701,319182362,394770390,463980024,528677536,590492051,650901748,704643072]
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

private def profile9Steps : List Step := [⟨53741324,[0,0,0,0,0,0,0,687865856],[206300288,292270025,372923686,448511714,517721348,582418860,644233375,704643072]⟩,⟨60409697,[0,0,0,0,0,0,0,687865856],[177053057,266709985,352679722,433333383,508921411,578131045,642828557,704643072]⟩,⟨61814515,[0,0,0,0,0,0,0,687865856],[143459051,238867572,328524500,414494237,495147898,570735926,639945560,704643072]⟩]
private def profile9Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile9Hi : List ℕ := [143459051,238867572,328524500,414494237,495147898,570735926,639945560,704643072]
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

private def profile10Steps : List Step := [⟨64697512,[0,0,0,0,0,0,0,687865856],[104654076,208156563,303565084,393222012,479191749,559845410,635433438,704643072]⟩,⟨69209634,[0,0,0,0,0,0,0,687865856],[66126370,173863710,277366197,372774718,462431646,548401383,629055044,704643072]⟩,⟨75588028,[0,0,0,0,0,0,0,687865856],[25118844,141714398,249451738,352954225,448362746,538019674,623989411,704643072]⟩]
private def profile10Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile10Hi : List ℕ := [25118844,141714398,249451738,352954225,448362746,538019674,623989411,704643072]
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

private def profile11Steps : List Step := [⟨80653661,[0,0,0,0,0,0,0,687865856],[0,105772505,222368059,330105399,433607886,529016407,618673335,704643072]⟩,⟨85969737,[0,0,0,0,0,0,0,687865856],[0,63318639,191742242,308337796,416075136,519577623,614986144,704643072]⟩,⟨89656928,[0,0,0,0,0,0,0,687865856],[0,22082350,152975567,281399170,397994724,505732064,609234551,704643072]⟩]
private def profile11Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile11Hi : List ℕ := [0,22082350,152975567,281399170,397994724,505732064,609234551,704643072]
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

private def profile12Steps : List Step := [⟨95408521,[0,0,0,0,0,0,0,687865856],[0,0,117490871,248384088,376807691,493403245,601140585,704643072]⟩,⟨103502487,[0,0,0,0,0,0,0,687865856],[0,0,77213570,220993358,351886575,480310178,596905732,704643072]⟩,⟨107737340,[0,0,0,0,0,0,0,687865856],[0,0,38483722,184950910,328730698,459623915,588047518,704643072]⟩]
private def profile12Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile12Hi : List ℕ := [0,0,38483722,184950910,328730698,459623915,588047518,704643072]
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

private def profile13Steps : List Step := [⟨116595554,[0,0,0,0,0,0,0,687865856],[0,0,323510,155079276,301546464,445326252,576219469,704643072]⟩,⟨128423603,[0,0,0,0,0,0,0,687865856],[0,0,0,128747113,283502879,429970067,573749855,704643072]⟩,⟨130893217,[0,0,0,0,0,0,0,687865856],[0,0,0,99166705,259640330,414396096,560863284,704643072]⟩]
private def profile13Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile13Hi : List ℕ := [0,0,0,99166705,259640330,414396096,560863284,704643072]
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

private def profile14Steps : List Step := [⟨143779788,[0,0,0,0,0,0,0,687865856],[0,0,0,73600813,242946493,403420118,558175884,704643072]⟩,⟨146467188,[0,0,0,0,0,0,0,687865856],[0,0,0,38326731,220068001,389413681,549887306,704643072]⟩,⟨154755766,[0,0,0,0,0,0,0,687865856],[0,0,0,4894266,193082497,374823767,544169447,704643072]⟩]
private def profile14Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile14Hi : List ℕ := [0,0,0,4894266,193082497,374823767,544169447,704643072]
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

private def profile15Steps : List Step := [⟨160473625,[0,0,0,0,0,0,0,687865856],[0,0,0,0,165367891,353556122,535297392,704643072]⟩,⟨169345680,[0,0,0,0,0,0,0,687865856],[0,0,0,0,143238287,334713571,522901802,704643072]⟩,⟨181741270,[0,0,0,0,0,0,0,687865856],[0,0,0,0,126801174,324979557,516454841,704643072]⟩]
private def profile15Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile15Hi : List ℕ := [0,0,0,0,126801174,324979557,516454841,704643072]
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

private def profile16Steps : List Step := [⟨188188231,[0,0,0,0,0,0,0,687865856],[0,0,0,0,95642853,314989405,513167788,704643072]⟩,⟨191475284,[0,0,0,0,0,0,0,687865856],[0,0,0,0,52746743,287118137,506464689,704643072]⟩,⟨198178383,[0,0,0,0,0,0,0,687865856],[0,0,0,0,8758257,250925126,485296520,704643072]⟩]
private def profile16Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile16Hi : List ℕ := [0,0,0,0,8758257,250925126,485296520,704643072]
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

private def profile17Steps : List Step := [⟨219346552,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,228104809,470271678,704643072]⟩,⟨234371394,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,204136628,462476203,704643072]⟩,⟨242166869,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,179580355,446303497,704643072]⟩]
private def profile17Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile17Hi : List ℕ := [0,0,0,0,0,179580355,446303497,704643072]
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

private def profile18Steps : List Step := [⟨258339575,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,158240911,437919930,704643072]⟩,⟨266723142,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,117963151,424964053,704643072]⟩,⟨279679019,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,85900029,397642170,704643072]⟩,⟨307000902,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,35975232,392900931,704643072]⟩]
private def profile18Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile18Hi : List ℕ := [0,0,0,0,0,35975232,392900931,704643072]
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

private def profile19Steps : List Step := [⟨311742141,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,347717373,704643072]⟩,⟨356925699,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,331617965,704643072]⟩,⟨373025107,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,303582897,704643072]⟩,⟨401060175,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,286020793,704643072]⟩]
private def profile19Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile19Hi : List ℕ := [0,0,0,0,0,0,286020793,704643072]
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

private def profile20Steps : List Step := [⟨418622279,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,267888134,704643072]⟩,⟨436754938,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,261715015,704643072]⟩,⟨442928057,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,242802576,704643072]⟩,⟨461840496,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,209943923,704643072]⟩,⟨494699149,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,189405492,704643072]⟩,⟨515237580,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,168234082,704643072]⟩,⟨536408990,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,161034062,704643072]⟩,⟨543609010,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,138998632,704643072]⟩,⟨565644440,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,116299983,704643072]⟩,⟨588343089,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,100792594,704643072]⟩,⟨603850478,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,92924939,704643072]⟩,⟨611718133,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,44092314,704643072]⟩]
private def profile20Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile20Hi : List ℕ := [0,0,0,0,0,0,44092314,704643072]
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

private def profile21Steps : List Step := [⟨660550758,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,1213088,704643072]⟩,⟨703429984,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,0,704643072]⟩,⟨712250315,[0,0,0,0,0,0,0,687865856],[0,0,0,0,0,0,0,704643072]⟩]
private def profile21Lo : List ℕ := [0,0,0,0,0,0,0,687865856]
private def profile21Hi : List ℕ := [0,0,0,0,0,0,0,704643072]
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
theorem bounds (q : ℕ) (lo : 687865856≤q) (hi : q<704643072) :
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
    omittedTile SevenBand.terminal.bits SevenBand.terminal.offset 687865856 8388608 =
      indicated 687865856 8388608 gaps := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def latterHalf :
    omittedTile SevenBand.terminal.bits SevenBand.terminal.offset 696254464 8388608 =
      indicated 696254464 8388608 gaps := by decide +kernel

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
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro q lo hi
  have localHit : (SevenBand.terminal.bits <<< SevenBand.terminal.offset).testBit q=false ↔ q∈gaps := by
    by_cases left : q<696254464
    · exact exactTile _ _ 687865856 8388608 q lo (by omega) firstHalf
    · exact exactTile _ _ 696254464 8388608 q (by omega) (by omega) latterHalf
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

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := Pilot.result
