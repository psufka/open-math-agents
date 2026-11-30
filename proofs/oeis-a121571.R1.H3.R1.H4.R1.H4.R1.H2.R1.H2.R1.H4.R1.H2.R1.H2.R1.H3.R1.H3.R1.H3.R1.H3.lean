import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
    (limit t.lo i < limit t.hi i →
      limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i) ∧
    (i<7 → limit t.lo (i+1) < limit t.hi (i+1) →
      t.weight < limit t.hi (i+1) →
      limit lo i ≤ limit t.lo (i+1)-t.weight ∧ limit t.hi (i+1)-t.weight ≤ limit hi i))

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
  have current := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have same := old k hk q (current.1.trans lower) (lt_of_lt_of_le upper current.2)
  rw [at_row _ _ _ hk,dense_step 7 _ _ _ hk]
  cases k with
  | zero =>
    rw [next,FourthPaged.denseCell,clip_bit _ lower upper,same]
  | succ k =>
    simp only [next,FourthPaged.denseCell,expand_union,Nat.testBit_lor,clip_bit _ lower upper,
      same,expand_shift,Nat.testBit_shiftLeft]
    by_cases shiftOK : t.weight≤q
    · have prev := (demand k (by omega)).2 (by omega) (lt_of_le_of_lt lower upper) (by omega)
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

end SevenBand
namespace SevenBand
open FourthWindow FourthWindowCheckpoint FourthQuotientCount
def bankWeights : List ℕ := [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def startLo : List ℕ := [0,0,0,0,169373,107906713,238799930,0]
private def startHi : List ℕ := [239815077,239816243,239816786,239817134,239817253,239817314,239817324,0]
private theorem good0 : Exact [] startLo startHi seed := init _ _

private def steps1 : List Step := [⟨10,[0,0,0,0,169373,107906713,238799930,0],[239812140,239815087,239816253,239816796,239817144,239817263,239817324,0]⟩,⟨61,[0,0,0,0,169373,107906713,238799930,0],[239808353,239812201,239815148,239816314,239816857,239817205,239817324,0]⟩,⟨119,[0,0,0,0,169373,107906713,238799930,0],[239800663,239808472,239812320,239815267,239816433,239816976,239817324,0]⟩,⟨348,[0,0,0,0,169373,107906713,238799930,0],[239789237,239801011,239808820,239812668,239815615,239816781,239817324,0]⟩,⟨543,[0,0,0,0,169373,107906713,238799930,0],[239775535,239789780,239801554,239809363,239813211,239816158,239817324,0]⟩,⟨1166,[0,0,0,0,169373,107906713,238799930,0],[239756369,239776701,239790946,239802720,239810529,239814377,239817324,0]⟩,⟨2947,[0,0,0,0,169373,107906713,238799930,0],[239726439,239759316,239779648,239793893,239805667,239813476,239817324,0]⟩,⟨3848,[0,0,0,0,169373,107906713,238799930,0],[239679798,239730287,239763164,239783496,239797741,239809515,239817324,0]⟩]
private def lo1 : List ℕ := [0,0,0,0,169373,107906713,238799930,0]
private def hi1 : List ℕ := [239679798,239730287,239763164,239783496,239797741,239809515,239817324,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed steps1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1 : run seed steps1=state1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [3848,2947,1166,543,348,119,61,10] lo1 hi1 state1 := by
  have legal : fits startLo startHi steps1=true := by decide +kernel
  have done := run_exact steps1 [] startLo startHi seed legal good0
  rw [edge1] at done
  exact done

private def steps2 : List Step := [⟨7809,[0,0,0,0,169373,107906713,238799930,0],[239629916,239687607,239738096,239770973,239791305,239805550,239817324,0]⟩,⟨11774,[0,0,0,0,169373,107906713,238799930,0],[239557727,239641690,239699381,239749870,239782747,239803079,239817324,0]⟩,⟨14245,[0,0,0,0,169373,107906713,238799930,0],[239466090,239571972,239655935,239713626,239764115,239796992,239817324,0]⟩,⟨20332,[0,0,0,0,169373,107906713,238799930,0],[239368096,239486422,239592304,239676267,239733958,239784447,239817324,0]⟩,⟨32877,[0,0,0,0,169373,107906713,238799930,0],[239238681,239400973,239519299,239625181,239709144,239766835,239817324,0]⟩,⟨50489,[0,0,0,0,169373,107906713,238799930,0],[239091427,239289170,239451462,239569788,239675670,239759633,239817324,0]⟩,⟨57691,[0,0,0,0,169373,107906713,238799930,0],[238887692,239149118,239346861,239509153,239627479,239733361,239817324,0]⟩,⟨83963,[0,0,0,0,169373,107906713,238799930,0],[238602783,238971655,239233081,239430824,239593116,239711442,239817324,0]⟩,⟨105882,[0,0,0,0,169373,107906713,238799930,0],[238275080,238708665,239077537,239338963,239536706,239698998,239817324,0]⟩,⟨118326,[0,0,0,0,169373,107906713,238799930,0],[237924444,238393406,238826991,239195863,239457289,239655032,239817324,0]⟩,⟨162292,[0,0,0,0,169373,107906713,238799930,0],[237540571,238086736,238555698,238989283,239358155,239619581,239817324,0]⟩,⟨197743,[0,0,0,0,169373,107906713,238799930,0],[237150155,237738314,238284479,238753441,239187026,239555898,239817324,0]⟩]
private def lo2 : List ℕ := [0,0,0,0,169373,107906713,238799930,0]
private def hi2 : List ℕ := [237150155,237738314,238284479,238753441,239187026,239555898,239817324,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 steps2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2 : run state1 steps2=state2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 := by
  have legal : fits lo1 hi1 steps2=true := by decide +kernel
  have done := run_exact steps2 [3848,2947,1166,543,348,119,61,10] lo1 hi1 state1 legal good1
  rw [edge2] at done
  exact done

private def steps3 : List Step := [⟨261426,[0,0,0,0,169373,107906713,238799930,0],[236732217,237411581,237999740,238545905,239014867,239448452,239817324,0]⟩,⟨368872,[0,0,0,0,169373,107906713,238799930,0],[236017153,237101089,237780453,238368612,238914777,239383739,239817324,0]⟩,⟨433585,[0,0,0,0,169373,107906713,238799930,0],[235223655,236450738,237534674,238214038,238802197,239348362,239817324,0]⟩,⟨468962,[0,0,0,0,169373,107906713,238799930,0],[234224803,235692617,236919700,238003636,238683000,239271159,239817324,0]⟩,⟨546165,[0,0,0,0,169373,107906713,238799930,0],[233215547,234770968,236238782,237465865,238549801,239229165,239817324,0]⟩,⟨588159,[0,0,0,0,169373,107906713,238799930,0],[231750021,233803706,235359127,236826941,238054024,239137960,239817324,0]⟩,⟨679364,[0,0,0,0,169373,107906713,238799930,0],[230263195,232429385,234483070,236038491,237506305,238733388,239817324,0]⟩,⟨1083936,[0,0,0,0,169373,107906713,238799930,0],[228815576,231347131,233513321,235567006,237122427,238590241,239817324,0]⟩,⟨1227083,[0,0,0,0,169373,107906713,238799930,0],[227101360,230042659,232574214,234740404,236794089,238349510,239817324,0]⟩,⟨1467814,[0,0,0,0,169373,107906713,238799930,0],[225328356,228569174,231510473,234042028,236208218,238261903,239817324,0]⟩,⟨1555421,[0,0,0,0,169373,107906713,238799930,0],[223151506,226883777,230124595,233065894,235597449,237763639,239817324,0]⟩,⟨2053685,[0,0,0,0,169373,107906713,238799930,0],[220927584,225205191,228937462,232178280,235119579,237651134,239817324,0]⟩]
private def lo3 : List ℕ := [0,0,0,0,169373,107906713,238799930,0]
private def hi3 : List ℕ := [220927584,225205191,228937462,232178280,235119579,237651134,239817324,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 steps3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3 : run state2 steps3=state3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 := by
  have legal : fits lo2 hi2 steps3=true := by decide +kernel
  have done := run_exact steps3 [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 legal good2
  rw [edge3] at done
  exact done

private def steps4 : List Step := [⟨2166190,[0,0,0,0,169373,107906713,238799930,0],[218621761,223093774,227371381,231103652,234344470,237285769,239817324,0]⟩,⟨2531555,[0,0,0,0,169373,107906713,238799930,0],[215608052,221153316,225625329,229902936,233635207,236876025,239817324,0]⟩,⟨2941299,[0,0,0,0,169373,107906713,238799930,0],[212768151,218549351,224094615,228566628,232844235,236576506,239817324,0]⟩,⟨3240818,[0,0,0,0,169373,107906713,238799930,0],[209733392,216008969,221790169,227335433,231807446,236085053,239817324,0]⟩,⟨3732271,[0,0,0,0,169373,107906713,238799930,0],[206931333,213465663,219741240,225522440,231067704,235539717,239817324,0]⟩,⟨4277607,[0,0,0,0,169373,107906713,238799930,0],[202950109,211208940,217743270,224018847,229800047,235345311,239817324,0]⟩,⟨4472013,[0,0,0,0,169373,107906713,238799930,0],[197118066,207422122,215680953,222215283,228490860,234272060,239817324,0]⟩,⟨5545264,[0,0,0,0,169373,107906713,238799930,0],[191599839,202663330,212967386,221226217,227760547,234036124,239817324,0]⟩,⟨5781200,[0,0,0,0,169373,107906713,238799930,0],[185922462,197381039,208444530,218748586,227007417,233541747,239817324,0]⟩,⟨6275577,[0,0,0,0,169373,107906713,238799930,0],[179917641,192198039,203656616,214720107,225024163,233282994,239817324,0]⟩,⟨6534330,[0,0,0,0,169373,107906713,238799930,0],[172856935,186451971,198732369,210190946,221254437,231558493,239817324,0]⟩,⟨8258831,[0,0,0,0,169373,107906713,238799930,0],[167059922,181115766,194710802,206991200,218449777,229513268,239817324,0]⟩]
private def lo4 : List ℕ := [0,0,0,0,169373,107906713,238799930,0]
private def hi4 : List ℕ := [167059922,181115766,194710802,206991200,218449777,229513268,239817324,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 steps4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4 : run state3 steps4=state4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 := by
  have legal : fits lo3 hi3 steps4=true := by decide +kernel
  have done := run_exact steps4 [2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 legal good3
  rw [edge4] at done
  exact done

private def steps5 : List Step := [⟨10304056,[0,0,0,0,169373,107906713,238799930,0],[160825953,177363978,191419822,205014858,217295256,228753833,239817324,0]⟩,⟨11063491,[0,0,0,0,169373,107906713,238799930,0],[153712484,171889444,188427469,202483313,216078349,228358747,239817324,0]⟩,⟨11458577,[0,0,0,0,169373,107906713,238799930,0],[145236267,165171061,183348021,199886046,213941890,227536926,239817324,0]⟩,⟨12280398,[0,0,0,0,169373,107906713,238799930,0],[135699522,157516665,177451459,195628419,212166444,226222288,239817324,0]⟩,⟨13595036,[0,0,0,0,169373,107906713,238799930,0],[126821306,149294558,171111701,191046495,209223455,225761480,239817324,0]⟩,⟨14055844,[0,0,0,0,169373,107906713,238799930,0],[116346569,140877150,163350402,185167545,205102339,223279299,239817324,0]⟩,⟨16538025,[0,0,0,0,169373,107906713,238799930,0],[106906096,132884594,157415175,179888427,201705570,221640364,239817324,0]⟩,⟨18176960,[0,0,0,0,169373,107906713,238799930,0],[98357023,125083056,151061554,175592135,198065387,219882530,239817324,0]⟩,⟨19934794,[0,0,0,0,169373,107906713,238799930,0],[87583272,118291817,145017850,170996348,195526929,218000181,239817324,0]⟩,⟨21817143,[0,0,0,0,169373,107906713,238799930,0],[72388440,109400415,140108960,166834993,192813491,217344072,239817324,0]⟩,⟨22473252,[0,0,0,0,169373,107906713,238799930,0],[55882726,94861692,131873667,162582212,189308245,215286743,239817324,0]⟩,⟨24530581,[0,0,0,0,169373,107906713,238799930,0],[40421953,80413307,119392273,156404248,187112793,213838826,239817324,0]⟩]
private def lo5 : List ℕ := [0,0,0,0,169373,107906713,238799930,0]
private def hi5 : List ℕ := [40421953,80413307,119392273,156404248,187112793,213838826,239817324,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 steps5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5 : run state4 steps5=state5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 := by
  have legal : fits lo4 hi4 steps5=true := by decide +kernel
  have done := run_exact steps5 [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 legal good4
  rw [edge5] at done
  exact done

private def steps6 : List Step := [⟨25978498,[0,0,0,0,169373,107906713,238799930,0],[24325288,66400451,106391805,145370771,182382746,213091291,239817324,0]⟩,⟨26726033,[0,0,0,0,169373,107906713,238799930,0],[1036268,51051321,93126484,133117838,172096804,209108779,239817324,0]⟩,⟨30708545,[0,0,0,0,169373,107906713,238799930,0],[0,31744813,81759866,123835029,163826383,202805349,239817324,0]⟩,⟨37011975,[0,0,0,0,169373,107906713,238799930,0],[0,15015464,68756788,118771841,160847004,200838358,239817324,0]⟩,⟨38978966,[0,0,0,0,169373,107906713,238799930,0],[0,0,53994430,107735754,157750807,199825970,239817324,0]⟩,⟨39991354,[0,0,0,0,169373,107906713,238799930,0],[0,0,33576087,93985784,147727108,197742161,239817324,0]⟩,⟨42075163,[0,0,0,0,169373,107906713,238799930,0],[0,0,13836735,75651250,136060947,189802271,239817324,0]⟩,⟨50015053,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,63851788,125666303,186076000,239817324,0]⟩,⟨53741324,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,52895600,117593112,179407627,239817324,0]⟩,⟨60409697,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,44095663,113305297,178002809,239817324,0]⟩,⟨61814515,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,30322150,105910178,175119812,239817324,0]⟩,⟨64697512,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,14366001,95019662,170607690,239817324,0]⟩]
private def lo6 : List ℕ := [0,0,0,0,169373,107906713,238799930,0]
private def hi6 : List ℕ := [0,0,0,14366001,95019662,170607690,239817324,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : Saved := eval% run state5 steps6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6 : run state5 steps6=state6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 := by
  have legal : fits lo5 hi5 steps6=true := by decide +kernel
  have done := run_exact steps6 [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 legal good5
  rw [edge6] at done
  exact done

private def steps7 : List Step := [⟨69209634,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,0,83575635,164229296,239817324,0]⟩,⟨75588028,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,0,73193926,159163663,239817324,0]⟩,⟨80653661,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,0,64190659,153847587,239817324,0]⟩,⟨85969737,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,0,54751875,150160396,239817324,0]⟩,⟨89656928,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,0,40906316,144408803,239817324,0]⟩,⟨95408521,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,0,28577497,136314837,239817324,0]⟩,⟨103502487,[0,0,0,0,169373,107906713,238799930,0],[0,0,0,0,15484430,132079984,239817324,0]⟩,⟨107737340,[0,0,0,0,0,107906713,238799930,0],[0,0,0,0,0,123221770,239817324,0]⟩,⟨116595554,[0,0,0,0,0,107906713,238799930,0],[0,0,0,0,0,111393721,239817324,0]⟩,⟨128423603,[0,0,0,0,0,107906713,238799930,0],[0,0,0,0,0,108924107,239817324,0]⟩,⟨130893217,[0,0,0,0,0,0,238799930,0],[0,0,0,0,0,0,239817324,0]⟩]
private def lo7 : List ℕ := [0,0,0,0,0,0,238799930,0]
private def hi7 : List ℕ := [0,0,0,0,0,0,239817324,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state7 : Saved := eval% run state6 steps7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7 : run state6 steps7=state7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good7 : Exact bankWeights lo7 hi7 state7 := by
  have legal : fits lo6 hi6 steps7=true := by decide +kernel
  have done := run_exact steps7 [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 legal good6
  rw [edge7] at done
  exact done

abbrev terminal : Window := row (unpack state7) 6
theorem bounds (q : ℕ) (lo : 238799930 ≤ q) (hi : q < 239817324) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 7 bankWeights) 6).testBit q :=
  good7 6 (by decide) q lo hi
end SevenBand

namespace Pilot
open FourthQuotientCount FourthWindow
private def rawBit (k : ℕ) (xs : List ℕ) (q : ℕ) : Bool := ((fun (ws : List ℕ) (q : ℕ) =>
 let r := fun (t : List ℕ) (k : ℕ) => t[k]?.getD 0
 let s := fun (w : ℕ) (t : List ℕ) => (List.range 8).map fun
 | 0 => r t 0
 | k+1 => r t (k+1) ||| (r t k <<< w)
 (r (ws.foldr s [1]) k).testBit q) xs q)
private theorem dense_fold (ws : List ℕ) :
    FourthPaged.dense 7 ws = ws.foldr
      (fun w (old : List ℕ) => (List.range 8).map fun
        | 0 => old[0]?.getD 0
        | k+1 => old[k+1]?.getD 0 ||| (old[k]?.getD 0 <<< w)) [1] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [FourthPaged.dense,List.foldr_cons,← ih] <;> rfl


private theorem compat (k : ℕ) (xs : List ℕ) (q : ℕ) :
    rawBit k xs q = (lookup (FourthPaged.dense 7 xs) k).testBit q := by
  rw [dense_fold] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def first : (expanded SevenBand.terminal).testBit 238799930 = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def second : (expanded SevenBand.terminal).testBit 239817323 = false := by decide +kernel
set_option maxRecDepth 10000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro q mem
  have which : q=382579718 ∨ q=383597111 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
  have lo : 238799930 ≤ q-143779788 := by rcases which with same|same <;> omega
  have hi : q-143779788 < 239817324 := by rcases which with same|same <;> omega
  have out : (expanded SevenBand.terminal).testBit (q-143779788) = false := by
    rcases which with same|same
    · simpa only [same] using first
    · simpa only [same] using second
  have exactWeights : (([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)).drop 19 = SevenBand.bankWeights := by decide +kernel
  have checked := (SevenBand.bounds (q-143779788) lo hi).symm.trans out
  intro j loJ hiJ
  have index : j=18 := by omega
  subst j
  change (decide ((([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240))[18]?.getD 0 ≤ q) &&
    rawBit 6 ((([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)).drop 19) (q-(([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240))[18]?.getD 0)) = false
  have weight : (([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240))[18]?.getD 0 = 143779788 := by decide +kernel
  rw [weight,exactWeights,compat,checked,Bool.and_false]

end Pilot

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := Pilot.result
