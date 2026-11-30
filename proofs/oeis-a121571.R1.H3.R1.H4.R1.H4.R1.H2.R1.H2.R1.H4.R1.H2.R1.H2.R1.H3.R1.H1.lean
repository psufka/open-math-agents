import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
def bankWeights : List ℕ := [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def startLo : List ℕ := [9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718]
private def startHi : List ℕ := [383591918,383594865,383596031,383596574,383596922,383597041,383597102,383597112]
private theorem good0 : Exact [] startLo startHi seed := init _ _

private def steps1 : List Step := [⟨10,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383588080,383591928,383594875,383596041,383596584,383596932,383597051,383597112]⟩,⟨61,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383580332,383588141,383591989,383594936,383596102,383596645,383596993,383597112]⟩,⟨119,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383568677,383580451,383588260,383592108,383595055,383596221,383596764,383597112]⟩,⟨348,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383554780,383569025,383580799,383588608,383592456,383595403,383596569,383597112]⟩,⟨543,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383534991,383555323,383569568,383581342,383589151,383592999,383595946,383597112]⟩,⟨1166,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383503280,383536157,383556489,383570734,383582508,383590317,383594165,383597112]⟩,⟨2947,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383455738,383506227,383539104,383559436,383573681,383585455,383593264,383597112]⟩,⟨3848,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383401895,383459586,383510075,383542952,383563284,383577529,383589303,383597112]⟩]
private def lo1 : List ℕ := [9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718]
private def hi1 : List ℕ := [383401895,383459586,383510075,383542952,383563284,383577529,383589303,383597112]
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

private def steps2 : List Step := [⟨7809,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383325741,383409704,383467395,383517884,383550761,383571093,383585338,383597112]⟩,⟨11774,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383231633,383337515,383421478,383479169,383529658,383562535,383582867,383597112]⟩,⟨14245,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[383127552,383245878,383351760,383435723,383493414,383543903,383576780,383597112]⟩,⟨20332,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[382985592,383147884,383266210,383372092,383456055,383513746,383564235,383597112]⟩,⟨32877,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[382820726,383018469,383180761,383299087,383404969,383488932,383546623,383597112]⟩,⟨50489,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[382609789,382871215,383068958,383231250,383349576,383455458,383539421,383597112]⟩,⟨57691,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[382298608,382667480,382928906,383126649,383288941,383407267,383513149,383597112]⟩,⟨83963,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[381948986,382382571,382751443,383012869,383210612,383372904,383491230,383597112]⟩,⟨105882,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[381585906,382054868,382488453,382857325,383118751,383316494,383478786,383597112]⟩,⟨118326,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[381158067,381704232,382173194,382606779,382975651,383237077,383434820,383597112]⟩,⟨162292,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[380732200,381320359,381866524,382335486,382769071,383137943,383399369,383597112]⟩,⟨197743,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[380250579,380929943,381518102,382064267,382533229,382966814,383335686,383597112]⟩]
private def lo2 : List ℕ := [9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718]
private def hi2 : List ℕ := [380250579,380929943,381518102,382064267,382533229,382966814,383335686,383597112]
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

private def steps3 : List Step := [⟨261426,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[379428069,380512005,381191369,381779528,382325693,382794655,383228240,383597112]⟩,⟨368872,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[378569858,379796941,380880877,381560241,382148400,382694565,383163527,383597112]⟩,⟨433585,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[377535629,379003443,380230526,381314462,381993826,382581985,383128150,383597112]⟩,⟨468962,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[376449170,378004591,379472405,380699488,381783424,382462788,383050947,383597112]⟩,⟨546165,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[374941650,376995335,378550756,380018570,381245653,382329589,383008953,383597112]⟩,⟨588159,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[373363619,375529809,377583494,379138915,380606729,381833812,382917748,383597112]⟩,⟨679364,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[371511428,374042983,376209173,378262858,379818279,381286093,382513176,383597112]⟩,⟨1083936,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[369654065,372595364,375126919,377293109,379346794,380902215,382370029,383597112]⟩,⟨1227083,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[367640330,370881148,373822447,376354002,378520192,380573877,382129298,383597112]⟩,⟨1467814,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[365375873,369108144,372348962,375290261,377821816,379988006,382041691,383597112]⟩,⟨1555421,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[362653687,366931294,370663565,373904383,376845682,379377237,381543427,383597112]⟩,⟨2053685,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[360235359,364707372,368984979,372717250,375958068,378899367,381430922,383597112]⟩]
private def lo3 : List ℕ := [9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718]
private def hi3 : List ℕ := [360235359,364707372,368984979,372717250,375958068,378899367,381430922,383597112]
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

private def steps4 : List Step := [⟨2166190,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[356856285,362401549,366873562,371151169,374883440,378124258,381065557,383597112]⟩,⟨2531555,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[353606640,359387840,364933104,369405117,373682724,377414995,380655813,383597112]⟩,⟨2941299,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[350272362,356547939,362329139,367874403,372346416,376624023,380356294,383597112]⟩,⟨3240818,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[346978850,353513180,359788757,365569957,371115221,375587234,379864841,383597112]⟩,⟨3732271,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[342452290,350711121,357245451,363521028,369302228,374847492,379319505,383597112]⟩,⟨4277607,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[336425841,346729897,354988728,361523058,367798635,373579835,379125099,383597112]⟩,⟨4472013,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[329834363,340897854,351201910,359460741,365995071,372270648,378051848,383597112]⟩,⟨5545264,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[323921050,335379627,346443118,356747174,365006005,371540335,377815912,383597112]⟩,⟨5781200,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[317421852,329702250,341160827,352224318,362528374,370787205,377321535,383597112]⟩,⟨6275577,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[310102393,323697429,335977827,347436404,358499895,368803951,377062782,383597112]⟩,⟨6534330,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[302580879,316636723,330231759,342512157,353970734,365034225,375338281,383597112]⟩,⟨8258831,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[294301685,310839710,324895554,338490590,350770988,362229565,373293056,383597112]⟩]
private def lo4 : List ℕ := [9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718]
private def hi4 : List ℕ := [294301685,310839710,324895554,338490590,350770988,362229565,373293056,383597112]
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

private def steps5 : List Step := [⟨10304056,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[286428781,304605741,321143766,335199610,348794646,361075044,372533621,383597112]⟩,⟨11063491,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[277557478,297492272,315669232,332207257,346263101,359858137,372138535,383597112]⟩,⟨11458577,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[267198912,289016055,308950849,327127809,343665834,357721678,371316714,383597112]⟩,⟨12280398,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[257006058,279479310,301296453,321231247,339408207,355946232,370002076,383597112]⟩,⟨13595036,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[246070513,270601094,293074346,314891489,334826283,353003243,369541268,383597112]⟩,⟨14055844,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[234147859,260126357,284656938,307130190,328947333,348882127,367059087,383597112]⟩,⟨16538025,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[223959851,250685884,276664382,301194963,323668215,345485358,365420152,383597112]⟩,⟨18176960,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[211428266,242136811,268862844,294841342,319371923,341845175,363662318,383597112]⟩,⟨19934794,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[194351085,231363060,262071605,288797638,314776136,339306717,361779969,383597112]⟩,⟨21817143,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[177189262,216168228,253180203,283888748,310614781,336593279,361123860,383597112]⟩,⟨22473252,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[159671160,199662514,238641480,275653455,306362000,333088033,359066531,383597112]⟩,⟨24530581,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[142126578,184201741,224193095,263172061,300184036,330892581,357618614,383597112]⟩]
private def lo5 : List ℕ := [9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718]
private def hi5 : List ℕ := [142126578,184201741,224193095,263172061,300184036,330892581,357618614,383597112]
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

private def steps6 : List Step := [⟨25978498,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[118090023,168105076,210180239,250171593,289150559,326162534,356871079,383597112]⟩,⟨26726033,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[91074732,144816056,194831109,236906272,276897626,315876592,352888567,383597112]⟩,⟨30708545,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[61373580,121783277,175524601,225539654,267614817,307606171,346585137,383597112]⟩,⟨37011975,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[36571040,98385555,158795252,212536576,262551629,304626792,344618146,383597112]⟩,⟨38978966,[9835100,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[10852494,75550006,137364521,197774218,251515542,301530595,343605758,383597112]⟩,⟨39991354,[0,49826454,91901617,141916670,195657994,256067691,317882206,382579718],[0,50843848,115541360,177355875,237765572,291506896,341521949,383597112]⟩,⟨42075163,[0,0,91901617,141916670,195657994,256067691,317882206,382579718],[0,0,92919011,157616523,219431038,279840735,333582059,383597112]⟩,⟨50015053,[0,0,0,141916670,195657994,256067691,317882206,382579718],[0,0,0,142934064,207631576,269446091,329855788,383597112]⟩,⟨53741324,[0,0,0,0,195657994,256067691,317882206,382579718],[0,0,0,0,196675388,261372900,323187415,383597112]⟩,⟨60409697,[0,0,0,0,0,256067691,317882206,382579718],[0,0,0,0,0,257085085,321782597,383597112]⟩,⟨61814515,[0,0,0,0,0,0,317882206,382579718],[0,0,0,0,0,0,318899600,383597112]⟩,⟨64697512,[0,0,0,0,0,0,0,382579718],[0,0,0,0,0,0,0,383597112]⟩]
private def lo6 : List ℕ := [0,0,0,0,0,0,0,382579718]
private def hi6 : List ℕ := [0,0,0,0,0,0,0,383597112]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : Saved := eval% run state5 steps6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6 : run state5 steps6=state6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact bankWeights lo6 hi6 state6 := by
  have legal : fits lo5 hi5 steps6=true := by decide +kernel
  have done := run_exact steps6 [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 legal good5
  rw [edge6] at done
  exact done

abbrev terminal : Window := row (unpack state6) 7
theorem bounds (q : ℕ) (lo : 382579718 ≤ q) (hi : q < 383597112) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 7 bankWeights) 7).testBit q :=
  good6 7 (by decide) q lo hi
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
private def first : (expanded SevenBand.terminal).testBit 382579718 = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def second : (expanded SevenBand.terminal).testBit 383597111 = false := by decide +kernel
set_option maxRecDepth 10000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro q mem
  have which : q=382579718 ∨ q=383597111 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
  have lo : 382579718 ≤ q-0 := by rcases which with same|same <;> omega
  have hi : q-0 < 383597112 := by rcases which with same|same <;> omega
  have out : (expanded SevenBand.terminal).testBit (q-0) = false := by
    rcases which with same|same
    · simpa only [same] using first
    · simpa only [same] using second
  have exactWeights : (([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)).drop 30 = SevenBand.bankWeights := by decide +kernel
  have checked := (SevenBand.bounds (q-0) lo hi).symm.trans out
  change rawBit 7 ((([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)).drop 30) q = false
  rw [exactWeights,compat]
  exact checked

end Pilot

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := Pilot.result
