import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def startLo : List ℕ := [0,22691983,72707036,126448360,186858057,248672572,313370084,0]
private def startHi : List ℕ := [314385231,314386397,314386940,314387288,314387407,314387468,314387478,0]
private theorem good0 : Exact [] startLo startHi seed := init _ _

private def steps1 : List Step := [⟨10,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314382294,314385241,314386407,314386950,314387298,314387417,314387478,0]⟩,⟨61,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314378507,314382355,314385302,314386468,314387011,314387359,314387478,0]⟩,⟨119,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314370817,314378626,314382474,314385421,314386587,314387130,314387478,0]⟩,⟨348,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314359391,314371165,314378974,314382822,314385769,314386935,314387478,0]⟩,⟨543,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314345689,314359934,314371708,314379517,314383365,314386312,314387478,0]⟩,⟨1166,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314326523,314346855,314361100,314372874,314380683,314384531,314387478,0]⟩,⟨2947,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314296593,314329470,314349802,314364047,314375821,314383630,314387478,0]⟩,⟨3848,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314249952,314300441,314333318,314353650,314367895,314379669,314387478,0]⟩]
private def lo1 : List ℕ := [0,22691983,72707036,126448360,186858057,248672572,313370084,0]
private def hi1 : List ℕ := [314249952,314300441,314333318,314353650,314367895,314379669,314387478,0]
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

private def steps2 : List Step := [⟨7809,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314200070,314257761,314308250,314341127,314361459,314375704,314387478,0]⟩,⟨11774,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314127881,314211844,314269535,314320024,314352901,314373233,314387478,0]⟩,⟨14245,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[314036244,314142126,314226089,314283780,314334269,314367146,314387478,0]⟩,⟨20332,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[313938250,314056576,314162458,314246421,314304112,314354601,314387478,0]⟩,⟨32877,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[313808835,313971127,314089453,314195335,314279298,314336989,314387478,0]⟩,⟨50489,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[313661581,313859324,314021616,314139942,314245824,314329787,314387478,0]⟩,⟨57691,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[313457846,313719272,313917015,314079307,314197633,314303515,314387478,0]⟩,⟨83963,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[313172937,313541809,313803235,314000978,314163270,314281596,314387478,0]⟩,⟨105882,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[312845234,313278819,313647691,313909117,314106860,314269152,314387478,0]⟩,⟨118326,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[312494598,312963560,313397145,313766017,314027443,314225186,314387478,0]⟩,⟨162292,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[312110725,312656890,313125852,313559437,313928309,314189735,314387478,0]⟩,⟨197743,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[311720309,312308468,312854633,313323595,313757180,314126052,314387478,0]⟩]
private def lo2 : List ℕ := [0,22691983,72707036,126448360,186858057,248672572,313370084,0]
private def hi2 : List ℕ := [311720309,312308468,312854633,313323595,313757180,314126052,314387478,0]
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

private def steps3 : List Step := [⟨261426,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[311302371,311981735,312569894,313116059,313585021,314018606,314387478,0]⟩,⟨368872,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[310587307,311671243,312350607,312938766,313484931,313953893,314387478,0]⟩,⟨433585,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[309793809,311020892,312104828,312784192,313372351,313918516,314387478,0]⟩,⟨468962,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[308794957,310262771,311489854,312573790,313253154,313841313,314387478,0]⟩,⟨546165,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[307785701,309341122,310808936,312036019,313119955,313799319,314387478,0]⟩,⟨588159,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[306320175,308373860,309929281,311397095,312624178,313708114,314387478,0]⟩,⟨679364,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[304833349,306999539,309053224,310608645,312076459,313303542,314387478,0]⟩,⟨1083936,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[303385730,305917285,308083475,310137160,311692581,313160395,314387478,0]⟩,⟨1227083,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[301671514,304612813,307144368,309310558,311364243,312919664,314387478,0]⟩,⟨1467814,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[299898510,303139328,306080627,308612182,310778372,312832057,314387478,0]⟩,⟨1555421,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[297721660,301453931,304694749,307636048,310167603,312333793,314387478,0]⟩,⟨2053685,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[295497738,299775345,303507616,306748434,309689733,312221288,314387478,0]⟩]
private def lo3 : List ℕ := [0,22691983,72707036,126448360,186858057,248672572,313370084,0]
private def hi3 : List ℕ := [295497738,299775345,303507616,306748434,309689733,312221288,314387478,0]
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

private def steps4 : List Step := [⟨2166190,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[293191915,297663928,301941535,305673806,308914624,311855923,314387478,0]⟩,⟨2531555,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[290178206,295723470,300195483,304473090,308205361,311446179,314387478,0]⟩,⟨2941299,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[287338305,293119505,298664769,303136782,307414389,311146660,314387478,0]⟩,⟨3240818,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[284303546,290579123,296360323,301905587,306377600,310655207,314387478,0]⟩,⟨3732271,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[281501487,288035817,294311394,300092594,305637858,310109871,314387478,0]⟩,⟨4277607,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[277520263,285779094,292313424,298589001,304370201,309915465,314387478,0]⟩,⟨4472013,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[271688220,281992276,290251107,296785437,303061014,308842214,314387478,0]⟩,⟨5545264,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[266169993,277233484,287537540,295796371,302330701,308606278,314387478,0]⟩,⟨5781200,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[260492616,271951193,283014684,293318740,301577571,308111901,314387478,0]⟩,⟨6275577,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[254487795,266768193,278226770,289290261,299594317,307853148,314387478,0]⟩,⟨6534330,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[247427089,261022125,273302523,284761100,295824591,306128647,314387478,0]⟩,⟨8258831,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[241630076,255685920,269280956,281561354,293019931,304083422,314387478,0]⟩]
private def lo4 : List ℕ := [0,22691983,72707036,126448360,186858057,248672572,313370084,0]
private def hi4 : List ℕ := [241630076,255685920,269280956,281561354,293019931,304083422,314387478,0]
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

private def steps5 : List Step := [⟨10304056,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[235396107,251934132,265989976,279585012,291865410,303323987,314387478,0]⟩,⟨11063491,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[228282638,246459598,262997623,277053467,290648503,302928901,314387478,0]⟩,⟨11458577,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[219806421,239741215,257918175,274456200,288512044,302107080,314387478,0]⟩,⟨12280398,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[210269676,232086819,252021613,270198573,286736598,300792442,314387478,0]⟩,⟨13595036,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[201391460,223864712,245681855,265616649,283793609,300331634,314387478,0]⟩,⟨14055844,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[190916723,215447304,237920556,259737699,279672493,297849453,314387478,0]⟩,⟨16538025,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[181476250,207454748,231985329,254458581,276275724,296210518,314387478,0]⟩,⟨18176960,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[172927177,199653210,225631708,250162289,272635541,294452684,314387478,0]⟩,⟨19934794,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[162153426,192861971,219588004,245566502,270097083,292570335,314387478,0]⟩,⟨21817143,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[146958594,183970569,214679114,241405147,267383645,291914226,314387478,0]⟩,⟨22473252,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[130452880,169431846,206443821,237152366,263878399,289856897,314387478,0]⟩,⟨24530581,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[114992107,154983461,193962427,230974402,261682947,288408980,314387478,0]⟩]
private def lo5 : List ℕ := [0,22691983,72707036,126448360,186858057,248672572,313370084,0]
private def hi5 : List ℕ := [114992107,154983461,193962427,230974402,261682947,288408980,314387478,0]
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

private def steps6 : List Step := [⟨25978498,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[98895442,140970605,180961959,219940925,256952900,287661445,314387478,0]⟩,⟨26726033,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[75606422,125621475,167696638,207687992,246666958,283678933,314387478,0]⟩,⟨30708545,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[52573643,106314967,156330020,198405183,238396537,277375503,314387478,0]⟩,⟨37011975,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[29175921,89585618,143326942,193341995,235417158,275408512,314387478,0]⟩,⟨38978966,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[6340372,68154887,128564584,182305908,232320961,274396124,314387478,0]⟩,⟨39991354,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[0,46331726,108146241,168555938,222297262,272312315,314387478,0]⟩,⟨42075163,[0,22691983,72707036,126448360,186858057,248672572,313370084,0],[0,23709377,88406889,150221404,210631101,264372425,314387478,0]⟩,⟨50015053,[0,0,72707036,126448360,186858057,248672572,313370084,0],[0,0,73724430,138421942,200236457,260646154,314387478,0]⟩,⟨53741324,[0,0,0,126448360,186858057,248672572,313370084,0],[0,0,0,127465754,192163266,253977781,314387478,0]⟩,⟨60409697,[0,0,0,0,186858057,248672572,313370084,0],[0,0,0,0,187875451,252572963,314387478,0]⟩,⟨61814515,[0,0,0,0,0,248672572,313370084,0],[0,0,0,0,0,249689966,314387478,0]⟩,⟨64697512,[0,0,0,0,0,0,313370084,0],[0,0,0,0,0,0,314387478,0]⟩]
private def lo6 : List ℕ := [0,0,0,0,0,0,313370084,0]
private def hi6 : List ℕ := [0,0,0,0,0,0,314387478,0]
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

abbrev terminal : Window := row (unpack state6) 6
theorem bounds (q : ℕ) (lo : 313370084 ≤ q) (hi : q < 314387478) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 7 bankWeights) 6).testBit q :=
  good6 6 (by decide) q lo hi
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
private def first : (expanded SevenBand.terminal).testBit 313370084 = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def second : (expanded SevenBand.terminal).testBit 314387477 = false := by decide +kernel
set_option maxRecDepth 10000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro q mem
  have which : q=382579718 ∨ q=383597111 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
  have lo : 313370084 ≤ q-69209634 := by rcases which with same|same <;> omega
  have hi : q-69209634 < 314387478 := by rcases which with same|same <;> omega
  have out : (expanded SevenBand.terminal).testBit (q-69209634) = false := by
    rcases which with same|same
    · simpa only [same] using first
    · simpa only [same] using second
  have exactWeights : (([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)).drop 30 = SevenBand.bankWeights := by decide +kernel
  have checked := (SevenBand.bounds (q-69209634) lo hi).symm.trans out
  intro j loJ hiJ
  have index : j=29 := by omega
  subst j
  change (decide ((([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240))[29]?.getD 0 ≤ q) &&
    rawBit 6 ((([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)).drop 30) (q-(([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240))[29]?.getD 0)) = false
  have weight : (([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240))[29]?.getD 0 = 69209634 := by decide +kernel
  rw [weight,exactWeights,compat,checked,Bool.and_false]

end Pilot

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := Pilot.result
