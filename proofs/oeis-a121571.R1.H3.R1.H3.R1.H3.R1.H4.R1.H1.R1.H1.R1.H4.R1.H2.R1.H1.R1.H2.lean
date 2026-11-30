import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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

end SevenBand


namespace SevenBand
open FourthWindow FourthWindowCheckpoint FourthQuotientCount
private def gapWeights : List ℕ := [373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def seedLo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def seedHi : List ℕ := [314553744,314556691,314557857,314558400,314558748,314558867,314558928,314558938]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def profile1Steps : List Step := [⟨10,[0,0,0,0,0,0,0,306170330],[314549906,314553754,314556701,314557867,314558410,314558758,314558877,314558938]⟩,⟨61,[0,0,0,0,0,0,0,306170330],[314542158,314549967,314553815,314556762,314557928,314558471,314558819,314558938]⟩,⟨119,[0,0,0,0,0,0,0,306170330],[314530503,314542277,314550086,314553934,314556881,314558047,314558590,314558938]⟩]
private def profile1Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile1Hi : List ℕ := [314530503,314542277,314550086,314553934,314556881,314558047,314558590,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile1State : Saved := eval% run seed profile1Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile1Edge : run seed profile1Steps=profile1State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile1Good : Exact [119,61,10] profile1Lo profile1Hi profile1State := by
  have legal : fits seedLo seedHi profile1Steps=true := by decide +kernel
  have valid := run_exact profile1Steps [] seedLo seedHi seed legal good0
  rw [profile1Edge] at valid
  exact valid

private def profile2Steps : List Step := [⟨348,[0,0,0,0,0,0,0,306170330],[314516606,314530851,314542625,314550434,314554282,314557229,314558395,314558938]⟩,⟨543,[0,0,0,0,0,0,0,306170330],[314496817,314517149,314531394,314543168,314550977,314554825,314557772,314558938]⟩,⟨1166,[0,0,0,0,0,0,0,306170330],[314465106,314497983,314518315,314532560,314544334,314552143,314555991,314558938]⟩,⟨2947,[0,0,0,0,0,0,0,306170330],[314417564,314468053,314500930,314521262,314535507,314547281,314555090,314558938]⟩,⟨3848,[0,0,0,0,0,0,0,306170330],[314363721,314421412,314471901,314504778,314525110,314539355,314551129,314558938]⟩,⟨7809,[0,0,0,0,0,0,0,306170330],[314287567,314371530,314429221,314479710,314512587,314532919,314547164,314558938]⟩,⟨11774,[0,0,0,0,0,0,0,306170330],[314193459,314299341,314383304,314440995,314491484,314524361,314544693,314558938]⟩,⟨14245,[0,0,0,0,0,0,0,306170330],[314089378,314207704,314313586,314397549,314455240,314505729,314538606,314558938]⟩,⟨20332,[0,0,0,0,0,0,0,306170330],[313947418,314109710,314228036,314333918,314417881,314475572,314526061,314558938]⟩,⟨32877,[0,0,0,0,0,0,0,306170330],[313782552,313980295,314142587,314260913,314366795,314450758,314508449,314558938]⟩,⟨50489,[0,0,0,0,0,0,0,306170330],[313571615,313833041,314030784,314193076,314311402,314417284,314501247,314558938]⟩,⟨57691,[0,0,0,0,0,0,0,306170330],[313260434,313629306,313890732,314088475,314250767,314369093,314474975,314558938]⟩]
private def profile2Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile2Hi : List ℕ := [313260434,313629306,313890732,314088475,314250767,314369093,314474975,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile2State : Saved := eval% run profile1State profile2Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile2Edge : run profile1State profile2Steps=profile2State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile2Good : Exact [57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile2Lo profile2Hi profile2State := by
  have legal : fits profile1Lo profile1Hi profile2Steps=true := by decide +kernel
  have valid := run_exact profile2Steps [119,61,10] profile1Lo profile1Hi profile1State legal profile1Good
  rw [profile2Edge] at valid
  exact valid

private def profile3Steps : List Step := [⟨83963,[0,0,0,0,0,0,0,306170330],[312910812,313344397,313713269,313974695,314172438,314334730,314453056,314558938]⟩,⟨105882,[0,0,0,0,0,0,0,306170330],[312547732,313016694,313450279,313819151,314080577,314278320,314440612,314558938]⟩,⟨118326,[0,0,0,0,0,0,0,306170330],[312119893,312666058,313135020,313568605,313937477,314198903,314396646,314558938]⟩,⟨162292,[0,0,0,0,0,0,0,306170330],[311694026,312282185,312828350,313297312,313730897,314099769,314361195,314558938]⟩,⟨197743,[0,0,0,0,0,0,0,306170330],[311212405,311891769,312479928,313026093,313495055,313928640,314297512,314558938]⟩,⟨261426,[0,0,0,0,0,0,0,306170330],[310389895,311473831,312153195,312741354,313287519,313756481,314190066,314558938]⟩,⟨368872,[0,0,0,0,0,0,0,306170330],[309531684,310758767,311842703,312522067,313110226,313656391,314125353,314558938]⟩,⟨433585,[0,0,0,0,0,0,0,306170330],[308497455,309965269,311192352,312276288,312955652,313543811,314089976,314558938]⟩,⟨468962,[0,0,0,0,0,0,0,306170330],[307410996,308966417,310434231,311661314,312745250,313424614,314012773,314558938]⟩,⟨546165,[0,0,0,0,0,0,0,306170330],[305903476,307957161,309512582,310980396,312207479,313291415,313970779,314558938]⟩,⟨588159,[0,0,0,0,0,0,0,306170330],[304325445,306491635,308545320,310100741,311568555,312795638,313879574,314558938]⟩,⟨679364,[0,0,0,0,0,0,0,306170330],[302473254,305004809,307170999,309224684,310780105,312247919,313475002,314558938]⟩]
private def profile3Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile3Hi : List ℕ := [302473254,305004809,307170999,309224684,310780105,312247919,313475002,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile3State : Saved := eval% run profile2State profile3Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile3Edge : run profile2State profile3Steps=profile3State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile3Good : Exact [679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile3Lo profile3Hi profile3State := by
  have legal : fits profile2Lo profile2Hi profile3Steps=true := by decide +kernel
  have valid := run_exact profile3Steps [57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile2Lo profile2Hi profile2State legal profile2Good
  rw [profile3Edge] at valid
  exact valid

private def profile4Steps : List Step := [⟨1083936,[0,0,0,0,0,0,0,306170330],[300615891,303557190,306088745,308254935,310308620,311864041,313331855,314558938]⟩,⟨1227083,[0,0,0,0,0,0,0,306170330],[298602156,301842974,304784273,307315828,309482018,311535703,313091124,314558938]⟩,⟨1467814,[0,0,0,0,0,0,0,306170330],[296337699,300069970,303310788,306252087,308783642,310949832,313003517,314558938]⟩,⟨1555421,[0,0,0,0,0,0,0,306170330],[293615513,297893120,301625391,304866209,307807508,310339063,312505253,314558938]⟩,⟨2053685,[0,0,0,0,0,0,0,306170330],[291197185,295669198,299946805,303679076,306919894,309861193,312392748,314558938]⟩,⟨2166190,[0,0,0,0,0,0,0,306170330],[287818111,293363375,297835388,302112995,305845266,309086084,312027383,314558938]⟩,⟨2531555,[0,0,0,0,0,0,0,306170330],[284568466,290349666,295894930,300366943,304644550,308376821,311617639,314558938]⟩,⟨2941299,[0,0,0,0,0,0,0,306170330],[281234188,287509765,293290965,298836229,303308242,307585849,311318120,314558938]⟩,⟨3240818,[0,0,0,0,0,0,0,306170330],[277940676,284475006,290750583,296531783,302077047,306549060,310826667,314558938]⟩,⟨3732271,[0,0,0,0,0,0,0,306170330],[273414116,281672947,288207277,294482854,300264054,305809318,310281331,314558938]⟩,⟨4277607,[0,0,0,0,0,0,0,306170330],[267387667,277691723,285950554,292484884,298760461,304541661,310086925,314558938]⟩,⟨4472013,[0,0,0,0,0,0,0,306170330],[260796189,271859680,282163736,290422567,296956897,303232474,309013674,314558938]⟩]
private def profile4Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile4Hi : List ℕ := [260796189,271859680,282163736,290422567,296956897,303232474,309013674,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile4State : Saved := eval% run profile3State profile4Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile4Edge : run profile3State profile4Steps=profile4State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile4Good : Exact [4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile4Lo profile4Hi profile4State := by
  have legal : fits profile3Lo profile3Hi profile4Steps=true := by decide +kernel
  have valid := run_exact profile4Steps [679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile3Lo profile3Hi profile3State legal profile3Good
  rw [profile4Edge] at valid
  exact valid

private def profile5Steps : List Step := [⟨5545264,[0,0,0,0,0,0,0,306170330],[254882876,266341453,277404944,287709000,295967831,302502161,308777738,314558938]⟩,⟨5781200,[0,0,0,0,0,0,0,306170330],[248383678,260664076,272122653,283186144,293490200,301749031,308283361,314558938]⟩,⟨6275577,[0,0,0,0,0,0,0,306170330],[241064219,254659255,266939653,278398230,289461721,299765777,308024608,314558938]⟩,⟨6534330,[0,0,0,0,0,0,0,306170330],[233542705,247598549,261193585,273473983,284932560,295996051,306300107,314558938]⟩,⟨8258831,[0,0,0,0,0,0,0,306170330],[225263511,241801536,255857380,269452416,281732814,293191391,304254882,314558938]⟩,⟨10304056,[0,0,0,0,0,0,0,306170330],[217390607,235567567,252105592,266161436,279756472,292036870,303495447,314558938]⟩,⟨11063491,[0,0,0,0,0,0,0,306170330],[208519304,228454098,246631058,263169083,277224927,290819963,303100361,314558938]⟩,⟨11458577,[0,0,0,0,0,0,0,306170330],[198160738,219977881,239912675,258089635,274627660,288683504,302278540,314558938]⟩,⟨12280398,[0,0,0,0,0,0,0,306170330],[187967884,210441136,232258279,252193073,270370033,286908058,300963902,314558938]⟩,⟨13595036,[0,0,0,0,0,0,0,306170330],[177032339,201562920,224036172,245853315,265788109,283965069,300503094,314558938]⟩,⟨14055844,[0,0,0,0,0,0,0,306170330],[165109685,191088183,215618764,238092016,259909159,279843953,298020913,314558938]⟩,⟨16538025,[0,0,0,0,0,0,0,306170330],[154921677,181647710,207626208,232156789,254630041,276447184,296381978,314558938]⟩]
private def profile5Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile5Hi : List ℕ := [154921677,181647710,207626208,232156789,254630041,276447184,296381978,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile5State : Saved := eval% run profile4State profile5Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile5Edge : run profile4State profile5Steps=profile5State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile5Good : Exact [16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile5Lo profile5Hi profile5State := by
  have legal : fits profile4Lo profile4Hi profile5Steps=true := by decide +kernel
  have valid := run_exact profile5Steps [4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile4Lo profile4Hi profile4State legal profile4Good
  rw [profile5Edge] at valid
  exact valid

private def profile6Steps : List Step := [⟨18176960,[0,0,0,0,0,0,0,306170330],[142390092,173098637,199824670,225803168,250333749,272807001,294624144,314558938]⟩,⟨19934794,[0,0,0,0,0,0,0,306170330],[125312911,162324886,193033431,219759464,245737962,270268543,292741795,314558938]⟩,⟨21817143,[0,0,0,0,0,0,0,306170330],[108151088,147130054,184142029,214850574,241576607,267555105,292085686,314558938]⟩,⟨22473252,[0,0,0,0,0,0,0,306170330],[90632986,130624340,169603306,206615281,237323826,264049859,290028357,314558938]⟩]
private def profile6Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile6Hi : List ℕ := [90632986,130624340,169603306,206615281,237323826,264049859,290028357,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile6State : Saved := eval% run profile5State profile6Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile6Edge : run profile5State profile6Steps=profile6State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile6Good : Exact [22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile6Lo profile6Hi profile6State := by
  have legal : fits profile5Lo profile5Hi profile6Steps=true := by decide +kernel
  have valid := run_exact profile6Steps [16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile5Lo profile5Hi profile5State legal profile5Good
  rw [profile6Edge] at valid
  exact valid

private def profile7Steps : List Step := [⟨24530581,[0,0,0,0,0,0,0,306170330],[73088404,115163567,155154921,194133887,231145862,261854407,288580440,314558938]⟩,⟨25978498,[0,0,0,0,0,0,0,306170330],[49051849,99066902,141142065,181133419,220112385,257124360,287832905,314558938]⟩,⟨26726033,[0,0,0,0,0,0,0,306170330],[22036558,75777882,125792935,167868098,207859452,246838418,283850393,314558938]⟩,⟨30708545,[0,0,0,0,0,0,0,306170330],[0,52745103,106486427,156501480,198576643,238567997,277546963,314558938]⟩]
private def profile7Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile7Hi : List ℕ := [0,52745103,106486427,156501480,198576643,238567997,277546963,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7State : Saved := eval% run profile6State profile7Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile7Edge : run profile6State profile7Steps=profile7State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile7Good : Exact [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile7Lo profile7Hi profile7State := by
  have legal : fits profile6Lo profile6Hi profile7Steps=true := by decide +kernel
  have valid := run_exact profile7Steps [22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile6Lo profile6Hi profile6State legal profile6Good
  rw [profile7Edge] at valid
  exact valid

private def profile8Steps : List Step := [⟨37011975,[0,0,0,0,0,0,0,306170330],[0,29347381,89757078,143498402,193513455,235588618,275579972,314558938]⟩,⟨38978966,[0,0,0,0,0,0,0,306170330],[0,6511832,68326347,128736044,182477368,232492421,274567584,314558938]⟩,⟨39991354,[0,0,0,0,0,0,0,306170330],[0,0,46503186,108317701,168727398,222468722,272483775,314558938]⟩]
private def profile8Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile8Hi : List ℕ := [0,0,46503186,108317701,168727398,222468722,272483775,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8State : Saved := eval% run profile7State profile8Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile8Edge : run profile7State profile8Steps=profile8State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile8Good : Exact [39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile8Lo profile8Hi profile8State := by
  have legal : fits profile7Lo profile7Hi profile8Steps=true := by decide +kernel
  have valid := run_exact profile8Steps [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile7Lo profile7Hi profile7State legal profile7Good
  rw [profile8Edge] at valid
  exact valid

private def profile9Steps : List Step := [⟨42075163,[0,0,0,0,0,0,0,306170330],[0,0,23880837,88578349,150392864,210802561,264543885,314558938]⟩,⟨50015053,[0,0,0,0,0,0,0,306170330],[0,0,4686256,73895890,138593402,200407917,260817614,314558938]⟩,⟨53741324,[0,0,0,0,0,0,0,306170330],[0,0,0,58427580,127637214,192334726,254149241,314558938]⟩]
private def profile9Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile9Hi : List ℕ := [0,0,0,58427580,127637214,192334726,254149241,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9State : Saved := eval% run profile8State profile9Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile9Edge : run profile8State profile9Steps=profile9State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile9Good : Exact [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile9Lo profile9Hi profile9State := by
  have legal : fits profile8Lo profile8Hi profile9Steps=true := by decide +kernel
  have valid := run_exact profile9Steps [39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile8Lo profile8Hi profile8State legal profile8Good
  rw [profile9Edge] at valid
  exact valid

private def profile10Steps : List Step := [⟨60409697,[0,0,0,0,0,0,0,306170330],[0,0,0,43249249,118837277,188046911,252744423,314558938]⟩,⟨61814515,[0,0,0,0,0,0,0,306170330],[0,0,0,24410103,105063764,180651792,249861426,314558938]⟩,⟨64697512,[0,0,0,0,0,0,0,306170330],[0,0,0,3137878,89107615,169761276,245349304,314558938]⟩,⟨69209634,[0,0,0,0,0,0,0,306170330],[0,0,0,0,72347512,158317249,238970910,314558938]⟩]
private def profile10Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile10Hi : List ℕ := [0,0,0,0,72347512,158317249,238970910,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10State : Saved := eval% run profile9State profile10Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile10Edge : run profile9State profile10Steps=profile10State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile10Good : Exact [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile10Lo profile10Hi profile10State := by
  have legal : fits profile9Lo profile9Hi profile10Steps=true := by decide +kernel
  have valid := run_exact profile10Steps [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile9Lo profile9Hi profile9State legal profile9Good
  rw [profile10Edge] at valid
  exact valid

private def profile11Steps : List Step := [⟨75588028,[0,0,0,0,0,0,0,306170330],[0,0,0,0,58278612,147935540,233905277,314558938]⟩,⟨80653661,[0,0,0,0,0,0,0,306170330],[0,0,0,0,43523752,138932273,228589201,314558938]⟩,⟨85969737,[0,0,0,0,0,0,0,306170330],[0,0,0,0,25991002,129493489,224902010,314558938]⟩,⟨89656928,[0,0,0,0,0,0,0,306170330],[0,0,0,0,7910590,115647930,219150417,314558938]⟩]
private def profile11Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile11Hi : List ℕ := [0,0,0,0,7910590,115647930,219150417,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11State : Saved := eval% run profile10State profile11Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile11Edge : run profile10State profile11Steps=profile11State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile11Good : Exact [89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile11Lo profile11Hi profile11State := by
  have legal : fits profile10Lo profile10Hi profile11Steps=true := by decide +kernel
  have valid := run_exact profile11Steps [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile10Lo profile10Hi profile10State legal profile10Good
  rw [profile11Edge] at valid
  exact valid

private def profile12Steps : List Step := [⟨95408521,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,103319111,211056451,314558938]⟩,⟨103502487,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,90226044,206821598,314558938]⟩,⟨107737340,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,69539781,197963384,314558938]⟩,⟨116595554,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,55242118,186135335,314558938]⟩,⟨128423603,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,39885933,183665721,314558938]⟩,⟨130893217,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,24311962,170779150,314558938]⟩,⟨143779788,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,13335984,168091750,314558938]⟩,⟨146467188,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,159803172,314558938]⟩,⟨154755766,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,154085313,314558938]⟩,⟨160473625,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,145213258,314558938]⟩,⟨169345680,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,132817668,314558938]⟩,⟨181741270,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,126370707,314558938]⟩]
private def profile12Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile12Hi : List ℕ := [0,0,0,0,0,0,126370707,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12State : Saved := eval% run profile11State profile12Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile12Edge : run profile11State profile12Steps=profile12State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile12Good : Exact [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile12Lo profile12Hi profile12State := by
  have legal : fits profile11Lo profile11Hi profile12Steps=true := by decide +kernel
  have valid := run_exact profile12Steps [89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile11Lo profile11Hi profile11State legal profile11Good
  rw [profile12Edge] at valid
  exact valid

private def profile13Steps : List Step := [⟨188188231,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,123083654,314558938]⟩,⟨191475284,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,116380555,314558938]⟩,⟨198178383,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,95212386,314558938]⟩,⟨219346552,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,80187544,314558938]⟩,⟨234371394,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,72392069,314558938]⟩,⟨242166869,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,56219363,314558938]⟩,⟨258339575,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,47835796,314558938]⟩,⟨266723142,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,34879919,314558938]⟩,⟨279679019,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,7558036,314558938]⟩,⟨307000902,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,2816797,314558938]⟩,⟨311742141,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,0,314558938]⟩]
private def profile13Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile13Hi : List ℕ := [0,0,0,0,0,0,0,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13State : Saved := eval% run profile12State profile13Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile13Edge : run profile12State profile13Steps=profile13State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile13Good : Exact [311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile13Lo profile13Hi profile13State := by
  have legal : fits profile12Lo profile12Hi profile13Steps=true := by decide +kernel
  have valid := run_exact profile13Steps [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile12Lo profile12Hi profile12State legal profile12Good
  rw [profile13Edge] at valid
  exact valid

private def profile14Steps : List Step := [⟨356925699,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,0,314558938]⟩,⟨373025107,[0,0,0,0,0,0,0,306170330],[0,0,0,0,0,0,0,314558938]⟩]
private def profile14Lo : List ℕ := [0,0,0,0,0,0,0,306170330]
private def profile14Hi : List ℕ := [0,0,0,0,0,0,0,314558938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14State : Saved := eval% run profile13State profile14Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def profile14Edge : run profile13State profile14Steps=profile14State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profile14Good : Exact gapWeights profile14Lo profile14Hi profile14State := by
  have legal : fits profile13Lo profile13Hi profile14Steps=true := by decide +kernel
  have valid := run_exact profile14Steps [311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] profile13Lo profile13Hi profile13State legal profile13Good
  rw [profile14Edge] at valid
  exact valid

abbrev terminal : Window := row (unpack profile14State) 7
theorem bounds (q : ℕ) (lo : 306170330≤q) (hi : q<314558938) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 7 gapWeights) 7).testBit q :=
  profile14Good 7 (by decide) q lo hi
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


private def gaps : List ℕ := [239705649,239924439,240016766,240364970,240656833,241356883,241520868,242880314,243550777,244106786,244440574,244631467,245164264,245879896,246094278,246296389,247013456,247371000,247572625,248002210,248015249,248208131,248329953,248645008,249881951,251700996,251842442,251917966,252750746,252933604,252949227,253749331,254000501,254364732,254678647,254880862,255183871,255588971,256218899,256992854,257138701,257432433,257651954,257905220,258009532,258221913,259138543,259246391,259321908,259749777,260015668,260107577,260707697,260951875,262157260,263008977,263649088,263754427,263875535,264260296,264432455,264869219,265336865,265609358,266126131,267550765,271046543,272254019,272494886,273936924,274867711,274947560,276394171,277555435,278225313,279306401,279403827,279835475,281217926,281368637,281541612,281727847,283575060,284822578,284916843,286167142,286339991,286827558,287066534,287444301,287666627,287753168,288318707,290834142,291343846,292303207,293145295,293784921,293951816,296209824,296391044,296967321,297117029,297440131,297852075,298297339,298446463,300821652,300826814,301448187,305397406,305724602,308450572,309558224,313874796,317820140,319283238,319721793,320643714,322339317,322421971,322662328,323544328,326724048,326833482,326864292,327126749,329594214,329747679,337484005,340035528,341276144,342001228,342235193,342458630,347021481,348676316,348818823,350988574,351468664,351531194,353878006,356349228,356806239,357074850,357536128,360829873,360858019,361355082,364157951,368715011,369846803,370364164,371922384,373822151,374378759,374516975,374760959,381466541,381568500,382579718,383597111]

private def omittedTile (v offset a n : ℕ) := slice v offset a n ^^^ ((1 <<< n)-1)

private theorem omittedTile_bit (v offset a n i : ℕ) (h : i<n) :
    (omittedTile v offset a n).testBit i=true ↔ (v <<< offset).testBit (a+i)=false := by
  simp only [omittedTile,Nat.testBit_xor,sevenWindowSlice_bit _ _ _ _ _ h,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one,h,decide_true]
  cases (v <<< offset).testBit (a+i) <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bitmapWindow :
    omittedTile SevenBand.terminal.bits SevenBand.terminal.offset 306170330 8388608 =
      indicated 306170330 8388608 gaps := by decide +kernel

private theorem not_true_iff_false_bit (bit : Bool) :
    (¬ bit = true) ↔ bit = false := by
  cases bit <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro q lo hi
  let i := q-306170330
  have fit : i<8388608 := by dsimp [i]; omega
  have eq : 306170330+i=q := by dsimp [i]; omega
  have localHit := omittedTile_bit SevenBand.terminal.bits SevenBand.terminal.offset 306170330 8388608 i fit
  rw [bitmapWindow,indicated_bit _ _ _ _ fit,eq] at localHit
  have actual := SevenBand.bounds q lo hi
  change (SevenBand.terminal.bits <<< SevenBand.terminal.offset).testBit q =
    (lookup (FourthPaged.dense 7 SevenBand.gapWeights) 7).testBit q at actual
  rw [actual] at localHit
  change (¬ publicBit (([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)) q) ↔ q ∈ ((([644183,218790,92327,348204,291863,700050,163985,1359446,670463,556009,333788,190893,532797,715632,214382,202111,717067,357544,201625,429585,13039,192882,121822,315055,1236943,1819045,141446,75524,832780,182858,15623,800104,251170,364231,313915,202215,303009,405100,629928,773955,145847,293732,219521,253266,104312,212381,916630,107848,75517,427869,265891,91909,600120,244178,1205385,851717,640111,105339,121108,384761,172159,436764,467646,272493,516773,1424634,3495778,1207476,240867,1442038,930787,79849,1446611,1161264,669878,1081088,97426,431648,1382451,150711,172975,186235,1847213,1247518,94265,1250299,172849,487567,238976,377767,222326,86541,565539,2515435,509704,959361,842088,639626,166895,2258008,181220,576277,149708,323102,411944,445264,149124,2375189,5162,621373,3949219,327196,2725970,1107652,4316572,3945344,1463098,438555,921921,1695603,82654,240357,882000,3179720,109434,30810,262457,2467465,153465,7736326,2551523,1240616,725084,233965,223437,4562851,1654835,142507,2169751,480090,62530,2346812,2471222,457011,268611,461278,3293745,28146,497063,2802869,4557060,1131792,517361,1558220,1899767,556608,138216,243984,6705582,101959,1011218,1017393] : List ℕ).foldl (fun (s : ℕ × List ℕ) d => (s.1+d,(s.1+d)::s.2)) (239061466,[])).2.reverse).toFinset
  have exactWeights : (([547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)) = SevenBand.gapWeights := by decide +kernel
  have exactGaps : ((([644183,218790,92327,348204,291863,700050,163985,1359446,670463,556009,333788,190893,532797,715632,214382,202111,717067,357544,201625,429585,13039,192882,121822,315055,1236943,1819045,141446,75524,832780,182858,15623,800104,251170,364231,313915,202215,303009,405100,629928,773955,145847,293732,219521,253266,104312,212381,916630,107848,75517,427869,265891,91909,600120,244178,1205385,851717,640111,105339,121108,384761,172159,436764,467646,272493,516773,1424634,3495778,1207476,240867,1442038,930787,79849,1446611,1161264,669878,1081088,97426,431648,1382451,150711,172975,186235,1847213,1247518,94265,1250299,172849,487567,238976,377767,222326,86541,565539,2515435,509704,959361,842088,639626,166895,2258008,181220,576277,149708,323102,411944,445264,149124,2375189,5162,621373,3949219,327196,2725970,1107652,4316572,3945344,1463098,438555,921921,1695603,82654,240357,882000,3179720,109434,30810,262457,2467465,153465,7736326,2551523,1240616,725084,233965,223437,4562851,1654835,142507,2169751,480090,62530,2346812,2471222,457011,268611,461278,3293745,28146,497063,2802869,4557060,1131792,517361,1558220,1899767,556608,138216,243984,6705582,101959,1011218,1017393] : List ℕ).foldl (fun (s : ℕ × List ℕ) d => (s.1+d,(s.1+d)::s.2)) (239061466,[])).2.reverse) = gaps := by decide +kernel
  rw [exactWeights,exactGaps,publicBit_iff,List.mem_toFinset]
  exact (not_true_iff_false_bit _).trans localHit.symm

end Pilot

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := Pilot.result
