import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def r152QuarterWeights : List ℕ := [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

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


private def seedLo : List ℕ := [0,0,0,0,0,0,0,167772160]
private def seedHi : List ℕ := [201321398,201324345,201325511,201326054,201326402,201326521,201326582,201326592]
private theorem good0 : SevenBand.Exact [] seedLo seedHi seed := init _ _

private def group1 : List SevenBand.Step := [⟨10,[0,0,0,0,0,0,0,167772160],[201317560,201321408,201324355,201325521,201326064,201326412,201326531,201326592]⟩,⟨61,[0,0,0,0,0,0,0,167772160],[201309812,201317621,201321469,201324416,201325582,201326125,201326473,201326592]⟩,⟨119,[0,0,0,0,0,0,0,167772160],[201298157,201309931,201317740,201321588,201324535,201325701,201326244,201326592]⟩,⟨348,[0,0,0,0,0,0,0,167772160],[201284260,201298505,201310279,201318088,201321936,201324883,201326049,201326592]⟩,⟨543,[0,0,0,0,0,0,0,167772160],[201264471,201284803,201299048,201310822,201318631,201322479,201325426,201326592]⟩,⟨1166,[0,0,0,0,0,0,0,167772160],[201232760,201265637,201285969,201300214,201311988,201319797,201323645,201326592]⟩,⟨2947,[0,0,0,0,0,0,0,167772160],[201185218,201235707,201268584,201288916,201303161,201314935,201322744,201326592]⟩,⟨3848,[0,0,0,0,0,0,0,167772160],[201131375,201189066,201239555,201272432,201292764,201307009,201318783,201326592]⟩,⟨7809,[0,0,0,0,0,0,0,167772160],[201055221,201139184,201196875,201247364,201280241,201300573,201314818,201326592]⟩,⟨11774,[0,0,0,0,0,0,0,167772160],[200961113,201066995,201150958,201208649,201259138,201292015,201312347,201326592]⟩,⟨14245,[0,0,0,0,0,0,0,167772160],[200857032,200975358,201081240,201165203,201222894,201273383,201306260,201326592]⟩,⟨20332,[0,0,0,0,0,0,0,167772160],[200715072,200877364,200995690,201101572,201185535,201243226,201293715,201326592]⟩]
private def lo1 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi1 : List ℕ := [200715072,200877364,200995690,201101572,201185535,201243226,201293715,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed group1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1 : run seed group1=state1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good1 : SevenBand.Exact [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo1 hi1 state1 := by
  have legal : fits seedLo seedHi group1=true := by decide +kernel
  have model := run_exact group1 [] seedLo seedHi seed legal good0
  rw [edge1] at model
  exact model

private def group2 : List SevenBand.Step := [⟨32877,[0,0,0,0,0,0,0,167772160],[200550206,200747949,200910241,201028567,201134449,201218412,201276103,201326592]⟩,⟨50489,[0,0,0,0,0,0,0,167772160],[200339269,200600695,200798438,200960730,201079056,201184938,201268901,201326592]⟩,⟨57691,[0,0,0,0,0,0,0,167772160],[200028088,200396960,200658386,200856129,201018421,201136747,201242629,201326592]⟩,⟨83963,[0,0,0,0,0,0,0,167772160],[199678466,200112051,200480923,200742349,200940092,201102384,201220710,201326592]⟩,⟨105882,[0,0,0,0,0,0,0,167772160],[199315386,199784348,200217933,200586805,200848231,201045974,201208266,201326592]⟩,⟨118326,[0,0,0,0,0,0,0,167772160],[198887547,199433712,199902674,200336259,200705131,200966557,201164300,201326592]⟩,⟨162292,[0,0,0,0,0,0,0,167772160],[198461680,199049839,199596004,200064966,200498551,200867423,201128849,201326592]⟩,⟨197743,[0,0,0,0,0,0,0,167772160],[197980059,198659423,199247582,199793747,200262709,200696294,201065166,201326592]⟩,⟨261426,[0,0,0,0,0,0,0,167772160],[197157549,198241485,198920849,199509008,200055173,200524135,200957720,201326592]⟩,⟨368872,[0,0,0,0,0,0,0,167772160],[196299338,197526421,198610357,199289721,199877880,200424045,200893007,201326592]⟩,⟨433585,[0,0,0,0,0,0,0,167772160],[195265109,196732923,197960006,199043942,199723306,200311465,200857630,201326592]⟩,⟨468962,[0,0,0,0,0,0,0,167772160],[194178650,195734071,197201885,198428968,199512904,200192268,200780427,201326592]⟩]
private def lo2 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi2 : List ℕ := [194178650,195734071,197201885,198428968,199512904,200192268,200780427,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 group2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2 : run state1 group2=state2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good2 : SevenBand.Exact [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 := by
  have legal : fits lo1 hi1 group2=true := by decide +kernel
  have model := run_exact group2 [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo1 hi1 state1 legal good1
  rw [edge2] at model
  exact model

private def group3 : List SevenBand.Step := [⟨546165,[0,0,0,0,0,0,0,167772160],[192671130,194724815,196280236,197748050,198975133,200059069,200738433,201326592]⟩,⟨588159,[0,0,0,0,0,0,0,167772160],[191093099,193259289,195312974,196868395,198336209,199563292,200647228,201326592]⟩,⟨679364,[0,0,0,0,0,0,0,167772160],[189240908,191772463,193938653,195992338,197547759,199015573,200242656,201326592]⟩,⟨1083936,[0,0,0,0,0,0,0,167772160],[187383545,190324844,192856399,195022589,197076274,198631695,200099509,201326592]⟩,⟨1227083,[0,0,0,0,0,0,0,167772160],[185369810,188610628,191551927,194083482,196249672,198303357,199858778,201326592]⟩,⟨1467814,[0,0,0,0,0,0,0,167772160],[183105353,186837624,190078442,193019741,195551296,197717486,199771171,201326592]⟩,⟨1555421,[0,0,0,0,0,0,0,167772160],[180383167,184660774,188393045,191633863,194575162,197106717,199272907,201326592]⟩,⟨2053685,[0,0,0,0,0,0,0,167772160],[177964839,182436852,186714459,190446730,193687548,196628847,199160402,201326592]⟩,⟨2166190,[0,0,0,0,0,0,0,167772160],[174585765,180131029,184603042,188880649,192612920,195853738,198795037,201326592]⟩,⟨2531555,[0,0,0,0,0,0,0,167772160],[171336120,177117320,182662584,187134597,191412204,195144475,198385293,201326592]⟩,⟨2941299,[0,0,0,0,0,0,0,167772160],[168001842,174277419,180058619,185603883,190075896,194353503,198085774,201326592]⟩,⟨3240818,[0,0,0,0,0,0,0,167772160],[164708330,171242660,177518237,183299437,188844701,193316714,197594321,201326592]⟩]
private def lo3 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi3 : List ℕ := [164708330,171242660,177518237,183299437,188844701,193316714,197594321,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 group3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3 : run state2 group3=state3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good3 : SevenBand.Exact [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 := by
  have legal : fits lo2 hi2 group3=true := by decide +kernel
  have model := run_exact group3 [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 legal good2
  rw [edge3] at model
  exact model

private def group4 : List SevenBand.Step := [⟨3732271,[0,0,0,0,0,0,0,167772160],[160181770,168440601,174974931,181250508,187031708,192576972,197048985,201326592]⟩,⟨4277607,[0,0,0,0,0,0,0,167772160],[154155321,164459377,172718208,179252538,185528115,191309315,196854579,201326592]⟩,⟨4472013,[0,0,0,0,0,0,0,167772160],[147563843,158627334,168931390,177190221,183724551,190000128,195781328,201326592]⟩,⟨5545264,[0,0,0,0,0,0,0,167772160],[141650530,153109107,164172598,174476654,182735485,189269815,195545392,201326592]⟩,⟨5781200,[0,0,0,0,0,0,0,167772160],[135151332,147431730,158890307,169953798,180257854,188516685,195051015,201326592]⟩,⟨6275577,[0,0,0,0,0,0,0,167772160],[127831873,141426909,153707307,165165884,176229375,186533431,194792262,201326592]⟩,⟨6534330,[0,0,0,0,0,0,0,167772160],[120310359,134366203,147961239,160241637,171700214,182763705,193067761,201326592]⟩,⟨8258831,[0,0,0,0,0,0,0,167772160],[112031165,128569190,142625034,156220070,168500468,179959045,191022536,201326592]⟩,⟨10304056,[0,0,0,0,0,0,0,167772160],[104158261,122335221,138873246,152929090,166524126,178804524,190263101,201326592]⟩,⟨11063491,[0,0,0,0,0,0,0,167772160],[95286958,115221752,133398712,149936737,163992581,177587617,189868015,201326592]⟩,⟨11458577,[0,0,0,0,0,0,0,167772160],[84928392,106745535,126680329,144857289,161395314,175451158,189046194,201326592]⟩,⟨12280398,[0,0,0,0,0,0,0,167772160],[74735538,97208790,119025933,138960727,157137687,173675712,187731556,201326592]⟩]
private def lo4 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi4 : List ℕ := [74735538,97208790,119025933,138960727,157137687,173675712,187731556,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 group4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4 : run state3 group4=state4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good4 : SevenBand.Exact [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 := by
  have legal : fits lo3 hi3 group4=true := by decide +kernel
  have model := run_exact group4 [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 legal good3
  rw [edge4] at model
  exact model

private def group5 : List SevenBand.Step := [⟨13595036,[0,0,0,0,0,0,0,167772160],[63799993,88330574,110803826,132620969,152555763,170732723,187270748,201326592]⟩,⟨14055844,[0,0,0,0,0,0,0,167772160],[51877339,77855837,102386418,124859670,146676813,166611607,184788567,201326592]⟩,⟨16538025,[0,0,0,0,0,0,0,167772160],[41689331,68415364,94393862,118924443,141397695,163214838,183149632,201326592]⟩,⟨18176960,[0,0,0,0,0,0,0,167772160],[29157746,59866291,86592324,112570822,137101403,159574655,181391798,201326592]⟩,⟨19934794,[0,0,0,0,0,0,0,167772160],[12080565,49092540,79801085,106527118,132505616,157036197,179509449,201326592]⟩,⟨21817143,[0,0,0,0,0,0,0,167772160],[0,33897708,70909683,101618228,128344261,154322759,178853340,201326592]⟩,⟨22473252,[0,0,0,0,0,0,0,167772160],[0,17391994,56370960,93382935,124091480,150817513,176796011,201326592]⟩,⟨24530581,[0,0,0,0,0,0,0,167772160],[0,1931221,41922575,80901541,117913516,148622061,175348094,201326592]⟩]
private def lo5 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi5 : List ℕ := [0,1931221,41922575,80901541,117913516,148622061,175348094,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 group5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5 : run state4 group5=state5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good5 : SevenBand.Exact [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 := by
  have legal : fits lo4 hi4 group5=true := by decide +kernel
  have model := run_exact group5 [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 legal good4
  rw [edge5] at model
  exact model

private def group6 : List SevenBand.Step := [⟨25978498,[0,0,0,0,0,0,0,167772160],[0,0,27909719,67901073,106880039,143892014,174600559,201326592]⟩,⟨26726033,[0,0,0,0,0,0,0,167772160],[0,0,12560589,54635752,94627106,133606072,170618047,201326592]⟩,⟨30708545,[0,0,0,0,0,0,0,167772160],[0,0,0,43269134,85344297,125335651,164314617,201326592]⟩,⟨37011975,[0,0,0,0,0,0,0,167772160],[0,0,0,30266056,80281109,122356272,162347626,201326592]⟩,⟨38978966,[0,0,0,0,0,0,0,167772160],[0,0,0,15503698,69245022,119260075,161335238,201326592]⟩,⟨39991354,[0,0,0,0,0,0,0,167772160],[0,0,0,0,55495052,109236376,159251429,201326592]⟩,⟨42075163,[0,0,0,0,0,0,0,167772160],[0,0,0,0,37160518,97570215,151311539,201326592]⟩,⟨50015053,[0,0,0,0,0,0,0,167772160],[0,0,0,0,25361056,87175571,147585268,201326592]⟩]
private def lo6 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi6 : List ℕ := [0,0,0,0,25361056,87175571,147585268,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : Saved := eval% run state5 group6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6 : run state5 group6=state6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good6 : SevenBand.Exact [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 := by
  have legal : fits lo5 hi5 group6=true := by decide +kernel
  have model := run_exact group6 [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 legal good5
  rw [edge6] at model
  exact model

private def group7 : List SevenBand.Step := [⟨53741324,[0,0,0,0,0,0,0,167772160],[0,0,0,0,14404868,79102380,140916895,201326592]⟩,⟨60409697,[0,0,0,0,0,0,0,167772160],[0,0,0,0,5604931,74814565,139512077,201326592]⟩,⟨61814515,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,67419446,136629080,201326592]⟩,⟨64697512,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,56528930,132116958,201326592]⟩,⟨69209634,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,45084903,125738564,201326592]⟩,⟨75588028,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,34703194,120672931,201326592]⟩,⟨80653661,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,25699927,115356855,201326592]⟩,⟨85969737,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,16261143,111669664,201326592]⟩,⟨89656928,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,2415584,105918071,201326592]⟩,⟨95408521,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,97824105,201326592]⟩,⟨103502487,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,93589252,201326592]⟩,⟨107737340,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,84731038,201326592]⟩]
private def lo7 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi7 : List ℕ := [0,0,0,0,0,0,84731038,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state7 : Saved := eval% run state6 group7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7 : run state6 group7=state7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good7 : SevenBand.Exact [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo7 hi7 state7 := by
  have legal : fits lo6 hi6 group7=true := by decide +kernel
  have model := run_exact group7 [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 legal good6
  rw [edge7] at model
  exact model

private def group8 : List SevenBand.Step := [⟨116595554,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,72902989,201326592]⟩,⟨128423603,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,70433375,201326592]⟩,⟨130893217,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,57546804,201326592]⟩,⟨143779788,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,54859404,201326592]⟩,⟨146467188,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,46570826,201326592]⟩,⟨154755766,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,40852967,201326592]⟩,⟨160473625,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,31980912,201326592]⟩,⟨169345680,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,19585322,201326592]⟩,⟨181741270,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,13138361,201326592]⟩,⟨188188231,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,9851308,201326592]⟩,⟨191475284,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,3148209,201326592]⟩,⟨198178383,[0,0,0,0,0,0,0,167772160],[0,0,0,0,0,0,0,201326592]⟩]
private def lo8 : List ℕ := [0,0,0,0,0,0,0,167772160]
private def hi8 : List ℕ := [0,0,0,0,0,0,0,201326592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state8 : Saved := eval% run state7 group8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8 : run state7 group8=state8 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good8 : SevenBand.Exact r152QuarterWeights lo8 hi8 state8 := by
  have legal : fits lo7 hi7 group8=true := by decide +kernel
  have model := run_exact group8 [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo7 hi7 state7 legal good7
  rw [edge8] at model
  exact model

abbrev terminal : Window := row (unpack state8) 7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bounds (q : ℕ) (lo : 167772160≤q) (hi : q<201326592) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 7 r152QuarterWeights) 7).testBit q :=
  good8 7 (by decide) q lo hi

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


theorem pop_eq_sum (v len : ℕ) (small : (len+31)/32 < 4294967295) :
    FourthWinFast.pop len v = missingSum v len := by
  calc
    _ = missingCount (⟨0,v⟩ : Window) len := by
      rw [FourthWinFast.pop_eq]
      simp [missingCount]
    _ = missingSum (expanded (⟨0,v⟩ : Window)) len := FourthWindow.missing_eq _ _ small
    _ = _ := by simp [expanded]


private def holesBefore (v : Window) (n : ℕ) := ((range n).filter (fun q => (expanded v).testBit q=false)).card

private theorem extend (v : Window) (a n : ℕ) (small : (n+31)/32<4294967295) :
    holesBefore v (a+n) = holesBefore v a + FourthWinFast.pop n (slice v.bits v.offset a n) := by
  unfold holesBefore
  rw [pop_eq_sum _ _ small]
  simp only [Finset.card_filter,missingSum,Finset.sum_range_add]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [sevenWindowSlice_bit v.bits v.offset a n q (mem_range.mp hq)] <;> rfl


private abbrev win : Window := SevenBand.terminal

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk0 : ℕ := eval% slice win.bits win.offset 167772160 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk0Eq : slice win.bits win.offset 167772160 2097152 = chunk0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes0 : ℕ := eval% FourthWinFast.pop 2097152 chunk0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes0Eq : FourthWinFast.pop 2097152 chunk0 = holes0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance0 :
    holesBefore win 169869312 = holesBefore win 167772160 + holes0 := by
  have step := extend win 167772160 2097152 (by decide)
  rw [chunk0Eq, holes0Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk1 : ℕ := eval% slice win.bits win.offset 169869312 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk1Eq : slice win.bits win.offset 169869312 2097152 = chunk1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes1 : ℕ := eval% FourthWinFast.pop 2097152 chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes1Eq : FourthWinFast.pop 2097152 chunk1 = holes1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance1 :
    holesBefore win 171966464 = holesBefore win 169869312 + holes1 := by
  have step := extend win 169869312 2097152 (by decide)
  rw [chunk1Eq, holes1Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk2 : ℕ := eval% slice win.bits win.offset 171966464 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk2Eq : slice win.bits win.offset 171966464 2097152 = chunk2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes2 : ℕ := eval% FourthWinFast.pop 2097152 chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes2Eq : FourthWinFast.pop 2097152 chunk2 = holes2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance2 :
    holesBefore win 174063616 = holesBefore win 171966464 + holes2 := by
  have step := extend win 171966464 2097152 (by decide)
  rw [chunk2Eq, holes2Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk3 : ℕ := eval% slice win.bits win.offset 174063616 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk3Eq : slice win.bits win.offset 174063616 2097152 = chunk3 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes3 : ℕ := eval% FourthWinFast.pop 2097152 chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes3Eq : FourthWinFast.pop 2097152 chunk3 = holes3 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance3 :
    holesBefore win 176160768 = holesBefore win 174063616 + holes3 := by
  have step := extend win 174063616 2097152 (by decide)
  rw [chunk3Eq, holes3Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk4 : ℕ := eval% slice win.bits win.offset 176160768 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk4Eq : slice win.bits win.offset 176160768 2097152 = chunk4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes4 : ℕ := eval% FourthWinFast.pop 2097152 chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes4Eq : FourthWinFast.pop 2097152 chunk4 = holes4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance4 :
    holesBefore win 178257920 = holesBefore win 176160768 + holes4 := by
  have step := extend win 176160768 2097152 (by decide)
  rw [chunk4Eq, holes4Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk5 : ℕ := eval% slice win.bits win.offset 178257920 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk5Eq : slice win.bits win.offset 178257920 2097152 = chunk5 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes5 : ℕ := eval% FourthWinFast.pop 2097152 chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes5Eq : FourthWinFast.pop 2097152 chunk5 = holes5 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance5 :
    holesBefore win 180355072 = holesBefore win 178257920 + holes5 := by
  have step := extend win 178257920 2097152 (by decide)
  rw [chunk5Eq, holes5Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk6 : ℕ := eval% slice win.bits win.offset 180355072 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk6Eq : slice win.bits win.offset 180355072 2097152 = chunk6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes6 : ℕ := eval% FourthWinFast.pop 2097152 chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes6Eq : FourthWinFast.pop 2097152 chunk6 = holes6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance6 :
    holesBefore win 182452224 = holesBefore win 180355072 + holes6 := by
  have step := extend win 180355072 2097152 (by decide)
  rw [chunk6Eq, holes6Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk7 : ℕ := eval% slice win.bits win.offset 182452224 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk7Eq : slice win.bits win.offset 182452224 2097152 = chunk7 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes7 : ℕ := eval% FourthWinFast.pop 2097152 chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes7Eq : FourthWinFast.pop 2097152 chunk7 = holes7 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance7 :
    holesBefore win 184549376 = holesBefore win 182452224 + holes7 := by
  have step := extend win 182452224 2097152 (by decide)
  rw [chunk7Eq, holes7Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk8 : ℕ := eval% slice win.bits win.offset 184549376 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk8Eq : slice win.bits win.offset 184549376 2097152 = chunk8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes8 : ℕ := eval% FourthWinFast.pop 2097152 chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes8Eq : FourthWinFast.pop 2097152 chunk8 = holes8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance8 :
    holesBefore win 186646528 = holesBefore win 184549376 + holes8 := by
  have step := extend win 184549376 2097152 (by decide)
  rw [chunk8Eq, holes8Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk9 : ℕ := eval% slice win.bits win.offset 186646528 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk9Eq : slice win.bits win.offset 186646528 2097152 = chunk9 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes9 : ℕ := eval% FourthWinFast.pop 2097152 chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes9Eq : FourthWinFast.pop 2097152 chunk9 = holes9 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance9 :
    holesBefore win 188743680 = holesBefore win 186646528 + holes9 := by
  have step := extend win 186646528 2097152 (by decide)
  rw [chunk9Eq, holes9Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk10 : ℕ := eval% slice win.bits win.offset 188743680 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk10Eq : slice win.bits win.offset 188743680 2097152 = chunk10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes10 : ℕ := eval% FourthWinFast.pop 2097152 chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes10Eq : FourthWinFast.pop 2097152 chunk10 = holes10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance10 :
    holesBefore win 190840832 = holesBefore win 188743680 + holes10 := by
  have step := extend win 188743680 2097152 (by decide)
  rw [chunk10Eq, holes10Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk11 : ℕ := eval% slice win.bits win.offset 190840832 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk11Eq : slice win.bits win.offset 190840832 2097152 = chunk11 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes11 : ℕ := eval% FourthWinFast.pop 2097152 chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes11Eq : FourthWinFast.pop 2097152 chunk11 = holes11 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance11 :
    holesBefore win 192937984 = holesBefore win 190840832 + holes11 := by
  have step := extend win 190840832 2097152 (by decide)
  rw [chunk11Eq, holes11Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk12 : ℕ := eval% slice win.bits win.offset 192937984 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk12Eq : slice win.bits win.offset 192937984 2097152 = chunk12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes12 : ℕ := eval% FourthWinFast.pop 2097152 chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes12Eq : FourthWinFast.pop 2097152 chunk12 = holes12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance12 :
    holesBefore win 195035136 = holesBefore win 192937984 + holes12 := by
  have step := extend win 192937984 2097152 (by decide)
  rw [chunk12Eq, holes12Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk13 : ℕ := eval% slice win.bits win.offset 195035136 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk13Eq : slice win.bits win.offset 195035136 2097152 = chunk13 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes13 : ℕ := eval% FourthWinFast.pop 2097152 chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes13Eq : FourthWinFast.pop 2097152 chunk13 = holes13 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance13 :
    holesBefore win 197132288 = holesBefore win 195035136 + holes13 := by
  have step := extend win 195035136 2097152 (by decide)
  rw [chunk13Eq, holes13Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk14 : ℕ := eval% slice win.bits win.offset 197132288 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk14Eq : slice win.bits win.offset 197132288 2097152 = chunk14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes14 : ℕ := eval% FourthWinFast.pop 2097152 chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes14Eq : FourthWinFast.pop 2097152 chunk14 = holes14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance14 :
    holesBefore win 199229440 = holesBefore win 197132288 + holes14 := by
  have step := extend win 197132288 2097152 (by decide)
  rw [chunk14Eq, holes14Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def chunk15 : ℕ := eval% slice win.bits win.offset 199229440 2097152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk15Eq : slice win.bits win.offset 199229440 2097152 = chunk15 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def holes15 : ℕ := eval% FourthWinFast.pop 2097152 chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem holes15Eq : FourthWinFast.pop 2097152 chunk15 = holes15 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem advance15 :
    holesBefore win 201326592 = holesBefore win 199229440 + holes15 := by
  have step := extend win 199229440 2097152 (by decide)
  rw [chunk15Eq, holes15Eq] at step
  exact step

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem firstPageTotal : holes0 + holes1 + holes2 + holes3 + holes4 + holes5 + holes6 + holes7 = 285 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem secondPageTotal : holes8 + holes9 + holes10 + holes11 + holes12 + holes13 + holes14 + holes15 = 173 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem tally : holesBefore win 201326592=holesBefore win 167772160+458 := by
  have sum : (holes0 + holes1 + holes2 + holes3 + holes4 + holes5 + holes6 + holes7 + holes8 + holes9 + holes10 + holes11 + holes12 + holes13 + holes14 + holes15) = 458 := by
    have left := firstPageTotal
    have right := secondPageTotal
    omega
  have count : holesBefore win 201326592 = holesBefore win 167772160+(holes0 + holes1 + holes2 + holes3 + holes4 + holes5 + holes6 + holes7 + holes8 + holes9 + holes10 + holes11 + holes12 + holes13 + holes14 + holes15) := by
    calc
      _ = holesBefore win 199229440 + holes15 := advance15
      _ = _ := by
        rw [advance14, advance13, advance12, advance11, advance10, advance9, advance8, advance7, advance6, advance5, advance4, advance3, advance2, advance1, advance0]
        simp only [Nat.add_assoc]
  rw [count, sum]

private theorem bit_partition (v : Window) (a b : ℕ) (ab : a ≤ b) :
    ((range b).filter (fun q => a ≤ q ∧ (expanded v).testBit q = false)).card +
      holesBefore v a = holesBefore v b := by
  let early := (range a).filter (fun q => (expanded v).testBit q = false)
  let late := (range b).filter (fun q => a ≤ q ∧ (expanded v).testBit q = false)
  have disj : Disjoint late early := by
    apply disjoint_left.mpr
    intro q hl he
    have lower := (mem_filter.mp hl).2.1
    have upper := mem_range.mp (mem_filter.mp he).1
    omega
  have joined : late ∪ early = (range b).filter (fun q => (expanded v).testBit q = false) := by
    apply Finset.ext
    intro q
    simp only [late, early, mem_union, mem_filter, mem_range]
    by_cases bit : (expanded v).testBit q = false
    · simp only [bit, and_true]
      omega
    · simp [bit]
  exact (card_union_of_disjoint disj).symm.trans (congrArg Finset.card joined)


private def represents (q : ℕ) : Prop := publicBit r152QuarterWeights q

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem correct (q : ℕ) (lo : 167772160≤q) (hi : q<201326592) :
    represents q ↔ (expanded win).testBit q = true := by
  have point := SevenBand.bounds q lo hi
  exact (publicBit_iff r152QuarterWeights q).trans
    ⟨fun h => point.trans h, fun h => point.symm.trans h⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem tally_band :
    ((range 201326592).filter (fun q => 167772160 ≤ q ∧ (expanded win).testBit q = false)).card = 458 := by
  exact Nat.add_right_cancel
    ((bit_partition win 167772160 201326592 (by decide)).trans (tally.trans (Nat.add_comm _ _)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem count : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3
  refine (congrArg Finset.card ?_).trans tally_band
  apply Finset.ext
  intro q
  simp only [mem_filter, mem_range]
  by_cases h : q < 201326592
  · by_cases lower : 167772160 ≤ q
    · simp only [h, lower, true_and]
      change ¬ represents q ↔ (expanded win).testBit q = false
      have boolCheck (bit : Bool) : (¬ bit = true) ↔ bit = false := by
        cases bit <;> simp
      exact (not_congr (correct q lower h)).trans (boolCheck ((expanded win).testBit q))
    · simp only [h, lower, true_and, false_and]
  · simp only [h, false_and]

end Pilot

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := Pilot.count
