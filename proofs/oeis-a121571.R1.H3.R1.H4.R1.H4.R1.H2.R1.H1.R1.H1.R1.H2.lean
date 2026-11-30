import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
    rw [show q-(max lo win.offset)+(max lo win.offset-win.offset)=q-win.offset by omega]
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
private def seedLo : List ℕ := [0,0,0,0,0,0,0,0]
private def seedHi : List ℕ := [100658102,100661049,100662215,100662758,100663106,100663225,100663286,100663296]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def group1 : List Step := [⟨10,[0,0,0,0,0,0,0,0],[100654264,100658112,100661059,100662225,100662768,100663116,100663235,100663296]⟩,⟨61,[0,0,0,0,0,0,0,0],[100646516,100654325,100658173,100661120,100662286,100662829,100663177,100663296]⟩,⟨119,[0,0,0,0,0,0,0,0],[100634861,100646635,100654444,100658292,100661239,100662405,100662948,100663296]⟩,⟨348,[0,0,0,0,0,0,0,0],[100620964,100635209,100646983,100654792,100658640,100661587,100662753,100663296]⟩,⟨543,[0,0,0,0,0,0,0,0],[100601175,100621507,100635752,100647526,100655335,100659183,100662130,100663296]⟩,⟨1166,[0,0,0,0,0,0,0,0],[100569464,100602341,100622673,100636918,100648692,100656501,100660349,100663296]⟩,⟨2947,[0,0,0,0,0,0,0,0],[100521922,100572411,100605288,100625620,100639865,100651639,100659448,100663296]⟩,⟨3848,[0,0,0,0,0,0,0,0],[100468079,100525770,100576259,100609136,100629468,100643713,100655487,100663296]⟩,⟨7809,[0,0,0,0,0,0,0,0],[100391925,100475888,100533579,100584068,100616945,100637277,100651522,100663296]⟩,⟨11774,[0,0,0,0,0,0,0,0],[100297817,100403699,100487662,100545353,100595842,100628719,100649051,100663296]⟩,⟨14245,[0,0,0,0,0,0,0,0],[100193736,100312062,100417944,100501907,100559598,100610087,100642964,100663296]⟩,⟨20332,[0,0,0,0,0,0,0,0],[100051776,100214068,100332394,100438276,100522239,100579930,100630419,100663296]⟩]
private def lo1 : List ℕ := [0,0,0,0,0,0,0,0]
private def hi1 : List ℕ := [100051776,100214068,100332394,100438276,100522239,100579930,100630419,100663296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed group1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1 : run seed group1=state1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo1 hi1 state1 := by
  have legal : fits seedLo seedHi group1=true := by decide +kernel
  have model := run_exact group1 [] seedLo seedHi seed legal good0
  rw [edge1] at model
  exact model

private def group2 : List Step := [⟨32877,[0,0,0,0,0,0,0,0],[99886910,100084653,100246945,100365271,100471153,100555116,100612807,100663296]⟩,⟨50489,[0,0,0,0,0,0,0,0],[99675973,99937399,100135142,100297434,100415760,100521642,100605605,100663296]⟩,⟨57691,[0,0,0,0,0,0,0,0],[99364792,99733664,99995090,100192833,100355125,100473451,100579333,100663296]⟩,⟨83963,[0,0,0,0,0,0,0,0],[99015170,99448755,99817627,100079053,100276796,100439088,100557414,100663296]⟩,⟨105882,[0,0,0,0,0,0,0,0],[98652090,99121052,99554637,99923509,100184935,100382678,100544970,100663296]⟩,⟨118326,[0,0,0,0,0,0,0,0],[98224251,98770416,99239378,99672963,100041835,100303261,100501004,100663296]⟩,⟨162292,[0,0,0,0,0,0,0,0],[97798384,98386543,98932708,99401670,99835255,100204127,100465553,100663296]⟩,⟨197743,[0,0,0,0,0,0,0,0],[97316763,97996127,98584286,99130451,99599413,100032998,100401870,100663296]⟩,⟨261426,[0,0,0,0,0,0,0,0],[96494253,97578189,98257553,98845712,99391877,99860839,100294424,100663296]⟩,⟨368872,[0,0,0,0,0,0,0,0],[95636042,96863125,97947061,98626425,99214584,99760749,100229711,100663296]⟩,⟨433585,[0,0,0,0,0,0,0,0],[94601813,96069627,97296710,98380646,99060010,99648169,100194334,100663296]⟩,⟨468962,[0,0,0,0,0,0,0,0],[93515354,95070775,96538589,97765672,98849608,99528972,100117131,100663296]⟩]
private def lo2 : List ℕ := [0,0,0,0,0,0,0,0]
private def hi2 : List ℕ := [93515354,95070775,96538589,97765672,98849608,99528972,100117131,100663296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 group2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2 : run state1 group2=state2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 := by
  have legal : fits lo1 hi1 group2=true := by decide +kernel
  have model := run_exact group2 [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo1 hi1 state1 legal good1
  rw [edge2] at model
  exact model

private def group3 : List Step := [⟨546165,[0,0,0,0,0,0,0,0],[92007834,94061519,95616940,97084754,98311837,99395773,100075137,100663296]⟩,⟨588159,[0,0,0,0,0,0,0,0],[90429803,92595993,94649678,96205099,97672913,98899996,99983932,100663296]⟩,⟨679364,[0,0,0,0,0,0,0,0],[88577612,91109167,93275357,95329042,96884463,98352277,99579360,100663296]⟩,⟨1083936,[0,0,0,0,0,0,0,0],[86720249,89661548,92193103,94359293,96412978,97968399,99436213,100663296]⟩,⟨1227083,[0,0,0,0,0,0,0,0],[84706514,87947332,90888631,93420186,95586376,97640061,99195482,100663296]⟩,⟨1467814,[0,0,0,0,0,0,0,0],[82442057,86174328,89415146,92356445,94888000,97054190,99107875,100663296]⟩,⟨1555421,[0,0,0,0,0,0,0,0],[79719871,83997478,87729749,90970567,93911866,96443421,98609611,100663296]⟩,⟨2053685,[0,0,0,0,0,0,0,0],[77301543,81773556,86051163,89783434,93024252,95965551,98497106,100663296]⟩,⟨2166190,[0,0,0,0,0,0,0,0],[73922469,79467733,83939746,88217353,91949624,95190442,98131741,100663296]⟩,⟨2531555,[0,0,0,0,0,0,0,0],[70672824,76454024,81999288,86471301,90748908,94481179,97721997,100663296]⟩,⟨2941299,[0,0,0,0,0,0,0,0],[67338546,73614123,79395323,84940587,89412600,93690207,97422478,100663296]⟩,⟨3240818,[0,0,0,0,0,0,0,0],[64045034,70579364,76854941,82636141,88181405,92653418,96931025,100663296]⟩]
private def lo3 : List ℕ := [0,0,0,0,0,0,0,0]
private def hi3 : List ℕ := [64045034,70579364,76854941,82636141,88181405,92653418,96931025,100663296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 group3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3 : run state2 group3=state3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 := by
  have legal : fits lo2 hi2 group3=true := by decide +kernel
  have model := run_exact group3 [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 legal good2
  rw [edge3] at model
  exact model

private def group4 : List Step := [⟨3732271,[0,0,0,0,0,0,0,0],[59518474,67777305,74311635,80587212,86368412,91913676,96385689,100663296]⟩,⟨4277607,[0,0,0,0,0,0,0,0],[53492025,63796081,72054912,78589242,84864819,90646019,96191283,100663296]⟩,⟨4472013,[0,0,0,0,0,0,0,0],[46900547,57964038,68268094,76526925,83061255,89336832,95118032,100663296]⟩,⟨5545264,[0,0,0,0,0,0,0,0],[40987234,52445811,63509302,73813358,82072189,88606519,94882096,100663296]⟩,⟨5781200,[0,0,0,0,0,0,0,0],[34488036,46768434,58227011,69290502,79594558,87853389,94387719,100663296]⟩,⟨6275577,[0,0,0,0,0,0,0,0],[27168577,40763613,53044011,64502588,75566079,85870135,94128966,100663296]⟩,⟨6534330,[0,0,0,0,0,0,0,0],[19647063,33702907,47297943,59578341,71036918,82100409,92404465,100663296]⟩,⟨8258831,[0,0,0,0,0,0,0,0],[11367869,27905894,41961738,55556774,67837172,79295749,90359240,100663296]⟩,⟨10304056,[0,0,0,0,0,0,0,0],[3494965,21671925,38209950,52265794,65860830,78141228,89599805,100663296]⟩,⟨11063491,[0,0,0,0,0,0,0,0],[0,14558456,32735416,49273441,63329285,76924321,89204719,100663296]⟩,⟨11458577,[0,0,0,0,0,0,0,0],[0,6082239,26017033,44193993,60732018,74787862,88382898,100663296]⟩,⟨12280398,[0,0,0,0,0,0,0,0],[0,0,18362637,38297431,56474391,73012416,87068260,100663296]⟩]
private def lo4 : List ℕ := [0,0,0,0,0,0,0,0]
private def hi4 : List ℕ := [0,0,18362637,38297431,56474391,73012416,87068260,100663296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 group4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4 : run state3 group4=state4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 := by
  have legal : fits lo3 hi3 group4=true := by decide +kernel
  have model := run_exact group4 [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 legal good3
  rw [edge4] at model
  exact model

private def group5 : List Step := [⟨13595036,[0,0,0,0,0,0,0,0],[0,0,10140530,31957673,51892467,70069427,86607452,100663296]⟩,⟨14055844,[0,0,0,0,0,0,0,0],[0,0,1723122,24196374,46013517,65948311,84125271,100663296]⟩,⟨16538025,[0,0,0,0,0,0,0,0],[0,0,0,18261147,40734399,62551542,82486336,100663296]⟩,⟨18176960,[0,0,0,0,0,0,0,0],[0,0,0,11907526,36438107,58911359,80728502,100663296]⟩,⟨19934794,[0,0,0,0,0,0,0,0],[0,0,0,5863822,31842320,56372901,78846153,100663296]⟩,⟨21817143,[0,0,0,0,0,0,0,0],[0,0,0,954932,27680965,53659463,78190044,100663296]⟩,⟨22473252,[0,0,0,0,0,0,0,0],[0,0,0,0,23428184,50154217,76132715,100663296]⟩,⟨24530581,[0,0,0,0,0,0,0,0],[0,0,0,0,17250220,47958765,74684798,100663296]⟩,⟨25978498,[0,0,0,0,0,0,0,0],[0,0,0,0,6216743,43228718,73937263,100663296]⟩,⟨26726033,[0,0,0,0,0,0,0,0],[0,0,0,0,0,32942776,69954751,100663296]⟩,⟨30708545,[0,0,0,0,0,0,0,0],[0,0,0,0,0,24672355,63651321,100663296]⟩,⟨37011975,[0,0,0,0,0,0,0,0],[0,0,0,0,0,21692976,61684330,100663296]⟩]
private def lo5 : List ℕ := [0,0,0,0,0,0,0,0]
private def hi5 : List ℕ := [0,0,0,0,0,21692976,61684330,100663296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 group5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5 : run state4 group5=state5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 := by
  have legal : fits lo4 hi4 group5=true := by decide +kernel
  have model := run_exact group5 [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 legal good4
  rw [edge5] at model
  exact model

private def group6 : List Step := [⟨38978966,[0,0,0,0,0,0,0,0],[0,0,0,0,0,18596779,60671942,100663296]⟩,⟨39991354,[0,0,0,0,0,0,0,0],[0,0,0,0,0,8573080,58588133,100663296]⟩,⟨42075163,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,50648243,100663296]⟩,⟨50015053,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,46921972,100663296]⟩,⟨53741324,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,40253599,100663296]⟩,⟨60409697,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,38848781,100663296]⟩,⟨61814515,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,35965784,100663296]⟩,⟨64697512,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,31453662,100663296]⟩,⟨69209634,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,25075268,100663296]⟩,⟨75588028,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,20009635,100663296]⟩,⟨80653661,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,14693559,100663296]⟩,⟨85969737,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,11006368,100663296]⟩]
private def lo6 : List ℕ := [0,0,0,0,0,0,0,0]
private def hi6 : List ℕ := [0,0,0,0,0,0,11006368,100663296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : Saved := eval% run state5 group6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6 : run state5 group6=state6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact [85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 := by
  have legal : fits lo5 hi5 group6=true := by decide +kernel
  have model := run_exact group6 [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 legal good5
  rw [edge6] at model
  exact model

private def group7 : List Step := [⟨89656928,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,5254775,100663296]⟩,⟨95408521,[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,100663296]⟩]
private def lo7 : List ℕ := [0,0,0,0,0,0,0,0]
private def hi7 : List ℕ := [0,0,0,0,0,0,0,100663296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state7 : Saved := eval% run state6 group7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7 : run state6 group7=state7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good7 : Exact [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo7 hi7 state7 := by
  have legal : fits lo6 hi6 group7=true := by decide +kernel
  have model := run_exact group7 [85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 legal good6
  rw [edge7] at model
  exact model

abbrev terminal : Window := row (unpack state7) 7
theorem bounds (q : ℕ) (lo : 0≤q) (hi : q<100663296) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 7 [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 7).testBit q :=
  good7 7 (by decide) q lo hi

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
    rw [FourthPaged.dense,List.foldr_cons,← ih]
    rfl

private theorem publicBit_iff (ws : List ℕ) (q : ℕ) :
    publicBit ws q ↔ (lookup (FourthPaged.dense 7 ws) 7).testBit q = true := by
  rw [dense_fold]
  rfl

open Finset FourthWindow
open scoped Classical

private def slice (v offset start width : ℕ) : ℕ :=
  if offset ≤ start then trim (v >>> (start-offset)) width
  else if width < offset-start then 0
  else trim ((trim v width) <<< (offset-start)) width

private theorem sevenWindowSlice_bit (v offset start width q : ℕ) (hq : q < width) :
    (slice v offset start width).testBit q = (v <<< offset).testBit (start+q) := by
  unfold slice
  by_cases before : offset ≤ start
  · simp only [if_pos before,trim_bit _ _ _ hq,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    have reaches : offset ≤ start+q := by omega
    simp [reaches, show q+(start-offset)=start+q-offset by omega]
  · simp only [if_neg before]
    by_cases reach : offset-start ≤ q
    · have within : ¬ width < offset-start := by omega
      have later : offset ≤ start+q := by omega
      simp only [if_neg within,trim_bit _ _ _ hq,Nat.testBit_shiftLeft]
      simp [reach,later,trim_bit _ _ _ (show q-(offset-start)<width by omega),
        show q-(offset-start)=start+q-offset by omega]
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
  rw [sevenWindowSlice_bit _ _ _ _ (mem_range.mp hq)] <;> rfl

private theorem interval (v : Window) (a b : ℕ) (ab : a≤b) (P : ℕ → Prop)
    (point : ∀ q, a≤q → q<b → P q ↔ (expanded v).testBit q=true) :
    ((range b).filter (fun q => a≤q ∧ ¬P q)).card + holesBefore v a = holesBefore v b := by
  classical
  let early := (range a).filter (fun q => (expanded v).testBit q=false)
  let late := (range b).filter (fun q => a≤q ∧ (expanded v).testBit q=false)
  have disj : Disjoint late early := disjoint_left.mpr (by
    intro q x y
    have lo := (mem_filter.mp x).2.1
    have hi := mem_range.mp (mem_filter.mp y).1
    omega)
  have joined : late ∪ early = (range b).filter (fun q => (expanded v).testBit q=false) := by
    apply Finset.ext
    intro q
    simp only [late,early,mem_union,mem_filter,mem_range]
    by_cases no : (expanded v).testBit q=false
    · simp only [no,and_true]
      omega
    · simp [no]
  have agree : ((range b).filter (fun q => a≤q ∧ ¬P q))=late := by
    apply Finset.ext
    intro q
    simp only [late,mem_filter,mem_range]
    by_cases h : q<b
    · by_cases lo : a≤q
      · rw [point q lo h]
        cases (expanded v).testBit q <;> simp [h,lo]
      · simp [lo]
    · simp [h]
  rw [agree]
  exact (card_union_of_disjoint disj).symm.trans (congrArg card joined)


private abbrev win : Window := SevenBand.terminal

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def page0 :
    FourthWinFast.pop 16777216 (slice win.bits win.offset 0 16777216)=2715315 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def page1 :
    FourthWinFast.pop 16777216 (slice win.bits win.offset 16777216 16777216)=209768 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def page2 :
    FourthWinFast.pop 16777216 (slice win.bits win.offset 33554432 16777216)=55304 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def page3 :
    FourthWinFast.pop 16777216 (slice win.bits win.offset 50331648 16777216)=28494 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def page4 :
    FourthWinFast.pop 16777216 (slice win.bits win.offset 67108864 16777216)=12534 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def page5 :
    FourthWinFast.pop 16777216 (slice win.bits win.offset 83886080 16777216)=5682 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem tally : holesBefore win 100663296=holesBefore win 0+3027097 := by

  have p0 : holesBefore win 16777216=holesBefore win 0+2715315 := by
    have eq := extend win 0 16777216 (by decide)
    rw [page0] at eq
    exact eq
  have w0 : holesBefore win 16777216=holesBefore win 0+2715315 := by
    exact p0

  have p1 : holesBefore win 33554432=holesBefore win 16777216+209768 := by
    have eq := extend win 16777216 16777216 (by decide)
    rw [page1] at eq
    exact eq
  have w1 : holesBefore win 33554432=holesBefore win 0+2925083 := by
    exact p1.trans ((congrArg (·+209768) w0).trans (Nat.add_assoc _ _ _))

  have p2 : holesBefore win 50331648=holesBefore win 33554432+55304 := by
    have eq := extend win 33554432 16777216 (by decide)
    rw [page2] at eq
    exact eq
  have w2 : holesBefore win 50331648=holesBefore win 0+2980387 := by
    exact p2.trans ((congrArg (·+55304) w1).trans (Nat.add_assoc _ _ _))

  have p3 : holesBefore win 67108864=holesBefore win 50331648+28494 := by
    have eq := extend win 50331648 16777216 (by decide)
    rw [page3] at eq
    exact eq
  have w3 : holesBefore win 67108864=holesBefore win 0+3008881 := by
    exact p3.trans ((congrArg (·+28494) w2).trans (Nat.add_assoc _ _ _))

  have p4 : holesBefore win 83886080=holesBefore win 67108864+12534 := by
    have eq := extend win 67108864 16777216 (by decide)
    rw [page4] at eq
    exact eq
  have w4 : holesBefore win 83886080=holesBefore win 0+3021415 := by
    exact p4.trans ((congrArg (·+12534) w3).trans (Nat.add_assoc _ _ _))

  have p5 : holesBefore win 100663296=holesBefore win 83886080+5682 := by
    have eq := extend win 83886080 16777216 (by decide)
    rw [page5] at eq
    exact eq
  have w5 : holesBefore win 100663296=holesBefore win 0+3027097 := by
    exact p5.trans ((congrArg (·+5682) w4).trans (Nat.add_assoc _ _ _))

  exact w5


private theorem correct (q : ℕ) (lo : 0≤q) (hi : q<100663296) :
    publicBit [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q ↔ (expanded win).testBit q=true :=
  calc
    _ ↔ (lookup (FourthPaged.dense 7 [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 7).testBit q = true := publicBit_iff _ _
    _ ↔ _ := ⟨fun h => (SevenBand.bounds q lo hi).trans h,
      fun h => (SevenBand.bounds q lo hi).symm.trans h⟩

theorem count : ((range 100663296).filter (fun q => ¬ publicBit [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q)).card = 3027097 := by
  have eq := interval win 0 100663296 (by decide) (publicBit [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) correct
  exact Nat.add_right_cancel (eq.trans (tally.trans (Nat.add_comm _ _)))

end Pilot
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := Pilot.count
