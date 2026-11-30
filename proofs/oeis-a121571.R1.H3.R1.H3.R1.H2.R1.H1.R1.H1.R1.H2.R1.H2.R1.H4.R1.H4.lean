import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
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

namespace FourthQuotientCount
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


end FourthQuotientCount

namespace Balanced
open FourthQuotientCount
def reverseRows (c : ℕ) (rows : List ℕ) := (List.range (c+1)).map (fun j => lookup rows (c-j))

def runRows (w : ℕ → ℕ) (c d : ℕ) (seed : List ℕ) (ids : List ℕ) :=
  (ids.map w).foldr (FourthQuotientCount.advance c d) seed

theorem runRows_cons (w : ℕ → ℕ) (c d : ℕ) (seed : List ℕ) (i : ℕ) (xs : List ℕ) :
    runRows w c d seed (i::xs)=FourthQuotientCount.advance c d (w i) (runRows w c d seed xs) := rfl
end Balanced

namespace BalancedWindows
open FourthWindow
def reverseTable (c : ℕ) (table : List Window) := (List.range (c+1)).map fun i => row table (c-i)
def reverseLimits (c : ℕ) (bounds : List ℕ) := (List.range (c+1)).map fun i => limit bounds (c-i)
end BalancedWindows

namespace FourthWindowCheckpoint
open FourthWindow
def reverseSaved (c : ℕ) (s : Saved) : Saved :=
  pack (BalancedWindows.reverseTable c (unpack s))
end FourthWindowCheckpoint

namespace R81Clip
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint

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
  forceWindows ((List.range 9).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤8) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<9 by omega),Option.map_some,Option.getD_some]

abbrev cap : ℕ := 293601279

def Corr (s : Saved) (dense lo hi : List ℕ) : Prop :=
  ∀ k q, k ≤ 8 → q ≤ cap → limit lo k ≤ q → q < limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup dense k).testBit q

def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 9).all fun k => decide (
    (limit t.lo k < limit t.hi k →
        limit lo k ≤ limit t.lo k ∧ limit t.hi k ≤ limit hi k) ∧
    (k < 8 → limit t.lo (k+1) < limit t.hi (k+1) →
        t.weight < limit t.hi (k+1) →
        limit lo k ≤ limit t.lo (k+1) - t.weight ∧
        limit t.hi (k+1) - t.weight ≤ limit hi k))

theorem one (s : Saved) (dense lo hi : List ℕ) (t : Step)
    (legal : fitsOne lo hi t = true) (prior : Corr s dense lo hi) :
    Corr (runOne s t) (FourthQuotientCount.advance 8 cap t.weight dense) t.lo t.hi := by
  intro k q hk hq lower upper
  have demand (i : ℕ) (bound : i ≤ 8) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have bounds := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have old := prior k q hk hq (bounds.1.trans lower) (lt_of_lt_of_le upper bounds.2)
  have ix : k < 9 := by omega
  rw [at_row _ _ _ hk]
  simp only [FourthQuotientCount.advance,lookup,List.getElem?_map,List.getElem?_range ix,
    Option.map_some,Option.getD_some]
  cases k with
  | zero => rw [next,clip_bit _ lower upper]; exact old
  | succ j =>
    rw [next,expand_union,Nat.testBit_lor,clip_bit _ lower upper,clip_bit _ lower upper,expand_shift]
    by_cases fits : t.weight ≤ cap
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Nat.testBit_shiftLeft,old]
      by_cases reaches : t.weight ≤ q
      · have jr : j ≤ 8 := by omega
        have prev := (demand j jr).2 (by omega) (lt_of_le_of_lt lower upper) (by omega)
        have prevLo : limit lo j ≤ q-t.weight := prev.1.trans (Nat.sub_le_sub_right lower _)
        have prevHi : q-t.weight < limit hi j := lt_of_lt_of_le (by omega) prev.2
        have smaller := prior j (q-t.weight) jr (by omega) prevLo prevHi
        rw [FourthQuotientCount.trim_bit _ _ _ (show q-t.weight ≤ cap-t.weight by omega),smaller]
      · simp [reaches]
    · simp [newCell,fits,Nat.testBit_shiftLeft,show ¬ t.weight ≤ q by omega,old]

def legal : List ℕ → List ℕ → List Step → Bool
  | _, _, [] => true
  | lo, hi, t::ts => fitsOne lo hi t && legal t.lo t.hi ts

def lastLo (lo : List ℕ) : List Step → List ℕ
  | [] => lo
  | t::ts => lastLo t.lo ts

def lastHi (hi : List ℕ) : List Step → List ℕ
  | [] => hi
  | t::ts => lastHi t.hi ts

theorem append_dense (cost : ℕ → ℕ) (old newer : List ℕ) (dense : List ℕ) :
    Balanced.runRows cost 8 cap dense (newer ++ old) =
      Balanced.runRows cost 8 cap (Balanced.runRows cost 8 cap dense old) newer := by
  induction newer with
  | nil => rfl
  | cons i more ih => simp only [List.cons_append, Balanced.runRows_cons, ih]

theorem check_run (cost : ℕ → ℕ) (ids : List ℕ) (steps : List Step)
    (s : Saved) (dense lo hi : List ℕ)
    (weights : ids.map cost = steps.map Step.weight)
    (valid : legal lo hi steps=true) (prior : Corr s dense lo hi) :
    Corr (run s steps) (Balanced.runRows cost 8 cap dense ids.reverse)
      (lastLo lo steps) (lastHi hi steps) := by
  induction steps generalizing ids s dense lo hi with
  | nil =>
    cases ids with
    | nil => exact prior
    | cons i is => simp at weights
  | cons t ts ih =>
    cases ids with
    | nil => simp at weights
    | cons i is =>
      have pair := List.cons.inj (show cost i :: is.map cost=t.weight :: ts.map Step.weight from weights)
      have ok := Bool.and_eq_true_iff.mp valid
      have start := one s dense lo hi t ok.1 prior
      have single : Balanced.runRows cost 8 cap dense [i] =
          FourthQuotientCount.advance 8 cap (cost i) dense := rfl
      rw [List.reverse_cons,append_dense,single,pair.1]
      exact ih is (runOne s t) _ t.lo t.hi pair.2 ok.2 start

theorem start (lo hi : List ℕ) : Corr seed [1] lo hi := by
  intro k q _ _ _ _
  cases k with
  | zero => simp [seed,row,unpack,expanded,lookup]
  | succ k => simp [seed,row,unpack,expanded,empty,lookup]

theorem flip (s : Saved) (dense lo hi : List ℕ) (prior : Corr s dense
    (BalancedWindows.reverseLimits 8 lo) (BalancedWindows.reverseLimits 8 hi)) :
    Corr (reverseSaved 8 s) (Balanced.reverseRows 8 dense) lo hi := by
  intro k q hk hq lower upper
  have ix : k<9 := by omega
  have rk : 8-k<9 := by omega
  have again : 8-(8-k)=k := by omega
  have reverse_limit (xs : List ℕ) : limit (BalancedWindows.reverseLimits 8 xs) (8-k)=limit xs k := by
    simp [limit,BalancedWindows.reverseLimits,List.getElem?_range rk,again]
  have hit := prior (8-k) q (by omega) hq
    (by rw [reverse_limit]; exact lower) (by rw [reverse_limit]; exact upper)
  rw [reverseSaved, unpack_pack]
  simpa [BalancedWindows.reverseTable,Balanced.reverseRows,row,lookup,List.getElem?_range ix] using hit

end R81Clip

namespace R81Clip
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint
open scoped Classical


private def around (load : ℕ → Window) (t : Step) : ℕ → Window
  | 0 => clip (load 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (load (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (load i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def rankAfter (s : Saved) : List Step → ℕ → Window
  | [], k => row (unpack s) k
  | t::ts, k => around (fun i => rankAfter s ts i) t k

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤8) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤8 := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤8) :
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

private theorem transfer_rows {s t : Saved} {dense lo hi : List ℕ}
    (same : ∀ k≤8, row (unpack s) k = row (unpack t) k)
    (corr : Corr t dense lo hi) : Corr s dense lo hi := by
  intro k q hk hq lower upper
  rw [same k hk]
  exact corr k q hk hq lower upper

private def initialLo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def initialHi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private theorem initialGood : Corr seed [1] initialLo initialHi := start _ _

private def low1Steps : List Step := [⟨53741314,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53741263,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53741205,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53740976,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53740781,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53740158,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53738377,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53737476,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53733515,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low1Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def low1Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low1Dense : List ℕ := Balanced.runRows id 8 cap [1] [53733515,53737476,53738377,53740158,53740781,53740976,53741205,53741263,53741314]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low1State : Saved := eval% run seed low1Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low1Edge : run seed low1Steps = low1State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low1Good : Corr low1State low1Dense low1Lo low1Hi := by
  have weights : ([53741314,53741263,53741205,53740976,53740781,53740158,53738377,53737476,53733515] : List ℕ).map id = low1Steps.map Step.weight := by decide +kernel
  have demand : legal initialLo initialHi low1Steps = true := by decide +kernel
  have h := check_run id [53741314,53741263,53741205,53740976,53740781,53740158,53738377,53737476,53733515] low1Steps seed [1] initialLo initialHi weights demand initialGood
  rw [low1Edge] at h
  exact h

private def low2Steps : List Step := [⟨53729550,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53727079,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53720992,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53708447,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53690835,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53683633,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53657361,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53635442,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53622998,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low2Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def low2Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low2Dense : List ℕ := Balanced.runRows id 8 cap low1Dense [53622998,53635442,53657361,53683633,53690835,53708447,53720992,53727079,53729550]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low2State : Saved := eval% run low1State low2Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low2Edge : run low1State low2Steps = low2State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low2Good : Corr low2State low2Dense low2Lo low2Hi := by
  have weights : ([53729550,53727079,53720992,53708447,53690835,53683633,53657361,53635442,53622998] : List ℕ).map id = low2Steps.map Step.weight := by decide +kernel
  have demand : legal low1Lo low1Hi low2Steps = true := by decide +kernel
  have h := check_run id [53729550,53727079,53720992,53708447,53690835,53683633,53657361,53635442,53622998] low2Steps low1State low1Dense low1Lo low1Hi weights demand low1Good
  rw [low2Edge] at h
  exact h

private def low3Steps : List Step := [⟨53579032,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53543581,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53479898,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53372452,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53307739,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53272362,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53195159,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53153165,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨53061960,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low3Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def low3Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low3Dense : List ℕ := Balanced.runRows id 8 cap low2Dense [53061960,53153165,53195159,53272362,53307739,53372452,53479898,53543581,53579032]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low3State : Saved := eval% run low2State low3Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low3Edge : run low2State low3Steps = low3State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low3Good : Corr low3State low3Dense low3Lo low3Hi := by
  have weights : ([53579032,53543581,53479898,53372452,53307739,53272362,53195159,53153165,53061960] : List ℕ).map id = low3Steps.map Step.weight := by decide +kernel
  have demand : legal low2Lo low2Hi low3Steps = true := by decide +kernel
  have h := check_run id [53579032,53543581,53479898,53372452,53307739,53272362,53195159,53153165,53061960] low3Steps low2State low2Dense low2Lo low2Hi weights demand low2Good
  rw [low3Edge] at h
  exact h

private def low4Steps : List Step := [⟨52657388,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨52514241,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨52273510,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨52185903,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨51687639,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨51575134,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨51209769,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨50800025,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨50500506,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low4Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def low4Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low4Dense : List ℕ := Balanced.runRows id 8 cap low3Dense [50500506,50800025,51209769,51575134,51687639,52185903,52273510,52514241,52657388]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low4State : Saved := eval% run low3State low4Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low4Edge : run low3State low4Steps = low4State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low4Good : Corr low4State low4Dense low4Lo low4Hi := by
  have weights : ([52657388,52514241,52273510,52185903,51687639,51575134,51209769,50800025,50500506] : List ℕ).map id = low4Steps.map Step.weight := by decide +kernel
  have demand : legal low3Lo low3Hi low4Steps = true := by decide +kernel
  have h := check_run id [52657388,52514241,52273510,52185903,51687639,51575134,51209769,50800025,50500506] low4Steps low3State low3Dense low3Lo low3Hi weights demand low3Good
  rw [low4Edge] at h
  exact h

private def low5Steps : List Step := [⟨50009053,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨49463717,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨49269311,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨48196060,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨47960124,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨47465747,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨47206994,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨45482493,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨43437268,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low5Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def low5Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low5Dense : List ℕ := Balanced.runRows id 8 cap low4Dense [43437268,45482493,47206994,47465747,47960124,48196060,49269311,49463717,50009053]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low5State : Saved := eval% run low4State low5Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low5Edge : run low4State low5Steps = low5State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low5Good : Corr low5State low5Dense low5Lo low5Hi := by
  have weights : ([50009053,49463717,49269311,48196060,47960124,47465747,47206994,45482493,43437268] : List ℕ).map id = low5Steps.map Step.weight := by decide +kernel
  have demand : legal low4Lo low4Hi low5Steps = true := by decide +kernel
  have h := check_run id [50009053,49463717,49269311,48196060,47960124,47465747,47206994,45482493,43437268] low5Steps low4State low4Dense low4Lo low4Hi weights demand low4Good
  rw [low5Edge] at h
  exact h

private def low6Steps : List Step := [⟨42677833,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨42282747,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨41460926,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨40146288,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨39685480,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨37203299,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨35564364,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨33806530,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨31924181,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low6Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def low6Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low6Dense : List ℕ := Balanced.runRows id 8 cap low5Dense [31924181,33806530,35564364,37203299,39685480,40146288,41460926,42282747,42677833]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low6State : Saved := eval% run low5State low6Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low6Edge : run low5State low6Steps = low6State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low6Good : Corr low6State low6Dense low6Lo low6Hi := by
  have weights : ([42677833,42282747,41460926,40146288,39685480,37203299,35564364,33806530,31924181] : List ℕ).map id = low6Steps.map Step.weight := by decide +kernel
  have demand : legal low5Lo low5Hi low6Steps = true := by decide +kernel
  have h := check_run id [42677833,42282747,41460926,40146288,39685480,37203299,35564364,33806530,31924181] low6Steps low5State low5Dense low5Lo low5Hi weights demand low5Good
  rw [low6Edge] at h
  exact h

private def low7Steps : List Step := [⟨31268072,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨29210743,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨27762826,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨27015291,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨23032779,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low7Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def low7Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low7Dense : List ℕ := Balanced.runRows id 8 cap low6Dense [23032779,27015291,27762826,29210743,31268072]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell0 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell0Edge : rankPair (rankAfter low6State low7Steps.reverse 0)=low7Cell0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell1 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell1Edge : rankPair (rankAfter low6State low7Steps.reverse 1)=low7Cell1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell2 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell2Edge : rankPair (rankAfter low6State low7Steps.reverse 2)=low7Cell2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell3 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell3Edge : rankPair (rankAfter low6State low7Steps.reverse 3)=low7Cell3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell4 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell4Edge : rankPair (rankAfter low6State low7Steps.reverse 4)=low7Cell4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell5 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell5Edge : rankPair (rankAfter low6State low7Steps.reverse 5)=low7Cell5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell6 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell6Edge : rankPair (rankAfter low6State low7Steps.reverse 6)=low7Cell6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell7 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell7Edge : rankPair (rankAfter low6State low7Steps.reverse 7)=low7Cell7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell8 : ℕ × ℕ := eval% rankPair (rankAfter low6State low7Steps.reverse 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low7Cell8Edge : rankPair (rankAfter low6State low7Steps.reverse 8)=low7Cell8 := by decide +kernel
private def low7State : Saved := [low7Cell0,low7Cell1,low7Cell2,low7Cell3,low7Cell4,low7Cell5,low7Cell6,low7Cell7,low7Cell8]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low7Rows (k : ℕ) (hk : k≤8) :
    row (unpack low7State) k = row (unpack (run low6State low7Steps)) k := by
  have point : row (unpack low7State) k = rankAfter low6State low7Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low7Cell0.1,low7Cell0.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell0Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell1.1,low7Cell1.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell1Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell2.1,low7Cell2.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell2Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell3.1,low7Cell3.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell3Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell4.1,low7Cell4.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell4Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell5.1,low7Cell5.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell5Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell6.1,low7Cell6.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell6Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell7.1,low7Cell7.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell7Edge.symm).trans
        (unpack_pair _)
    · change (⟨low7Cell8.1,low7Cell8.2⟩ : Window) =
        rankAfter low6State low7Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low7Cell8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low6State low7Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low7Good : Corr low7State low7Dense low7Lo low7Hi := by
  have weights : ([31268072,29210743,27762826,27015291,23032779] : List ℕ).map id = low7Steps.map Step.weight := by decide +kernel
  have demand : legal low6Lo low6Hi low7Steps = true := by decide +kernel
  have h := check_run id [31268072,29210743,27762826,27015291,23032779] low7Steps low6State low6Dense low6Lo low6Hi weights demand low6Good
  exact transfer_rows low7Rows h

private def low8Steps : List Step := [⟨16729349,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨14762358,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨13749970,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨11666161,[0,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩,⟨3726271,[27211855,0,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low8Lo : List ℕ := [27211855,0,0,0,0,0,0,0,0]
private def low8Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low8Dense : List ℕ := Balanced.runRows id 8 cap low7Dense [3726271,11666161,13749970,14762358,16729349]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell0 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell0Edge : rankPair (rankAfter low7State low8Steps.reverse 0)=low8Cell0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell1 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell1Edge : rankPair (rankAfter low7State low8Steps.reverse 1)=low8Cell1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell2 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell2Edge : rankPair (rankAfter low7State low8Steps.reverse 2)=low8Cell2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell3 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell3Edge : rankPair (rankAfter low7State low8Steps.reverse 3)=low8Cell3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell4 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell4Edge : rankPair (rankAfter low7State low8Steps.reverse 4)=low8Cell4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell5 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell5Edge : rankPair (rankAfter low7State low8Steps.reverse 5)=low8Cell5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell6 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell6Edge : rankPair (rankAfter low7State low8Steps.reverse 6)=low8Cell6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell7 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell7Edge : rankPair (rankAfter low7State low8Steps.reverse 7)=low8Cell7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell8 : ℕ × ℕ := eval% rankPair (rankAfter low7State low8Steps.reverse 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low8Cell8Edge : rankPair (rankAfter low7State low8Steps.reverse 8)=low8Cell8 := by decide +kernel
private def low8State : Saved := [low8Cell0,low8Cell1,low8Cell2,low8Cell3,low8Cell4,low8Cell5,low8Cell6,low8Cell7,low8Cell8]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low8Rows (k : ℕ) (hk : k≤8) :
    row (unpack low8State) k = row (unpack (run low7State low8Steps)) k := by
  have point : row (unpack low8State) k = rankAfter low7State low8Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low8Cell0.1,low8Cell0.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell0Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell1.1,low8Cell1.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell1Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell2.1,low8Cell2.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell2Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell3.1,low8Cell3.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell3Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell4.1,low8Cell4.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell4Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell5.1,low8Cell5.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell5Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell6.1,low8Cell6.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell6Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell7.1,low8Cell7.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell7Edge.symm).trans
        (unpack_pair _)
    · change (⟨low8Cell8.1,low8Cell8.2⟩ : Window) =
        rankAfter low7State low8Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low8Cell8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low7State low8Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low8Good : Corr low8State low8Dense low8Lo low8Hi := by
  have weights : ([16729349,14762358,13749970,11666161,3726271] : List ℕ).map id = low8Steps.map Step.weight := by decide +kernel
  have demand : legal low7Lo low7Hi low8Steps = true := by decide +kernel
  have h := check_run id [16729349,14762358,13749970,11666161,3726271] low8Steps low7State low7Dense low7Lo low7Hi weights demand low7Good
  exact transfer_rows low8Rows h

private def low9Steps : List Step := [⟨0,[285212672,27211855,0,0,0,0,0,0,0],[293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]⟩]
private def low9Lo : List ℕ := [285212672,27211855,0,0,0,0,0,0,0]
private def low9Hi : List ℕ := [293601280,286932907,278859716,267903528,252435218,230588514,203676177,171447764,135532160]
private def low9Dense : List ℕ := Balanced.runRows id 8 cap low8Dense [0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell0 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell0Edge : rankPair (rankAfter low8State low9Steps.reverse 0)=low9Cell0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell1 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell1Edge : rankPair (rankAfter low8State low9Steps.reverse 1)=low9Cell1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell2 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell2Edge : rankPair (rankAfter low8State low9Steps.reverse 2)=low9Cell2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell3 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell3Edge : rankPair (rankAfter low8State low9Steps.reverse 3)=low9Cell3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell4 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell4Edge : rankPair (rankAfter low8State low9Steps.reverse 4)=low9Cell4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell5 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell5Edge : rankPair (rankAfter low8State low9Steps.reverse 5)=low9Cell5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell6 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell6Edge : rankPair (rankAfter low8State low9Steps.reverse 6)=low9Cell6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell7 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell7Edge : rankPair (rankAfter low8State low9Steps.reverse 7)=low9Cell7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell8 : ℕ × ℕ := eval% rankPair (rankAfter low8State low9Steps.reverse 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def low9Cell8Edge : rankPair (rankAfter low8State low9Steps.reverse 8)=low9Cell8 := by decide +kernel
private def low9State : Saved := [low9Cell0,low9Cell1,low9Cell2,low9Cell3,low9Cell4,low9Cell5,low9Cell6,low9Cell7,low9Cell8]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low9Rows (k : ℕ) (hk : k≤8) :
    row (unpack low9State) k = row (unpack (run low8State low9Steps)) k := by
  have point : row (unpack low9State) k = rankAfter low8State low9Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low9Cell0.1,low9Cell0.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell0Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell1.1,low9Cell1.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell1Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell2.1,low9Cell2.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell2Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell3.1,low9Cell3.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell3Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell4.1,low9Cell4.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell4Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell5.1,low9Cell5.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell5Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell6.1,low9Cell6.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell6Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell7.1,low9Cell7.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell7Edge.symm).trans
        (unpack_pair _)
    · change (⟨low9Cell8.1,low9Cell8.2⟩ : Window) =
        rankAfter low8State low9Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low9Cell8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low8State low9Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem low9Good : Corr low9State low9Dense low9Lo low9Hi := by
  have weights : ([0] : List ℕ).map id = low9Steps.map Step.weight := by decide +kernel
  have demand : legal low8Lo low8Hi low9Steps = true := by decide +kernel
  have h := check_run id [0] low9Steps low8State low8Dense low8Lo low8Hi weights demand low8Good
  exact transfer_rows low9Rows h

private def pivotLo : List ℕ := [0,0,0,0,0,0,0,27211855,285212672]
private def pivotHi : List ℕ := [135532160,171447764,203676177,230588514,252435218,267903528,278859716,286932907,293601280]
private def pivotState : Saved := reverseSaved 8 low9State
private def pivotDense : List ℕ := Balanced.reverseRows 8 low9Dense
private theorem pivotGood : Corr pivotState pivotDense pivotLo pivotHi := flip _ _ _ _ low9Good

private def high1Steps : List Step := [⟨6668373,[0,0,0,0,0,0,0,27211855,285212672],[100533336,142200533,178116137,210344550,237256887,259103591,274571901,285528089,293601280]⟩,⟨8073191,[0,0,0,0,0,0,0,27211855,285212672],[58845364,108606527,150273724,186189328,218417741,245330078,267176782,282645092,293601280]⟩,⟨10956188,[0,0,0,0,0,0,0,27211855,285212672],[15805536,69801552,119562715,161229912,197145516,229373929,256286266,278132970,293601280]⟩,⟨15468310,[0,0,0,0,0,0,0,27211855,285212672],[0,31273846,85269862,135031025,176698222,212613826,244842239,271754576,293601280]⟩,⟨21846704,[0,0,0,0,0,0,0,27211855,285212672],[0,0,53120550,107116566,156877729,198544926,234460530,266688943,293601280]⟩]
private def high1Lo : List ℕ := [0,0,0,0,0,0,0,27211855,285212672]
private def high1Hi : List ℕ := [0,0,53120550,107116566,156877729,198544926,234460530,266688943,293601280]
private def high1Dense : List ℕ := Balanced.runRows id 8 cap pivotDense [21846704,15468310,10956188,8073191,6668373]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell0 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell0Edge : rankPair (rankAfter pivotState high1Steps.reverse 0)=high1Cell0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell1 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell1Edge : rankPair (rankAfter pivotState high1Steps.reverse 1)=high1Cell1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell2 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell2Edge : rankPair (rankAfter pivotState high1Steps.reverse 2)=high1Cell2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell3 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell3Edge : rankPair (rankAfter pivotState high1Steps.reverse 3)=high1Cell3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell4 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell4Edge : rankPair (rankAfter pivotState high1Steps.reverse 4)=high1Cell4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell5 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell5Edge : rankPair (rankAfter pivotState high1Steps.reverse 5)=high1Cell5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell6 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell6Edge : rankPair (rankAfter pivotState high1Steps.reverse 6)=high1Cell6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell7 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell7Edge : rankPair (rankAfter pivotState high1Steps.reverse 7)=high1Cell7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell8 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high1Steps.reverse 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high1Cell8Edge : rankPair (rankAfter pivotState high1Steps.reverse 8)=high1Cell8 := by decide +kernel
private def high1State : Saved := [high1Cell0,high1Cell1,high1Cell2,high1Cell3,high1Cell4,high1Cell5,high1Cell6,high1Cell7,high1Cell8]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high1Rows (k : ℕ) (hk : k≤8) :
    row (unpack high1State) k = row (unpack (run pivotState high1Steps)) k := by
  have point : row (unpack high1State) k = rankAfter pivotState high1Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨high1Cell0.1,high1Cell0.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell0Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell1.1,high1Cell1.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell1Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell2.1,high1Cell2.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell2Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell3.1,high1Cell3.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell3Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell4.1,high1Cell4.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell4Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell5.1,high1Cell5.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell5Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell6.1,high1Cell6.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell6Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell7.1,high1Cell7.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell7Edge.symm).trans
        (unpack_pair _)
    · change (⟨high1Cell8.1,high1Cell8.2⟩ : Window) =
        rankAfter pivotState high1Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high1Cell8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match pivotState high1Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high1Good : Corr high1State high1Dense high1Lo high1Hi := by
  have weights : ([6668373,8073191,10956188,15468310,21846704] : List ℕ).map id = high1Steps.map Step.weight := by decide +kernel
  have demand : legal pivotLo pivotHi high1Steps = true := by decide +kernel
  have h := check_run id [6668373,8073191,10956188,15468310,21846704] high1Steps pivotState pivotDense pivotLo pivotHi weights demand pivotGood
  exact transfer_rows high1Rows h

private def high2Steps : List Step := [⟨26912337,[0,0,0,0,0,0,0,27211855,285212672],[0,0,17178657,80032887,134028903,183790066,225457263,261372867,293601280]⟩,⟨32228413,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,49407070,112261300,166257316,216018479,257685676,293601280]⟩,⟨35915604,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,10640395,85322674,148176904,202172920,251934083,293601280]⟩,⟨41667197,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,52307592,126989871,189844101,243840117,293601280]⟩,⟨49761163,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,24916862,102068755,176751034,239605264,293601280]⟩]
private def high2Lo : List ℕ := [0,0,0,0,0,0,0,27211855,285212672]
private def high2Hi : List ℕ := [0,0,0,0,24916862,102068755,176751034,239605264,293601280]
private def high2Dense : List ℕ := Balanced.runRows id 8 cap high1Dense [49761163,41667197,35915604,32228413,26912337]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell0 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell0Edge : rankPair (rankAfter high1State high2Steps.reverse 0)=high2Cell0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell1 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell1Edge : rankPair (rankAfter high1State high2Steps.reverse 1)=high2Cell1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell2 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell2Edge : rankPair (rankAfter high1State high2Steps.reverse 2)=high2Cell2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell3 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell3Edge : rankPair (rankAfter high1State high2Steps.reverse 3)=high2Cell3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell4 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell4Edge : rankPair (rankAfter high1State high2Steps.reverse 4)=high2Cell4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell5 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell5Edge : rankPair (rankAfter high1State high2Steps.reverse 5)=high2Cell5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell6 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell6Edge : rankPair (rankAfter high1State high2Steps.reverse 6)=high2Cell6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell7 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell7Edge : rankPair (rankAfter high1State high2Steps.reverse 7)=high2Cell7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell8 : ℕ × ℕ := eval% rankPair (rankAfter high1State high2Steps.reverse 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high2Cell8Edge : rankPair (rankAfter high1State high2Steps.reverse 8)=high2Cell8 := by decide +kernel
private def high2State : Saved := [high2Cell0,high2Cell1,high2Cell2,high2Cell3,high2Cell4,high2Cell5,high2Cell6,high2Cell7,high2Cell8]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high2Rows (k : ℕ) (hk : k≤8) :
    row (unpack high2State) k = row (unpack (run high1State high2Steps)) k := by
  have point : row (unpack high2State) k = rankAfter high1State high2Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨high2Cell0.1,high2Cell0.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell0Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell1.1,high2Cell1.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell1Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell2.1,high2Cell2.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell2Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell3.1,high2Cell3.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell3Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell4.1,high2Cell4.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell4Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell5.1,high2Cell5.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell5Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell6.1,high2Cell6.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell6Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell7.1,high2Cell7.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell7Edge.symm).trans
        (unpack_pair _)
    · change (⟨high2Cell8.1,high2Cell8.2⟩ : Window) =
        rankAfter high1State high2Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high2Cell8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match high1State high2Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high2Good : Corr high2State high2Dense high2Lo high2Hi := by
  have weights : ([26912337,32228413,35915604,41667197,49761163] : List ℕ).map id = high2Steps.map Step.weight := by decide +kernel
  have demand : legal high1Lo high1Hi high2Steps = true := by decide +kernel
  have h := check_run id [26912337,32228413,35915604,41667197,49761163] high2Steps high1State high1Dense high1Lo high1Hi weights demand high1Good
  exact transfer_rows high2Rows h

private def high3Steps : List Step := [⟨53996016,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,78912878,156064771,230747050,293601280]⟩,⟨62854230,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,51728644,141767108,218919001,293601280]⟩,⟨74682279,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,33685059,126410923,216449387,293601280]⟩,⟨77151893,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,9822510,110836952,203562816,293601280]⟩,⟨90038464,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,99860974,200875416,293601280]⟩]
private def high3Lo : List ℕ := [0,0,0,0,0,0,0,27211855,285212672]
private def high3Hi : List ℕ := [0,0,0,0,0,0,99860974,200875416,293601280]
private def high3Dense : List ℕ := Balanced.runRows id 8 cap high2Dense [90038464,77151893,74682279,62854230,53996016]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell0 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell0Edge : rankPair (rankAfter high2State high3Steps.reverse 0)=high3Cell0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell1 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell1Edge : rankPair (rankAfter high2State high3Steps.reverse 1)=high3Cell1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell2 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell2Edge : rankPair (rankAfter high2State high3Steps.reverse 2)=high3Cell2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell3 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell3Edge : rankPair (rankAfter high2State high3Steps.reverse 3)=high3Cell3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell4 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell4Edge : rankPair (rankAfter high2State high3Steps.reverse 4)=high3Cell4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell5 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell5Edge : rankPair (rankAfter high2State high3Steps.reverse 5)=high3Cell5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell6 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell6Edge : rankPair (rankAfter high2State high3Steps.reverse 6)=high3Cell6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell7 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell7Edge : rankPair (rankAfter high2State high3Steps.reverse 7)=high3Cell7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell8 : ℕ × ℕ := eval% rankPair (rankAfter high2State high3Steps.reverse 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high3Cell8Edge : rankPair (rankAfter high2State high3Steps.reverse 8)=high3Cell8 := by decide +kernel
private def high3State : Saved := [high3Cell0,high3Cell1,high3Cell2,high3Cell3,high3Cell4,high3Cell5,high3Cell6,high3Cell7,high3Cell8]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high3Rows (k : ℕ) (hk : k≤8) :
    row (unpack high3State) k = row (unpack (run high2State high3Steps)) k := by
  have point : row (unpack high3State) k = rankAfter high2State high3Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨high3Cell0.1,high3Cell0.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell0Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell1.1,high3Cell1.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell1Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell2.1,high3Cell2.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell2Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell3.1,high3Cell3.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell3Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell4.1,high3Cell4.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell4Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell5.1,high3Cell5.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell5Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell6.1,high3Cell6.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell6Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell7.1,high3Cell7.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell7Edge.symm).trans
        (unpack_pair _)
    · change (⟨high3Cell8.1,high3Cell8.2⟩ : Window) =
        rankAfter high2State high3Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high3Cell8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match high2State high3Steps k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high3Good : Corr high3State high3Dense high3Lo high3Hi := by
  have weights : ([53996016,62854230,74682279,77151893,90038464] : List ℕ).map id = high3Steps.map Step.weight := by decide +kernel
  have demand : legal high2Lo high2Hi high3Steps = true := by decide +kernel
  have h := check_run id [53996016,62854230,74682279,77151893,90038464] high3Steps high2State high2Dense high2Lo high2Hi weights demand high2Good
  exact transfer_rows high3Rows h

private def high4Steps : List Step := [⟨92725864,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,85854537,192586838,293601280]⟩,⟨101014442,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,71264623,186868979,293601280]⟩,⟨106732301,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,49996978,177996924,293601280]⟩,⟨115604356,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,31154427,165601334,293601280]⟩,⟨127999946,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,21420413,159154373,293601280]⟩,⟨134446907,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,11430261,155867320,293601280]⟩,⟨137733960,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,149164221,293601280]⟩,⟨144437059,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,127996052,293601280]⟩,⟨165605228,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,112971210,293601280]⟩]
private def high4Lo : List ℕ := [0,0,0,0,0,0,0,27211855,285212672]
private def high4Hi : List ℕ := [0,0,0,0,0,0,0,112971210,293601280]
private def high4Dense : List ℕ := Balanced.runRows id 8 cap high3Dense [165605228,144437059,137733960,134446907,127999946,115604356,106732301,101014442,92725864]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high4State : Saved := eval% run high3State high4Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high4Edge : run high3State high4Steps = high4State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high4Good : Corr high4State high4Dense high4Lo high4Hi := by
  have weights : ([92725864,101014442,106732301,115604356,127999946,134446907,137733960,144437059,165605228] : List ℕ).map id = high4Steps.map Step.weight := by decide +kernel
  have demand : legal high3Lo high3Hi high4Steps = true := by decide +kernel
  have h := check_run id [92725864,101014442,106732301,115604356,127999946,134446907,137733960,144437059,165605228] high4Steps high3State high3Dense high3Lo high3Hi weights demand high3Good
  rw [high4Edge] at h
  exact h

private def high5Steps : List Step := [⟨180630070,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,105175735,293601280]⟩,⟨188425545,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,89003029,293601280]⟩,⟨204598251,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,80619462,293601280]⟩,⟨212981818,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,67663585,293601280]⟩,⟨225937695,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,40341702,293601280]⟩,⟨253259578,[0,0,0,0,0,0,0,27211855,285212672],[0,0,0,0,0,0,0,35600463,293601280]⟩,⟨258000817,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨303184375,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨319283783,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩]
private def high5Lo : List ℕ := [0,0,0,0,0,0,0,0,285212672]
private def high5Hi : List ℕ := [0,0,0,0,0,0,0,0,293601280]
private def high5Dense : List ℕ := Balanced.runRows id 8 cap high4Dense [319283783,303184375,258000817,253259578,225937695,212981818,204598251,188425545,180630070]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high5State : Saved := eval% run high4State high5Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high5Edge : run high4State high5Steps = high5State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high5Good : Corr high5State high5Dense high5Lo high5Hi := by
  have weights : ([180630070,188425545,204598251,212981818,225937695,253259578,258000817,303184375,319283783] : List ℕ).map id = high5Steps.map Step.weight := by decide +kernel
  have demand : legal high4Lo high4Hi high5Steps = true := by decide +kernel
  have h := check_run id [180630070,188425545,204598251,212981818,225937695,253259578,258000817,303184375,319283783] high5Steps high4State high4Dense high4Lo high4Hi weights demand high4Good
  rw [high5Edge] at h
  exact h

private def high6Steps : List Step := [⟨347318851,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨364880955,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨383013614,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨389186733,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨408099172,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨440957825,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨461496256,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨482667666,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨489867686,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩]
private def high6Lo : List ℕ := [0,0,0,0,0,0,0,0,285212672]
private def high6Hi : List ℕ := [0,0,0,0,0,0,0,0,293601280]
private def high6Dense : List ℕ := Balanced.runRows id 8 cap high5Dense [489867686,482667666,461496256,440957825,408099172,389186733,383013614,364880955,347318851]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high6State : Saved := eval% run high5State high6Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high6Edge : run high5State high6Steps = high6State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high6Good : Corr high6State high6Dense high6Lo high6Hi := by
  have weights : ([347318851,364880955,383013614,389186733,408099172,440957825,461496256,482667666,489867686] : List ℕ).map id = high6Steps.map Step.weight := by decide +kernel
  have demand : legal high5Lo high5Hi high6Steps = true := by decide +kernel
  have h := check_run id [347318851,364880955,383013614,389186733,408099172,440957825,461496256,482667666,489867686] high6Steps high5State high5Dense high5Lo high5Hi weights demand high5Good
  rw [high6Edge] at h
  exact h

private def high7Steps : List Step := [⟨511903116,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨534601765,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨550109154,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨557976809,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨606809434,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨649688660,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨658508991,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨676398238,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨703861323,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩]
private def high7Lo : List ℕ := [0,0,0,0,0,0,0,0,285212672]
private def high7Hi : List ℕ := [0,0,0,0,0,0,0,0,293601280]
private def high7Dense : List ℕ := Balanced.runRows id 8 cap high6Dense [703861323,676398238,658508991,649688660,606809434,557976809,550109154,534601765,511903116]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high7State : Saved := eval% run high6State high7Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high7Edge : run high6State high7Steps = high7State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high7Good : Corr high7State high7Dense high7Lo high7Hi := by
  have weights : ([511903116,534601765,550109154,557976809,606809434,649688660,658508991,676398238,703861323] : List ℕ).map id = high7Steps.map Step.weight := by decide +kernel
  have demand : legal high6Lo high6Hi high7Steps = true := by decide +kernel
  have h := check_run id [511903116,534601765,550109154,557976809,606809434,649688660,658508991,676398238,703861323] high7Steps high6State high6Dense high6Lo high6Hi weights demand high6Good
  rw [high7Edge] at h
  exact h

private def high8Steps : List Step := [⟨732091955,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨741675177,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨801028172,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨821531477,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨852975289,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨896209115,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨952404271,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨999126125,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨1059794824,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩]
private def high8Lo : List ℕ := [0,0,0,0,0,0,0,0,285212672]
private def high8Hi : List ℕ := [0,0,0,0,0,0,0,0,293601280]
private def high8Dense : List ℕ := Balanced.runRows id 8 cap high7Dense [1059794824,999126125,952404271,896209115,852975289,821531477,801028172,741675177,732091955]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high8State : Saved := eval% run high7State high8Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high8Edge : run high7State high8Steps = high8State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high8Good : Corr high8State high8Dense high8Lo high8Hi := by
  have weights : ([732091955,741675177,801028172,821531477,852975289,896209115,952404271,999126125,1059794824] : List ℕ).map id = high8Steps.map Step.weight := by decide +kernel
  have demand : legal high7Lo high7Hi high8Steps = true := by decide +kernel
  have h := check_run id [732091955,741675177,801028172,821531477,852975289,896209115,952404271,999126125,1059794824] high8Steps high7State high7Dense high7Lo high7Hi weights demand high7Good
  rw [high8Edge] at h
  exact h

private def high9Steps : List Step := [⟨1110187442,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨1149089799,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨1188959287,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨1216084086,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨1271663376,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨1314530161,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩,⟨1343680062,[0,0,0,0,0,0,0,0,285212672],[0,0,0,0,0,0,0,0,293601280]⟩]
private def high9Lo : List ℕ := [0,0,0,0,0,0,0,0,285212672]
private def high9Hi : List ℕ := [0,0,0,0,0,0,0,0,293601280]
private def high9Dense : List ℕ := Balanced.runRows id 8 cap high8Dense [1343680062,1314530161,1271663376,1216084086,1188959287,1149089799,1110187442]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high9State : Saved := eval% run high8State high9Steps
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def high9Edge : run high8State high9Steps = high9State := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem high9Good : Corr high9State high9Dense high9Lo high9Hi := by
  have weights : ([1110187442,1149089799,1188959287,1216084086,1271663376,1314530161,1343680062] : List ℕ).map id = high9Steps.map Step.weight := by decide +kernel
  have demand : legal high8Lo high8Hi high9Steps = true := by decide +kernel
  have h := check_run id [1110187442,1149089799,1188959287,1216084086,1271663376,1314530161,1343680062] high9Steps high8State high8Dense high8Lo high8Hi weights demand high8Good
  rw [high9Edge] at h
  exact h

private def exchange (q : ℕ) : Prop := (fun (l h : List ℕ) (q : ℕ) =>
  let r := fun (xs : List ℕ) (i : ℕ) => xs[i]?.getD 0
  let s := fun (w : ℕ) (a : List ℕ) =>
    (List.range 9).map fun
      | 0 => r a 0
      | j+1 => if w≤293601279 then
          r a (j+1) ||| ((let x := r a j
                          let c := 293601279-w
                          if x.log2≤c then x else x % (1 <<< (c+1))) <<< w)
        else r a (j+1)
  let a := l.foldr s [1]
  let b := (List.range 9).map (fun i => r a (8-i))
  (r (h.foldr s b) 8).testBit q=true) [0,3726271,11666161,13749970,14762358,16729349,23032779,27015291,27762826,29210743,31268072,31924181,33806530,35564364,37203299,39685480,40146288,41460926,42282747,42677833,43437268,45482493,47206994,47465747,47960124,48196060,49269311,49463717,50009053,50500506,50800025,51209769,51575134,51687639,52185903,52273510,52514241,52657388,53061960,53153165,53195159,53272362,53307739,53372452,53479898,53543581,53579032,53622998,53635442,53657361,53683633,53690835,53708447,53720992,53727079,53729550,53733515,53737476,53738377,53740158,53740781,53740976,53741205,53741263,53741314] [1343680062,1314530161,1271663376,1216084086,1188959287,1149089799,1110187442,1059794824,999126125,952404271,896209115,852975289,821531477,801028172,741675177,732091955,703861323,676398238,658508991,649688660,606809434,557976809,550109154,534601765,511903116,489867686,482667666,461496256,440957825,408099172,389186733,383013614,364880955,347318851,319283783,303184375,258000817,253259578,225937695,212981818,204598251,188425545,180630070,165605228,144437059,137733960,134446907,127999946,115604356,106732301,101014442,92725864,90038464,77151893,74682279,62854230,53996016,49761163,41667197,35915604,32228413,26912337,21846704,15468310,10956188,8073191,6668373] (q)
private abbrev terminal := row (unpack high9State) 8

set_option maxRecDepth 10000 in
private theorem dense_shape : high9Dense =
    Balanced.runRows id 8 cap
      (Balanced.reverseRows 8 (Balanced.runRows id 8 cap [1] [0,3726271,11666161,13749970,14762358,16729349,23032779,27015291,27762826,29210743,31268072,31924181,33806530,35564364,37203299,39685480,40146288,41460926,42282747,42677833,43437268,45482493,47206994,47465747,47960124,48196060,49269311,49463717,50009053,50500506,50800025,51209769,51575134,51687639,52185903,52273510,52514241,52657388,53061960,53153165,53195159,53272362,53307739,53372452,53479898,53543581,53579032,53622998,53635442,53657361,53683633,53690835,53708447,53720992,53727079,53729550,53733515,53737476,53738377,53740158,53740781,53740976,53741205,53741263,53741314]))
      [1343680062,1314530161,1271663376,1216084086,1188959287,1149089799,1110187442,1059794824,999126125,952404271,896209115,852975289,821531477,801028172,741675177,732091955,703861323,676398238,658508991,649688660,606809434,557976809,550109154,534601765,511903116,489867686,482667666,461496256,440957825,408099172,389186733,383013614,364880955,347318851,319283783,303184375,258000817,253259578,225937695,212981818,204598251,188425545,180630070,165605228,144437059,137733960,134446907,127999946,115604356,106732301,101014442,92725864,90038464,77151893,74682279,62854230,53996016,49761163,41667197,35915604,32228413,26912337,21846704,15468310,10956188,8073191,6668373] := by
  unfold high9Dense high8Dense high7Dense high6Dense high5Dense high4Dense high3Dense high2Dense high1Dense pivotDense
  rw [← append_dense, ← append_dense, ← append_dense, ← append_dense, ← append_dense, ← append_dense, ← append_dense, ← append_dense]
  congr 1
  all_goals
    first
    | rfl
    | unfold low9Dense low8Dense low7Dense low6Dense low5Dense low4Dense low3Dense low2Dense low1Dense
      rw [← append_dense, ← append_dense, ← append_dense, ← append_dense, ← append_dense, ← append_dense, ← append_dense] <;> rfl

set_option maxRecDepth 10000 in
private theorem bit_agrees (q : ℕ) (above : 285212672≤q) (below : q<293601280) :
    exchange q ↔ (expanded terminal).testBit q=true := by
  have point := high9Good 8 q (by decide)
    (by change q≤293601279; omega)
    (by change 285212672≤q; exact above) (by change q<293601280; exact below)
  rw [dense_shape] at point
  change (expanded terminal).testBit q = (lookup
    (([1343680062,1314530161,1271663376,1216084086,1188959287,1149089799,1110187442,1059794824,999126125,952404271,896209115,852975289,821531477,801028172,741675177,732091955,703861323,676398238,658508991,649688660,606809434,557976809,550109154,534601765,511903116,489867686,482667666,461496256,440957825,408099172,389186733,383013614,364880955,347318851,319283783,303184375,258000817,253259578,225937695,212981818,204598251,188425545,180630070,165605228,144437059,137733960,134446907,127999946,115604356,106732301,101014442,92725864,90038464,77151893,74682279,62854230,53996016,49761163,41667197,35915604,32228413,26912337,21846704,15468310,10956188,8073191,6668373] : List ℕ).foldr (FourthQuotientCount.advance 8 cap)
      (Balanced.reverseRows 8 (([0,3726271,11666161,13749970,14762358,16729349,23032779,27015291,27762826,29210743,31268072,31924181,33806530,35564364,37203299,39685480,40146288,41460926,42282747,42677833,43437268,45482493,47206994,47465747,47960124,48196060,49269311,49463717,50009053,50500506,50800025,51209769,51575134,51687639,52185903,52273510,52514241,52657388,53061960,53153165,53195159,53272362,53307739,53372452,53479898,53543581,53579032,53622998,53635442,53657361,53683633,53690835,53708447,53720992,53727079,53729550,53733515,53737476,53738377,53740158,53740781,53740976,53741205,53741263,53741314] : List ℕ).foldr (FourthQuotientCount.advance 8 cap) [1]))) 8).testBit q at point
  unfold exchange
  rw [point] <;> rfl

private def slice (v offset start width : ℕ) : ℕ :=
  if offset ≤ start then FourthWindow.trim (v >>> (start-offset)) width
  else if width < offset-start then 0
  else FourthWindow.trim ((FourthWindow.trim v width) <<< (offset-start)) width

private theorem sevenWindowSlice_bit (v offset start width q : ℕ) (hq : q < width) :
    (slice v offset start width).testBit q = (v <<< offset).testBit (start+q) := by
  unfold slice
  by_cases before : offset ≤ start
  · simp only [if_pos before,FourthWindow.trim_bit _ _ _ hq,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    have reaches : offset ≤ start+q := by omega
    simp [reaches, show (start-offset)+q=start+q-offset by omega]
  · simp only [if_neg before]
    by_cases reach : offset-start ≤ q
    · have within : ¬ width < offset-start := by omega
      have later : offset ≤ start+q := by omega
      have inner : q-(offset-start)<width := by omega
      simp only [if_neg within, FourthWindow.trim_bit _ _ _ hq, Nat.testBit_shiftLeft,
        decide_eq_true reach, decide_eq_true later, Bool.true_and]
      rw [FourthWindow.trim_bit _ _ _ inner]
      rw [show q-(offset-start)=start+q-offset by omega]
    · have earlier : ¬ offset ≤ start+q := by omega
      by_cases far : width < offset-start
      · simp [far, Nat.testBit_shiftLeft, earlier]
      · simp [far,FourthWindow.trim_bit _ _ _ hq,Nat.testBit_shiftLeft,reach,earlier]


theorem pop_eq_sum (v len : ℕ) (small : (len+31)/32 < 4294967295) :
    FourthWinFast.pop len v = missingSum v len := by
  calc
    _ = missingCount (⟨0,v⟩ : Window) len := by
      rw [FourthWinFast.pop_eq]
      simp [missingCount]
    _ = missingSum (expanded (⟨0,v⟩ : Window)) len := FourthWindow.missing_eq _ _ small
    _ = _ := by simp [expanded]




private theorem pop_page (P : ℕ → Prop) [DecidablePred P] (win : Window) (begin width count : ℕ)
    (point : ∀ i<width, P (begin+i) ↔ (expanded win).testBit (begin+i)=true)
    (small : (width+31)/32<4294967295)
    (ok : FourthWinFast.pop width (slice win.bits win.offset begin width)=count) :
    ((range width).filter (fun i => ¬P (begin+i))).card=count := by
  rw [Finset.card_filter, ← ok, pop_eq_sum _ _ small]
  unfold FourthWindow.missingSum
  apply sum_congr rfl
  intro i hi
  have inside := mem_range.mp hi
  have slice_bit := sevenWindowSlice_bit win.bits win.offset begin width i inside
  change (slice win.bits win.offset begin width).testBit i =
    (expanded win).testBit (begin+i) at slice_bit
  rw [slice_bit]
  cases bit : (expanded win).testBit (begin+i)
  · have absent : ¬ P (begin+i) := fun h => by simpa [bit] using (point i inside).mp h
    simp [bit, absent]
  · have present : P (begin+i) := (point i inside).mpr bit
    simp [bit, present]

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def pop17 : FourthWinFast.pop 8388608
    (slice terminal.bits terminal.offset 285212672 8388608) = 14 := by decide +kernel

private theorem page17 : ((range 8388608).filter (fun q => ¬exchange (285212672+q))).card=14 :=
  pop_page exchange terminal 285212672 8388608 14
    (fun q inside => bit_agrees _ (by omega) (by omega)) (by decide) pop17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem count : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  have p0 := page17
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4
  refine (congrArg Finset.card ?_).trans p0
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter, Finset.mem_range] <;> rfl

end R81Clip

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := R81Clip.count
