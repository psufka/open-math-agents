import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace FourthQuotientCount
open Finset
def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s ⊆ P, s.card=k ∧ (∑ i ∈ s, w i)=q

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount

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
namespace FourBand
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
  forceWindows ((List.range 5).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤4) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<5 by omega),Option.map_some,Option.getD_some]

def Exact (ws lo hi : List ℕ) (s : Saved) : Prop :=
  ∀ k≤4, ∀ q, limit lo k≤q → q<limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup (FourthPaged.dense 4 ws) k).testBit q

private def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 5).all fun i => decide (
    (limit t.lo i < limit t.hi i → limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i) ∧
    (i<4 → limit t.lo (i+1) < limit t.hi (i+1) → t.weight < limit t.hi (i+1) →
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

private theorem one (ws lo hi : List ℕ) (s : Saved) (t : Step)
    (legal : fitsOne lo hi t=true) (old : Exact ws lo hi s) :
    Exact (t.weight::ws) t.lo t.hi (runOne s t) := by
  intro k hk q lower upper
  have demand (i : ℕ) (iBound : i≤4) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have current := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have same := old k hk q (current.1.trans lower) (lt_of_lt_of_le upper current.2)
  rw [at_row _ _ _ hk,dense_step 4 _ _ _ hk]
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

end FourBand


namespace FourBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount

private def low0 : List ℕ := [0,0,0,27315098,687865856]
private def high0 : List ℕ := [696253926,696254274,696254393,696254454,696254464]
private theorem good0 : Exact [] low0 high0 seed := init _ _

private def steps1 : List Step := [⟨10,[0,0,0,27315098,687865856],[696253393,696253936,696254284,696254403,696254464]⟩,⟨61,[0,0,0,27315098,687865856],[696252288,696253454,696253997,696254345,696254464]⟩,⟨119,[0,0,0,27315098,687865856],[696249460,696252407,696253573,696254116,696254464]⟩,⟨348,[0,0,0,27315098,687865856],[696245960,696249808,696252755,696253921,696254464]⟩]
private def low1 : List ℕ := [0,0,0,27315098,687865856]
private def high1 : List ℕ := [696245960,696249808,696252755,696253921,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed steps1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1 : run seed steps1=state1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [348,119,61,10] low1 high1 state1 := by
  have legal : fits low0 high0 steps1=true := by decide +kernel
  have sound := run_exact steps1 [] low0 high0 seed legal good0
  rw [edge1] at sound
  exact sound

private def steps2 : List Step := [⟨543,[0,0,0,27315098,687865856],[696238694,696246503,696250351,696253298,696254464]⟩,⟨1166,[0,0,0,27315098,687865856],[696228086,696239860,696247669,696251517,696254464]⟩,⟨2947,[0,0,0,27315098,687865856],[696216788,696231033,696242807,696250616,696254464]⟩,⟨3848,[0,0,0,27315098,687865856],[696200304,696220636,696234881,696246655,696254464]⟩]
private def low2 : List ℕ := [0,0,0,27315098,687865856]
private def high2 : List ℕ := [696200304,696220636,696234881,696246655,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 steps2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2 : run state1 steps2=state2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [3848,2947,1166,543,348,119,61,10] low2 high2 state2 := by
  have legal : fits low1 high1 steps2=true := by decide +kernel
  have sound := run_exact steps2 [348,119,61,10] low1 high1 state1 legal good1
  rw [edge2] at sound
  exact sound

private def steps3 : List Step := [⟨7809,[0,0,0,27315098,687865856],[696175236,696208113,696228445,696242690,696254464]⟩,⟨11774,[0,0,0,27315098,687865856],[696136521,696187010,696219887,696240219,696254464]⟩,⟨14245,[0,0,0,27315098,687865856],[696093075,696150766,696201255,696234132,696254464]⟩,⟨20332,[0,0,0,27315098,687865856],[696029444,696113407,696171098,696221587,696254464]⟩]
private def low3 : List ℕ := [0,0,0,27315098,687865856]
private def high3 : List ℕ := [696029444,696113407,696171098,696221587,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 steps3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3 : run state2 steps3=state3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low3 high3 state3 := by
  have legal : fits low2 high2 steps3=true := by decide +kernel
  have sound := run_exact steps3 [3848,2947,1166,543,348,119,61,10] low2 high2 state2 legal good2
  rw [edge3] at sound
  exact sound

private def steps4 : List Step := [⟨32877,[0,0,0,27315098,687865856],[695956439,696062321,696146284,696203975,696254464]⟩,⟨50489,[0,0,0,27315098,687865856],[695888602,696006928,696112810,696196773,696254464]⟩,⟨57691,[0,0,0,27315098,687865856],[695784001,695946293,696064619,696170501,696254464]⟩,⟨83963,[0,0,0,27315098,687865856],[695670221,695867964,696030256,696148582,696254464]⟩]
private def low4 : List ℕ := [0,0,0,27315098,687865856]
private def high4 : List ℕ := [695670221,695867964,696030256,696148582,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 steps4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4 : run state3 steps4=state4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low4 high4 state4 := by
  have legal : fits low3 high3 steps4=true := by decide +kernel
  have sound := run_exact steps4 [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low3 high3 state3 legal good3
  rw [edge4] at sound
  exact sound

private def steps5 : List Step := [⟨105882,[0,0,0,27315098,687865856],[695514677,695776103,695973846,696136138,696254464]⟩,⟨118326,[0,0,0,27315098,687865856],[695264131,695633003,695894429,696092172,696254464]⟩,⟨162292,[0,0,0,27315098,687865856],[694992838,695426423,695795295,696056721,696254464]⟩,⟨197743,[0,0,0,27315098,687865856],[694721619,695190581,695624166,695993038,696254464]⟩]
private def low5 : List ℕ := [0,0,0,27315098,687865856]
private def high5 : List ℕ := [694721619,695190581,695624166,695993038,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 steps5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5 : run state4 steps5=state5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low5 high5 state5 := by
  have legal : fits low4 high4 steps5=true := by decide +kernel
  have sound := run_exact steps5 [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low4 high4 state4 legal good4
  rw [edge5] at sound
  exact sound

private def steps6 : List Step := [⟨261426,[0,0,0,27315098,687865856],[694436880,694983045,695452007,695885592,696254464]⟩,⟨368872,[0,0,0,27315098,687865856],[694217593,694805752,695351917,695820879,696254464]⟩,⟨433585,[0,0,0,27315098,687865856],[693971814,694651178,695239337,695785502,696254464]⟩,⟨468962,[0,0,0,27315098,687865856],[693356840,694440776,695120140,695708299,696254464]⟩]
private def low6 : List ℕ := [0,0,0,27315098,687865856]
private def high6 : List ℕ := [693356840,694440776,695120140,695708299,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : Saved := eval% run state5 steps6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6 : run state5 steps6=state6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low6 high6 state6 := by
  have legal : fits low5 high5 steps6=true := by decide +kernel
  have sound := run_exact steps6 [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low5 high5 state5 legal good5
  rw [edge6] at sound
  exact sound

private def steps7 : List Step := [⟨546165,[0,0,0,27315098,687865856],[692675922,693903005,694986941,695666305,696254464]⟩,⟨588159,[0,0,0,27315098,687865856],[691796267,693264081,694491164,695575100,696254464]⟩,⟨679364,[0,0,0,27315098,687865856],[690920210,692475631,693943445,695170528,696254464]⟩,⟨1083936,[0,0,0,27315098,687865856],[689950461,692004146,693559567,695027381,696254464]⟩]
private def low7 : List ℕ := [0,0,0,27315098,687865856]
private def high7 : List ℕ := [689950461,692004146,693559567,695027381,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state7 : Saved := eval% run state6 steps7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7 : run state6 steps7=state7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good7 : Exact [1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low7 high7 state7 := by
  have legal : fits low6 high6 steps7=true := by decide +kernel
  have sound := run_exact steps7 [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low6 high6 state6 legal good6
  rw [edge7] at sound
  exact sound

private def steps8 : List Step := [⟨1227083,[0,0,0,27315098,687865856],[689011354,691177544,693231229,694786650,696254464]⟩,⟨1467814,[0,0,0,27315098,687865856],[687947613,690479168,692645358,694699043,696254464]⟩,⟨1555421,[0,0,0,27315098,687865856],[686561735,689503034,692034589,694200779,696254464]⟩,⟨2053685,[0,0,0,27315098,687865856],[685374602,688615420,691556719,694088274,696254464]⟩]
private def low8 : List ℕ := [0,0,0,27315098,687865856]
private def high8 : List ℕ := [685374602,688615420,691556719,694088274,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state8 : Saved := eval% run state7 steps8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8 : run state7 steps8=state8 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good8 : Exact [2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low8 high8 state8 := by
  have legal : fits low7 high7 steps8=true := by decide +kernel
  have sound := run_exact steps8 [1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low7 high7 state7 legal good7
  rw [edge8] at sound
  exact sound

private def steps9 : List Step := [⟨2166190,[0,0,0,27315098,687865856],[683808521,687540792,690781610,693722909,696254464]⟩,⟨2531555,[0,0,0,27315098,687865856],[682062469,686340076,690072347,693313165,696254464]⟩,⟨2941299,[0,0,0,27315098,687865856],[680531755,685003768,689281375,693013646,696254464]⟩,⟨3240818,[0,0,0,27315098,687865856],[678227309,683772573,688244586,692522193,696254464]⟩]
private def low9 : List ℕ := [0,0,0,27315098,687865856]
private def high9 : List ℕ := [678227309,683772573,688244586,692522193,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state9 : Saved := eval% run state8 steps9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9 : run state8 steps9=state9 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good9 : Exact [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low9 high9 state9 := by
  have legal : fits low8 high8 steps9=true := by decide +kernel
  have sound := run_exact steps9 [2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low8 high8 state8 legal good8
  rw [edge9] at sound
  exact sound

private def steps10 : List Step := [⟨3732271,[0,0,0,27315098,687865856],[676178380,681959580,687504844,691976857,696254464]⟩,⟨4277607,[0,0,0,27315098,687865856],[674180410,680455987,686237187,691782451,696254464]⟩,⟨4472013,[0,0,0,27315098,687865856],[672118093,678652423,684928000,690709200,696254464]⟩,⟨5545264,[0,0,0,27315098,687865856],[669404526,677663357,684197687,690473264,696254464]⟩]
private def low10 : List ℕ := [0,0,0,27315098,687865856]
private def high10 : List ℕ := [669404526,677663357,684197687,690473264,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state10 : Saved := eval% run state9 steps10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10 : run state9 steps10=state10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good10 : Exact [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low10 high10 state10 := by
  have legal : fits low9 high9 steps10=true := by decide +kernel
  have sound := run_exact steps10 [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low9 high9 state9 legal good9
  rw [edge10] at sound
  exact sound

private def steps11 : List Step := [⟨5781200,[0,0,0,27315098,687865856],[664881670,675185726,683444557,689978887,696254464]⟩,⟨6275577,[0,0,0,27315098,687865856],[660093756,671157247,681461303,689720134,696254464]⟩,⟨6534330,[0,0,0,27315098,687865856],[655169509,666628086,677691577,687995633,696254464]⟩,⟨8258831,[0,0,0,27315098,687865856],[651147942,663428340,674886917,685950408,696254464]⟩]
private def low11 : List ℕ := [0,0,0,27315098,687865856]
private def high11 : List ℕ := [651147942,663428340,674886917,685950408,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state11 : Saved := eval% run state10 steps11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11 : run state10 steps11=state11 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good11 : Exact [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low11 high11 state11 := by
  have legal : fits low10 high10 steps11=true := by decide +kernel
  have sound := run_exact steps11 [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low10 high10 state10 legal good10
  rw [edge11] at sound
  exact sound

private def steps12 : List Step := [⟨10304056,[0,0,0,27315098,687865856],[647856962,661451998,673732396,685190973,696254464]⟩,⟨11063491,[0,0,0,27315098,687865856],[644864609,658920453,672515489,684795887,696254464]⟩,⟨11458577,[0,0,0,27315098,687865856],[639785161,656323186,670379030,683974066,696254464]⟩,⟨12280398,[0,0,0,27315098,687865856],[633888599,652065559,668603584,682659428,696254464]⟩]
private def low12 : List ℕ := [0,0,0,27315098,687865856]
private def high12 : List ℕ := [633888599,652065559,668603584,682659428,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state12 : Saved := eval% run state11 steps12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12 : run state11 steps12=state12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good12 : Exact [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low12 high12 state12 := by
  have legal : fits low11 high11 steps12=true := by decide +kernel
  have sound := run_exact steps12 [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low11 high11 state11 legal good11
  rw [edge12] at sound
  exact sound

private def steps13 : List Step := [⟨13595036,[0,0,0,27315098,687865856],[627548841,647483635,665660595,682198620,696254464]⟩,⟨14055844,[0,0,0,27315098,687865856],[619787542,641604685,661539479,679716439,696254464]⟩,⟨16538025,[0,0,0,27315098,687865856],[613852315,636325567,658142710,678077504,696254464]⟩,⟨18176960,[0,0,0,27315098,687865856],[607498694,632029275,654502527,676319670,696254464]⟩]
private def low13 : List ℕ := [0,0,0,27315098,687865856]
private def high13 : List ℕ := [607498694,632029275,654502527,676319670,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state13 : Saved := eval% run state12 steps13
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13 : run state12 steps13=state13 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good13 : Exact [18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low13 high13 state13 := by
  have legal : fits low12 high12 steps13=true := by decide +kernel
  have sound := run_exact steps13 [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low12 high12 state12 legal good12
  rw [edge13] at sound
  exact sound

private def steps14 : List Step := [⟨19934794,[0,0,0,27315098,687865856],[601454990,627433488,651964069,674437321,696254464]⟩,⟨21817143,[0,0,0,27315098,687865856],[596546100,623272133,649250631,673781212,696254464]⟩,⟨22473252,[0,0,0,27315098,687865856],[588310807,619019352,645745385,671723883,696254464]⟩,⟨24530581,[0,0,0,27315098,687865856],[575829413,612841388,643549933,670275966,696254464]⟩]
private def low14 : List ℕ := [0,0,0,27315098,687865856]
private def high14 : List ℕ := [575829413,612841388,643549933,670275966,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state14 : Saved := eval% run state13 steps14
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14 : run state13 steps14=state14 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good14 : Exact [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low14 high14 state14 := by
  have legal : fits low13 high13 steps14=true := by decide +kernel
  have sound := run_exact steps14 [18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low13 high13 state13 legal good13
  rw [edge14] at sound
  exact sound

private def steps15 : List Step := [⟨25978498,[0,0,0,27315098,687865856],[562828945,601807911,638819886,669528431,696254464]⟩,⟨26726033,[0,0,0,27315098,687865856],[549563624,589554978,628533944,665545919,696254464]⟩,⟨30708545,[0,0,0,27315098,687865856],[538197006,580272169,620263523,659242489,696254464]⟩,⟨37011975,[0,0,0,27315098,687865856],[525193928,575208981,617284144,657275498,696254464]⟩]
private def low15 : List ℕ := [0,0,0,27315098,687865856]
private def high15 : List ℕ := [525193928,575208981,617284144,657275498,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state15 : Saved := eval% run state14 steps15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15 : run state14 steps15=state15 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good15 : Exact [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low15 high15 state15 := by
  have legal : fits low14 high14 steps15=true := by decide +kernel
  have sound := run_exact steps15 [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low14 high14 state14 legal good14
  rw [edge15] at sound
  exact sound

private def steps16 : List Step := [⟨38978966,[0,0,0,27315098,687865856],[510431570,564172894,614187947,656263110,696254464]⟩,⟨39991354,[0,0,0,27315098,687865856],[490013227,550422924,604164248,654179301,696254464]⟩,⟨42075163,[0,0,0,27315098,687865856],[470273875,532088390,592498087,646239411,696254464]⟩,⟨50015053,[0,0,0,27315098,687865856],[455591416,520288928,582103443,642513140,696254464]⟩]
private def low16 : List ℕ := [0,0,0,27315098,687865856]
private def high16 : List ℕ := [455591416,520288928,582103443,642513140,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state16 : Saved := eval% run state15 steps16
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16 : run state15 steps16=state16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good16 : Exact [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low16 high16 state16 := by
  have legal : fits low15 high15 steps16=true := by decide +kernel
  have sound := run_exact steps16 [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low15 high15 state15 legal good15
  rw [edge16] at sound
  exact sound

private def steps17 : List Step := [⟨53741324,[0,0,0,27315098,687865856],[440123106,509332740,574030252,635844767,696254464]⟩,⟨60409697,[0,0,0,27315098,687865856],[424944775,500532803,569742437,634439949,696254464]⟩,⟨61814515,[0,0,0,27315098,687865856],[406105629,486759290,562347318,631556952,696254464]⟩,⟨64697512,[0,0,0,27315098,687865856],[384833404,470803141,551456802,627044830,696254464]⟩]
private def low17 : List ℕ := [0,0,0,27315098,687865856]
private def high17 : List ℕ := [384833404,470803141,551456802,627044830,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state17 : Saved := eval% run state16 steps17
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17 : run state16 steps17=state17 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good17 : Exact [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low17 high17 state17 := by
  have legal : fits low16 high16 steps17=true := by decide +kernel
  have sound := run_exact steps17 [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low16 high16 state16 legal good16
  rw [edge17] at sound
  exact sound

private def steps18 : List Step := [⟨69209634,[0,0,0,27315098,687865856],[364386110,454043038,540012775,620666436,696254464]⟩,⟨75588028,[0,0,0,27315098,687865856],[344565617,439974138,529631066,615600803,696254464]⟩,⟨80653661,[0,0,0,27315098,687865856],[321716791,425219278,520627799,610284727,696254464]⟩,⟨85969737,[0,0,0,27315098,687865856],[299949188,407686528,511189015,606597536,696254464]⟩]
private def low18 : List ℕ := [0,0,0,27315098,687865856]
private def high18 : List ℕ := [299949188,407686528,511189015,606597536,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state18 : Saved := eval% run state17 steps18
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge18 : run state17 steps18=state18 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good18 : Exact [85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low18 high18 state18 := by
  have legal : fits low17 high17 steps18=true := by decide +kernel
  have sound := run_exact steps18 [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low17 high17 state17 legal good17
  rw [edge18] at sound
  exact sound

private def steps19 : List Step := [⟨89656928,[0,0,0,27315098,687865856],[273010562,389606116,497343456,600845943,696254464]⟩,⟨95408521,[0,0,0,27315098,687865856],[239995480,368419083,485014637,592751977,696254464]⟩,⟨103502487,[0,0,0,27315098,687865856],[212604750,343497967,471921570,588517124,696254464]⟩,⟨107737340,[0,0,0,27315098,687865856],[176562302,320342090,451235307,579658910,696254464]⟩]
private def low19 : List ℕ := [0,0,0,27315098,687865856]
private def high19 : List ℕ := [176562302,320342090,451235307,579658910,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state19 : Saved := eval% run state18 steps19
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge19 : run state18 steps19=state19 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good19 : Exact [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low19 high19 state19 := by
  have legal : fits low18 high18 steps19=true := by decide +kernel
  have sound := run_exact steps19 [85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low18 high18 state18 legal good18
  rw [edge19] at sound
  exact sound

private def steps20 : List Step := [⟨116595554,[0,0,0,27315098,687865856],[146690668,293157856,436937644,567830861,696254464]⟩,⟨128423603,[0,0,0,27315098,687865856],[120358505,275114271,421581459,565361247,696254464]⟩,⟨130893217,[0,0,0,27315098,687865856],[90778097,251251722,406007488,552474676,696254464]⟩,⟨143779788,[0,0,0,27315098,687865856],[65212205,234557885,395031510,549787276,696254464]⟩]
private def low20 : List ℕ := [0,0,0,27315098,687865856]
private def high20 : List ℕ := [65212205,234557885,395031510,549787276,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state20 : Saved := eval% run state19 steps20
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge20 : run state19 steps20=state20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good20 : Exact [143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low20 high20 state20 := by
  have legal : fits low19 high19 steps20=true := by decide +kernel
  have sound := run_exact steps20 [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low19 high19 state19 legal good19
  rw [edge20] at sound
  exact sound

private def steps21 : List Step := [⟨146467188,[0,0,0,27315098,687865856],[29938123,211679393,381025073,541498698,696254464]⟩,⟨154755766,[0,0,0,27315098,687865856],[0,184693889,366435159,535780839,696254464]⟩,⟨160473625,[0,0,0,27315098,687865856],[0,156979283,345167514,526908784,696254464]⟩,⟨169345680,[0,0,0,27315098,687865856],[0,134849679,326324963,514513194,696254464]⟩]
private def low21 : List ℕ := [0,0,0,27315098,687865856]
private def high21 : List ℕ := [0,134849679,326324963,514513194,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state21 : Saved := eval% run state20 steps21
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge21 : run state20 steps21=state21 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good21 : Exact [169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low21 high21 state21 := by
  have legal : fits low20 high20 steps21=true := by decide +kernel
  have sound := run_exact steps21 [143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low20 high20 state20 legal good20
  rw [edge21] at sound
  exact sound

private def steps22 : List Step := [⟨181741270,[0,0,0,27315098,687865856],[0,118412566,316590949,508066233,696254464]⟩,⟨188188231,[0,0,0,27315098,687865856],[0,87254245,306600797,504779180,696254464]⟩,⟨191475284,[0,0,0,27315098,687865856],[0,44358135,278729529,498076081,696254464]⟩,⟨198178383,[0,0,0,27315098,687865856],[0,369649,242536518,476907912,696254464]⟩]
private def low22 : List ℕ := [0,0,0,27315098,687865856]
private def high22 : List ℕ := [0,369649,242536518,476907912,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state22 : Saved := eval% run state21 steps22
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge22 : run state21 steps22=state22 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good22 : Exact [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low22 high22 state22 := by
  have legal : fits low21 high21 steps22=true := by decide +kernel
  have sound := run_exact steps22 [169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low21 high21 state21 legal good21
  rw [edge22] at sound
  exact sound

private def steps23 : List Step := [⟨219346552,[0,0,0,27315098,687865856],[0,0,219716201,461883070,696254464]⟩,⟨234371394,[0,0,0,27315098,687865856],[0,0,195748020,454087595,696254464]⟩,⟨242166869,[0,0,0,27315098,687865856],[0,0,171191747,437914889,696254464]⟩,⟨258339575,[0,0,0,27315098,687865856],[0,0,149852303,429531322,696254464]⟩]
private def low23 : List ℕ := [0,0,0,27315098,687865856]
private def high23 : List ℕ := [0,0,149852303,429531322,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state23 : Saved := eval% run state22 steps23
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge23 : run state22 steps23=state23 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good23 : Exact [258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low23 high23 state23 := by
  have legal : fits low22 high22 steps23=true := by decide +kernel
  have sound := run_exact steps23 [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low22 high22 state22 legal good22
  rw [edge23] at sound
  exact sound

private def steps24 : List Step := [⟨266723142,[0,0,0,27315098,687865856],[0,0,109574543,416575445,696254464]⟩,⟨279679019,[0,0,0,27315098,687865856],[0,0,77511421,389253562,696254464]⟩,⟨307000902,[0,0,0,27315098,687865856],[0,0,27586624,384512323,696254464]⟩,⟨311742141,[0,0,0,27315098,687865856],[0,0,0,339328765,696254464]⟩]
private def low24 : List ℕ := [0,0,0,27315098,687865856]
private def high24 : List ℕ := [0,0,0,339328765,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state24 : Saved := eval% run state23 steps24
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge24 : run state23 steps24=state24 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good24 : Exact [311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low24 high24 state24 := by
  have legal : fits low23 high23 steps24=true := by decide +kernel
  have sound := run_exact steps24 [258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low23 high23 state23 legal good23
  rw [edge24] at sound
  exact sound

private def steps25 : List Step := [⟨356925699,[0,0,0,27315098,687865856],[0,0,0,323229357,696254464]⟩,⟨373025107,[0,0,0,27315098,687865856],[0,0,0,295194289,696254464]⟩,⟨401060175,[0,0,0,27315098,687865856],[0,0,0,277632185,696254464]⟩,⟨418622279,[0,0,0,27315098,687865856],[0,0,0,259499526,696254464]⟩]
private def low25 : List ℕ := [0,0,0,27315098,687865856]
private def high25 : List ℕ := [0,0,0,259499526,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state25 : Saved := eval% run state24 steps25
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge25 : run state24 steps25=state25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good25 : Exact [418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low25 high25 state25 := by
  have legal : fits low24 high24 steps25=true := by decide +kernel
  have sound := run_exact steps25 [311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low24 high24 state24 legal good24
  rw [edge25] at sound
  exact sound

private def steps26 : List Step := [⟨436754938,[0,0,0,27315098,687865856],[0,0,0,253326407,696254464]⟩,⟨442928057,[0,0,0,27315098,687865856],[0,0,0,234413968,696254464]⟩,⟨461840496,[0,0,0,27315098,687865856],[0,0,0,201555315,696254464]⟩,⟨494699149,[0,0,0,27315098,687865856],[0,0,0,181016884,696254464]⟩]
private def low26 : List ℕ := [0,0,0,27315098,687865856]
private def high26 : List ℕ := [0,0,0,181016884,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state26 : Saved := eval% run state25 steps26
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge26 : run state25 steps26=state26 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good26 : Exact [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low26 high26 state26 := by
  have legal : fits low25 high25 steps26=true := by decide +kernel
  have sound := run_exact steps26 [418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low25 high25 state25 legal good25
  rw [edge26] at sound
  exact sound

private def steps27 : List Step := [⟨515237580,[0,0,0,27315098,687865856],[0,0,0,159845474,696254464]⟩,⟨536408990,[0,0,0,27315098,687865856],[0,0,0,152645454,696254464]⟩,⟨543609010,[0,0,0,27315098,687865856],[0,0,0,130610024,696254464]⟩,⟨565644440,[0,0,0,27315098,687865856],[0,0,0,107911375,696254464]⟩]
private def low27 : List ℕ := [0,0,0,27315098,687865856]
private def high27 : List ℕ := [0,0,0,107911375,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state27 : Saved := eval% run state26 steps27
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge27 : run state26 steps27=state27 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good27 : Exact [565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low27 high27 state27 := by
  have legal : fits low26 high26 steps27=true := by decide +kernel
  have sound := run_exact steps27 [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low26 high26 state26 legal good26
  rw [edge27] at sound
  exact sound

private def steps28 : List Step := [⟨588343089,[0,0,0,27315098,687865856],[0,0,0,92403986,696254464]⟩,⟨603850478,[0,0,0,27315098,687865856],[0,0,0,84536331,696254464]⟩,⟨611718133,[0,0,0,27315098,687865856],[0,0,0,35703706,696254464]⟩,⟨660550758,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩]
private def low28 : List ℕ := [0,0,0,0,687865856]
private def high28 : List ℕ := [0,0,0,0,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state28 : Saved := eval% run state27 steps28
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge28 : run state27 steps28=state28 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good28 : Exact [660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low28 high28 state28 := by
  have legal : fits low27 high27 steps28=true := by decide +kernel
  have sound := run_exact steps28 [565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low27 high27 state27 legal good27
  rw [edge28] at sound
  exact sound

private def steps29 : List Step := [⟨703429984,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩,⟨712250315,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩,⟨730139562,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩,⟨757602647,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩]
private def low29 : List ℕ := [0,0,0,0,687865856]
private def high29 : List ℕ := [0,0,0,0,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state29 : Saved := eval% run state28 steps29
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge29 : run state28 steps29=state29 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good29 : Exact [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low29 high29 state29 := by
  have legal : fits low28 high28 steps29=true := by decide +kernel
  have sound := run_exact steps29 [660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low28 high28 state28 legal good28
  rw [edge29] at sound
  exact sound

private def steps30 : List Step := [⟨785833279,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩,⟨795416501,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩,⟨854769496,[0,0,0,0,687865856],[0,0,0,0,696254464]⟩]
private def low30 : List ℕ := [0,0,0,0,687865856]
private def high30 : List ℕ := [0,0,0,0,696254464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state30 : Saved := eval% run state29 steps30
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge30 : run state29 steps30=state30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good30 : Exact [854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low30 high30 state30 := by
  have legal : fits low29 high29 steps30=true := by decide +kernel
  have sound := run_exact steps30 [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low29 high29 state29 legal good29
  rw [edge30] at sound
  exact sound

abbrev terminal := row (unpack state30) 4
theorem bounds (q : ℕ) (lower : 687865856≤q) (under : q<696254464) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 4 [854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 4).testBit q :=
  good30 4 (by decide) q lower under
end FourBand

namespace R149Relation
open Finset FourthQuotientCount FourthWindow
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
    simp [reaches, show start-offset+q=start+q-offset by omega]
  · simp only [if_neg before]
    by_cases reach : offset-start ≤ q
    · have within : ¬ width < offset-start := by omega
      have later : offset ≤ start+q := by omega
      simp only [if_neg within,trim_bit _ _ _ hq,Nat.testBit_shiftLeft]
      have beforeEnd : start+q-offset<width := by omega
      simp [reach,later, show q-(offset-start)=start+q-offset by omega,trim_bit _ _ _ beforeEnd]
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




private theorem dense_at (k : ℕ) (h : k≤4) (w : ℕ) (ws : List ℕ) :
    lookup (FourthPaged.dense 4 (w::ws)) k =
      FourthPaged.denseCell w (FourthPaged.dense 4 ws) k := by
  simp [FourthPaged.dense,FourthPaged.denseUp,lookup,List.getElem?_range (show k<5 by omega)]

private theorem dense_reach (f : ℕ → ℕ) (ps : List ℕ) (nd : ps.Nodup)
    (k q : ℕ) (within : k≤4) :
    (lookup (FourthPaged.dense 4 (ps.map f)) k).testBit q=true ↔ Reach f ps.toFinset k q := by
  revert nd k q
  induction ps with
  | nil =>
    intro _nd k q within
    cases k with
    | zero =>
      rw [empty_card]
      simp [FourthPaged.dense,lookup,Nat.testBit_one_eq_true_iff_self_eq_zero]
    | succ j =>
      constructor
      · simp [FourthPaged.dense,lookup]
      · rintro ⟨s, sub, card, _⟩
        have empty : s=∅ := Finset.subset_empty.mp (by simpa using sub)
        simp [empty] at card
  | cons p ps ih =>
    intro nd k q within
    have nd' := List.nodup_cons.mp nd
    have fresh : p∉ps.toFinset := by simpa using nd'.1
    rw [List.map_cons,dense_at _ within,List.toFinset_cons]
    cases k with
    | zero =>
      simpa only [FourthPaged.denseCell,empty_card] using ih nd'.2 0 q within
    | succ j =>
      rw [reach_step fresh]
      simp only [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,ih nd'.2 (j+1) q within,
        ih nd'.2 j (q-f p) (by omega : j≤4)]

private def offsetWeight (p : ℕ) : ℕ := p^4 / 240
private def selectedPrimes : List ℕ := [673,661,659,653,647,643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7]
private def census (a n : ℕ) : Bool :=
  (List.range n).all (fun j => selectedPrimes.contains (a+j) || decide (a+j<7 ∨ ¬ (a+j).Prime))

private theorem found {a n p : ℕ} (check : census a n=true)
    (lo : a≤p) (hi : p<a+n) (elig : 7≤p) (prime : p.Prime) : p∈selectedPrimes := by
  unfold census at check
  have point := List.all_eq_true.mp check (p-a) (List.mem_range.mpr (by omega))
  change (selectedPrimes.contains (a+(p-a)) || decide (a+(p-a)<7 ∨ ¬ (a+(p-a)).Prime))=true at point
  rw [show a+(p-a)=p by omega, Bool.or_eq_true, decide_eq_true_eq] at point
  rcases point with included | impossible
  · exact List.contains_iff_mem.mp included
  · rcases impossible with small | notPrime
    · omega
    · exact False.elim (notPrime prime)

private def chunkPrime0 : census 0 32=true := by decide +kernel
private def chunkPrime1 : census 32 32=true := by decide +kernel
private def chunkPrime2 : census 64 32=true := by decide +kernel
private def chunkPrime3 : census 96 32=true := by decide +kernel
private def chunkPrime4 : census 128 32=true := by decide +kernel
private def chunkPrime5 : census 160 32=true := by decide +kernel
private def chunkPrime6 : census 192 32=true := by decide +kernel
private def chunkPrime7 : census 224 32=true := by decide +kernel
private def chunkPrime8 : census 256 32=true := by decide +kernel
private def chunkPrime9 : census 288 32=true := by decide +kernel
private def chunkPrime10 : census 320 32=true := by decide +kernel
private def chunkPrime11 : census 352 32=true := by decide +kernel
private def chunkPrime12 : census 384 32=true := by decide +kernel
private def chunkPrime13 : census 416 32=true := by decide +kernel
private def chunkPrime14 : census 448 32=true := by decide +kernel
private def chunkPrime15 : census 480 32=true := by decide +kernel
private def chunkPrime16 : census 512 32=true := by decide +kernel
private def chunkPrime17 : census 544 32=true := by decide +kernel
private def chunkPrime18 : census 576 32=true := by decide +kernel
private def chunkPrime19 : census 608 32=true := by decide +kernel
private def chunkPrime20 : census 640 32=true := by decide +kernel
private def chunkPrime21 : census 672 3=true := by decide +kernel

private def listedPrime : selectedPrimes.all (fun p => decide (p<675 ∧ 7≤p ∧ p.Prime))=true := by
  decide +kernel

private theorem checkedPrimes : selectedPrimes.toFinset=(range 675).filter (fun p => 7≤p ∧ p.Prime) := by
  apply Finset.ext
  intro p
  constructor
  · intro mem
    have proof := of_decide_eq_true (List.all_eq_true.mp listedPrime p (List.mem_toFinset.mp mem))
    exact mem_filter.mpr ⟨mem_range.mpr proof.1,proof.2⟩
  · intro mem
    obtain ⟨below,elig,prime⟩ := mem_filter.mp mem
    have under := mem_range.mp below
    apply List.mem_toFinset.mpr
    by_cases small0 : p < 32
    · exact found chunkPrime0 (by omega) small0 elig prime
    by_cases small1 : p < 64
    · exact found chunkPrime1 (by omega) small1 elig prime
    by_cases small2 : p < 96
    · exact found chunkPrime2 (by omega) small2 elig prime
    by_cases small3 : p < 128
    · exact found chunkPrime3 (by omega) small3 elig prime
    by_cases small4 : p < 160
    · exact found chunkPrime4 (by omega) small4 elig prime
    by_cases small5 : p < 192
    · exact found chunkPrime5 (by omega) small5 elig prime
    by_cases small6 : p < 224
    · exact found chunkPrime6 (by omega) small6 elig prime
    by_cases small7 : p < 256
    · exact found chunkPrime7 (by omega) small7 elig prime
    by_cases small8 : p < 288
    · exact found chunkPrime8 (by omega) small8 elig prime
    by_cases small9 : p < 320
    · exact found chunkPrime9 (by omega) small9 elig prime
    by_cases small10 : p < 352
    · exact found chunkPrime10 (by omega) small10 elig prime
    by_cases small11 : p < 384
    · exact found chunkPrime11 (by omega) small11 elig prime
    by_cases small12 : p < 416
    · exact found chunkPrime12 (by omega) small12 elig prime
    by_cases small13 : p < 448
    · exact found chunkPrime13 (by omega) small13 elig prime
    by_cases small14 : p < 480
    · exact found chunkPrime14 (by omega) small14 elig prime
    by_cases small15 : p < 512
    · exact found chunkPrime15 (by omega) small15 elig prime
    by_cases small16 : p < 544
    · exact found chunkPrime16 (by omega) small16 elig prime
    by_cases small17 : p < 576
    · exact found chunkPrime17 (by omega) small17 elig prime
    by_cases small18 : p < 608
    · exact found chunkPrime18 (by omega) small18 elig prime
    by_cases small19 : p < 640
    · exact found chunkPrime19 (by omega) small19 elig prime
    by_cases small20 : p < 672
    · exact found chunkPrime20 (by omega) small20 elig prime
    exact found chunkPrime21 (by omega) (by omega) elig prime

private def primesNodup : selectedPrimes.Nodup := by decide +kernel
private def checkedWeights : selectedPrimes.map offsetWeight = [854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private theorem selected_reach (q : ℕ) :
    (lookup (FourthPaged.dense 4 [854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 4).testBit q=true ↔
      ∃ s : Finset ℕ, s ⊆ (range 675).filter (fun p => 7≤p ∧ p.Prime) ∧
        s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q := by
  have h := dense_reach offsetWeight selectedPrimes primesNodup 4 q (le_refl _)
  rw [checkedWeights,checkedPrimes] at h
  exact h

private theorem page_tally (P : ℕ → Prop) (v : Window) (start width total : ℕ)
    (point : ∀ q<width, P (start+q) ↔ (expanded v).testBit (start+q)=true)
    (small : (width+31)/32<4294967295)
    (numeric : FourthWinFast.pop width (slice v.bits v.offset start width)=total) :
    ((range width).filter (fun q => ¬P (start+q))).card=total := by
  rw [Finset.card_filter,← numeric,pop_eq_sum _ _ small]
  unfold missingSum
  apply sum_congr rfl
  intro q hq
  have h := mem_range.mp hq
  have bit := sevenWindowSlice_bit v.bits v.offset start width q h
  change (slice v.bits v.offset start width).testBit q=(expanded v).testBit (start+q) at bit
  rw [bit]
  cases b : (expanded v).testBit (start+q)
  · have absent : ¬P (start+q) := fun h' => by simpa [b] using (point q h).mp h'
    simp [b,absent]
  · have present := (point q h).mpr b
    simp [b,present]

end R149Relation

namespace R149Relation
open Finset FourthWindow FourthQuotientCount
open scoped Classical

private abbrev terminal := FourBand.terminal

private theorem at_point (q : ℕ) (lo : 687865856≤q) (hi : q<696254464) :
    (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 675).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q) q ↔ (expanded terminal).testBit q=true := by
  have bit := FourBand.bounds q lo hi
  exact (selected_reach q).symm.trans (by rw [bit])

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked0 :
    FourthWinFast.pop 4194304 (slice terminal.bits terminal.offset 687865856 4194304)=4172649 :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked1 :
    FourthWinFast.pop 4194304 (slice terminal.bits terminal.offset 692060160 4194304)=4172640 :=
  by decide +kernel

set_option maxRecDepth 8000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2
  let P : ℕ → Prop := (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 675).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q)
  have count0 := page_tally P terminal 687865856 4194304 4172649
    (fun q h => at_point (687865856+q) (by omega) (by omega)) (by decide) checked0
  have count1 := page_tally P terminal 692060160 4194304 4172640
    (fun q h => at_point (692060160+q) (by omega) (by omega)) (by decide) checked1
  have total := tally_join P 687865856 4194304 4194304 692060160 8388608 4172649 4172640 8345289
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans count0
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans count1
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl)
  refine (congrArg Finset.card ?_).trans total
  apply Finset.ext
  intro q
  simp only [mem_filter] <;> rfl

end R149Relation

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := R149Relation.result
