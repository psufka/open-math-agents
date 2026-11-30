import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
namespace SixBand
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
  forceWindows ((List.range 7).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤6) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<7 by omega),Option.map_some,Option.getD_some]

def Exact (ws lo hi : List ℕ) (s : Saved) : Prop :=
  ∀ k≤6, ∀ q, limit lo k≤q → q<limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup (FourthPaged.dense 6 ws) k).testBit q

private def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 7).all fun i => decide (
    (limit t.lo i < limit t.hi i → limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i) ∧
    (i<6 → limit t.lo (i+1) < limit t.hi (i+1) → t.weight < limit t.hi (i+1) →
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
  have demand (i : ℕ) (iBound : i≤6) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have current := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have same := old k hk q (current.1.trans lower) (lt_of_lt_of_le upper current.2)
  rw [at_row _ _ _ hk,dense_step 6 _ _ _ hk]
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

private def around (load : ℕ → Window) (t : Step) : ℕ → Window
  | 0 => clip (load 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (load (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (load i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def rankAfter (s : Saved) : List Step → ℕ → Window
  | [], k => row (unpack s) k
  | t::ts, k => around (fun i => rankAfter s ts i) t k

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤6) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤6 := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤6) :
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
    (same : ∀ k≤6, row (unpack s) k = row (unpack t) k)
    (sound : Exact ws lo hi t) : Exact ws lo hi s := by
  intro k hk q lower upper
  rw [same k hk]
  exact sound k hk q lower upper

end SixBand



def localWeights : List ℕ := [603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]


namespace SixBand
open FourthWindow FourthWindowCheckpoint FourthQuotientCount
private def seedLo : List ℕ := [0,0,0,0,0,129298,603979776]
private def seedHi : List ℕ := [608171833,608172999,608173542,608173890,608174009,608174070,608174080]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def group1 : List Step := [⟨10,[0,0,0,0,0,129298,603979776],[608168896,608171843,608173009,608173552,608173900,608174019,608174080]⟩,⟨61,[0,0,0,0,0,129298,603979776],[608165109,608168957,608171904,608173070,608173613,608173961,608174080]⟩,⟨119,[0,0,0,0,0,129298,603979776],[608157419,608165228,608169076,608172023,608173189,608173732,608174080]⟩,⟨348,[0,0,0,0,0,129298,603979776],[608145993,608157767,608165576,608169424,608172371,608173537,608174080]⟩,⟨543,[0,0,0,0,0,129298,603979776],[608132291,608146536,608158310,608166119,608169967,608172914,608174080]⟩,⟨1166,[0,0,0,0,0,129298,603979776],[608113125,608133457,608147702,608159476,608167285,608171133,608174080]⟩,⟨2947,[0,0,0,0,0,129298,603979776],[608083195,608116072,608136404,608150649,608162423,608170232,608174080]⟩]
private def lo1 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi1 : List ℕ := [608083195,608116072,608136404,608150649,608162423,608170232,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed group1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge1 : run seed group1 = state1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [2947,1166,543,348,119,61,10] lo1 hi1 state1 := by
  have fit : fits seedLo seedHi group1=true := by decide +kernel
  have exactRun := run_exact group1 [] seedLo seedHi seed fit good0
  rw [edge1] at exactRun
  exact exactRun

private def group2 : List Step := [⟨3848,[0,0,0,0,0,129298,603979776],[608036554,608087043,608119920,608140252,608154497,608166271,608174080]⟩,⟨7809,[0,0,0,0,0,129298,603979776],[607986672,608044363,608094852,608127729,608148061,608162306,608174080]⟩,⟨11774,[0,0,0,0,0,129298,603979776],[607914483,607998446,608056137,608106626,608139503,608159835,608174080]⟩,⟨14245,[0,0,0,0,0,129298,603979776],[607822846,607928728,608012691,608070382,608120871,608153748,608174080]⟩,⟨20332,[0,0,0,0,0,129298,603979776],[607724852,607843178,607949060,608033023,608090714,608141203,608174080]⟩,⟨32877,[0,0,0,0,0,129298,603979776],[607595437,607757729,607876055,607981937,608065900,608123591,608174080]⟩,⟨50489,[0,0,0,0,0,129298,603979776],[607448183,607645926,607808218,607926544,608032426,608116389,608174080]⟩,⟨57691,[0,0,0,0,0,129298,603979776],[607244448,607505874,607703617,607865909,607984235,608090117,608174080]⟩,⟨83963,[0,0,0,0,0,129298,603979776],[606959539,607328411,607589837,607787580,607949872,608068198,608174080]⟩,⟨105882,[0,0,0,0,0,129298,603979776],[606631836,607065421,607434293,607695719,607893462,608055754,608174080]⟩]
private def lo2 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi2 : List ℕ := [606631836,607065421,607434293,607695719,607893462,608055754,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 group2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge2 : run state1 group2 = state2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 := by
  have fit : fits lo1 hi1 group2=true := by decide +kernel
  have exactRun := run_exact group2 [2947,1166,543,348,119,61,10] lo1 hi1 state1 fit good1
  rw [edge2] at exactRun
  exact exactRun

private def group3 : List Step := [⟨118326,[0,0,0,0,0,129298,603979776],[606281200,606750162,607183747,607552619,607814045,608011788,608174080]⟩,⟨162292,[0,0,0,0,0,129298,603979776],[605897327,606443492,606912454,607346039,607714911,607976337,608174080]⟩,⟨197743,[0,0,0,0,0,129298,603979776],[605506911,606095070,606641235,607110197,607543782,607912654,608174080]⟩,⟨261426,[0,0,0,0,0,129298,603979776],[605088973,605768337,606356496,606902661,607371623,607805208,608174080]⟩,⟨368872,[0,0,0,0,0,129298,603979776],[604373909,605457845,606137209,606725368,607271533,607740495,608174080]⟩,⟨433585,[0,0,0,0,0,129298,603979776],[603580411,604807494,605891430,606570794,607158953,607705118,608174080]⟩,⟨468962,[0,0,0,0,0,129298,603979776],[602581559,604049373,605276456,606360392,607039756,607627915,608174080]⟩,⟨546165,[0,0,0,0,0,129298,603979776],[601572303,603127724,604595538,605822621,606906557,607585921,608174080]⟩,⟨588159,[0,0,0,0,0,129298,603979776],[600106777,602160462,603715883,605183697,606410780,607494716,608174080]⟩,⟨679364,[0,0,0,0,0,129298,603979776],[598619951,600786141,602839826,604395247,605863061,607090144,608174080]⟩]
private def lo3 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi3 : List ℕ := [598619951,600786141,602839826,604395247,605863061,607090144,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 group3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge3 : run state2 group3 = state3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 := by
  have fit : fits lo2 hi2 group3=true := by decide +kernel
  have exactRun := run_exact group3 [105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 fit good2
  rw [edge3] at exactRun
  exact exactRun

private def group4 : List Step := [⟨1083936,[0,0,0,0,0,129298,603979776],[597172332,599703887,601870077,603923762,605479183,606946997,608174080]⟩,⟨1227083,[0,0,0,0,0,129298,603979776],[595458116,598399415,600930970,603097160,605150845,606706266,608174080]⟩,⟨1467814,[0,0,0,0,0,129298,603979776],[593685112,596925930,599867229,602398784,604564974,606618659,608174080]⟩,⟨1555421,[0,0,0,0,0,129298,603979776],[591508262,595240533,598481351,601422650,603954205,606120395,608174080]⟩,⟨2053685,[0,0,0,0,0,129298,603979776],[589284340,593561947,597294218,600535036,603476335,606007890,608174080]⟩,⟨2166190,[0,0,0,0,0,129298,603979776],[586978517,591450530,595728137,599460408,602701226,605642525,608174080]⟩,⟨2531555,[0,0,0,0,0,129298,603979776],[583964808,589510072,593982085,598259692,601991963,605232781,608174080]⟩,⟨2941299,[0,0,0,0,0,129298,603979776],[581124907,586906107,592451371,596923384,601200991,604933262,608174080]⟩,⟨3240818,[0,0,0,0,0,129298,603979776],[578090148,584365725,590146925,595692189,600164202,604441809,608174080]⟩,⟨3732271,[0,0,0,0,0,129298,603979776],[575288089,581822419,588097996,593879196,599424460,603896473,608174080]⟩]
private def lo4 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi4 : List ℕ := [575288089,581822419,588097996,593879196,599424460,603896473,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 group4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge4 : run state3 group4 = state4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 := by
  have fit : fits lo3 hi3 group4=true := by decide +kernel
  have exactRun := run_exact group4 [679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 fit good3
  rw [edge4] at exactRun
  exact exactRun

private def group5 : List Step := [⟨4277607,[0,0,0,0,0,129298,603979776],[571306865,579565696,586100026,592375603,598156803,603702067,608174080]⟩,⟨4472013,[0,0,0,0,0,129298,603979776],[565474822,575778878,584037709,590572039,596847616,602628816,608174080]⟩,⟨5545264,[0,0,0,0,0,129298,603979776],[559956595,571020086,581324142,589582973,596117303,602392880,608174080]⟩,⟨5781200,[0,0,0,0,0,129298,603979776],[554279218,565737795,576801286,587105342,595364173,601898503,608174080]⟩]
private def lo5 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi5 : List ℕ := [554279218,565737795,576801286,587105342,595364173,601898503,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 group5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge5 : run state4 group5 = state5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 := by
  have fit : fits lo4 hi4 group5=true := by decide +kernel
  have exactRun := run_exact group5 [3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 fit good4
  rw [edge5] at exactRun
  exact exactRun

private def group6 : List Step := [⟨6275577,[0,0,0,0,0,129298,603979776],[548274397,560554795,572013372,583076863,593380919,601639750,608174080]⟩,⟨6534330,[0,0,0,0,0,129298,603979776],[541213691,554808727,567089125,578547702,589611193,599915249,608174080]⟩,⟨8258831,[0,0,0,0,0,129298,603979776],[535416678,549472522,563067558,575347956,586806533,597870024,608174080]⟩]
private def lo6 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi6 : List ℕ := [535416678,549472522,563067558,575347956,586806533,597870024,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6 : Saved := eval% run state5 group6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge6 : run state5 group6 = state6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 := by
  have fit : fits lo5 hi5 group6=true := by decide +kernel
  have exactRun := run_exact group6 [5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 fit good5
  rw [edge6] at exactRun
  exact exactRun

private def group7 : List Step := [⟨10304056,[0,0,0,0,0,129298,603979776],[529182709,545720734,559776578,573371614,585652012,597110589,608174080]⟩,⟨11063491,[0,0,0,0,0,129298,603979776],[522069240,540246200,556784225,570840069,584435105,596715503,608174080]⟩,⟨11458577,[0,0,0,0,0,129298,603979776],[513593023,533527817,551704777,568242802,582298646,595893682,608174080]⟩]
private def lo7 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi7 : List ℕ := [513593023,533527817,551704777,568242802,582298646,595893682,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step7Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state6 group7.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step7Rank0Eq : rankPair (rankAfter state6 group7.reverse 0) = step7Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step7Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state6 group7.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step7Rank1Eq : rankPair (rankAfter state6 group7.reverse 1) = step7Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step7Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state6 group7.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step7Rank2Eq : rankPair (rankAfter state6 group7.reverse 2) = step7Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step7Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state6 group7.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step7Rank3Eq : rankPair (rankAfter state6 group7.reverse 3) = step7Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step7Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state6 group7.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step7Rank4Eq : rankPair (rankAfter state6 group7.reverse 4) = step7Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step7Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state6 group7.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step7Rank5Eq : rankPair (rankAfter state6 group7.reverse 5) = step7Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step7Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state6 group7.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step7Rank6Eq : rankPair (rankAfter state6 group7.reverse 6) = step7Rank6 := by decide +kernel
private def state7 : Saved := [step7Rank0,step7Rank1,step7Rank2,step7Rank3,step7Rank4,step7Rank5,step7Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows7 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state7) k = row (unpack (run state6 group7)) k := by
  have point : row (unpack state7) k = rankAfter state6 group7.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step7Rank0.1,step7Rank0.2⟩ : Window) = rankAfter state6 group7.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step7Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step7Rank1.1,step7Rank1.2⟩ : Window) = rankAfter state6 group7.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step7Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step7Rank2.1,step7Rank2.2⟩ : Window) = rankAfter state6 group7.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step7Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step7Rank3.1,step7Rank3.2⟩ : Window) = rankAfter state6 group7.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step7Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step7Rank4.1,step7Rank4.2⟩ : Window) = rankAfter state6 group7.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step7Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step7Rank5.1,step7Rank5.2⟩ : Window) = rankAfter state6 group7.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step7Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step7Rank6.1,step7Rank6.2⟩ : Window) = rankAfter state6 group7.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step7Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state6 group7 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good7 : Exact [11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo7 hi7 state7 := by
  have fit : fits lo6 hi6 group7=true := by decide +kernel
  have exactRun := run_exact group7 [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo6 hi6 state6 fit good6
  exact transfer_rows rows7 exactRun

private def group8 : List Step := [⟨12280398,[0,0,0,0,0,129298,603979776],[504056278,525873421,545808215,563985175,580523200,594579044,608174080]⟩,⟨13595036,[0,0,0,0,0,129298,603979776],[495178062,517651314,539468457,559403251,577580211,594118236,608174080]⟩,⟨14055844,[0,0,0,0,0,129298,603979776],[484703325,509233906,531707158,553524301,573459095,591636055,608174080]⟩]
private def lo8 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi8 : List ℕ := [484703325,509233906,531707158,553524301,573459095,591636055,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step8Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state7 group8.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step8Rank0Eq : rankPair (rankAfter state7 group8.reverse 0) = step8Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step8Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state7 group8.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step8Rank1Eq : rankPair (rankAfter state7 group8.reverse 1) = step8Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step8Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state7 group8.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step8Rank2Eq : rankPair (rankAfter state7 group8.reverse 2) = step8Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step8Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state7 group8.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step8Rank3Eq : rankPair (rankAfter state7 group8.reverse 3) = step8Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step8Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state7 group8.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step8Rank4Eq : rankPair (rankAfter state7 group8.reverse 4) = step8Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step8Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state7 group8.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step8Rank5Eq : rankPair (rankAfter state7 group8.reverse 5) = step8Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step8Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state7 group8.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step8Rank6Eq : rankPair (rankAfter state7 group8.reverse 6) = step8Rank6 := by decide +kernel
private def state8 : Saved := [step8Rank0,step8Rank1,step8Rank2,step8Rank3,step8Rank4,step8Rank5,step8Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows8 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state8) k = row (unpack (run state7 group8)) k := by
  have point : row (unpack state8) k = rankAfter state7 group8.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step8Rank0.1,step8Rank0.2⟩ : Window) = rankAfter state7 group8.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step8Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step8Rank1.1,step8Rank1.2⟩ : Window) = rankAfter state7 group8.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step8Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step8Rank2.1,step8Rank2.2⟩ : Window) = rankAfter state7 group8.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step8Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step8Rank3.1,step8Rank3.2⟩ : Window) = rankAfter state7 group8.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step8Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step8Rank4.1,step8Rank4.2⟩ : Window) = rankAfter state7 group8.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step8Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step8Rank5.1,step8Rank5.2⟩ : Window) = rankAfter state7 group8.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step8Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step8Rank6.1,step8Rank6.2⟩ : Window) = rankAfter state7 group8.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step8Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state7 group8 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good8 : Exact [14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo8 hi8 state8 := by
  have fit : fits lo7 hi7 group8=true := by decide +kernel
  have exactRun := run_exact group8 [11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo7 hi7 state7 fit good7
  exact transfer_rows rows8 exactRun

private def group9 : List Step := [⟨16538025,[0,0,0,0,0,129298,603979776],[475262852,501241350,525771931,548245183,570062326,589997120,608174080]⟩,⟨18176960,[0,0,0,0,0,129298,603979776],[466713779,493439812,519418310,543948891,566422143,588239286,608174080]⟩,⟨19934794,[0,0,0,0,0,129298,603979776],[455940028,486648573,513374606,539353104,563883685,586356937,608174080]⟩]
private def lo9 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi9 : List ℕ := [455940028,486648573,513374606,539353104,563883685,586356937,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step9Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state8 group9.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step9Rank0Eq : rankPair (rankAfter state8 group9.reverse 0) = step9Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step9Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state8 group9.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step9Rank1Eq : rankPair (rankAfter state8 group9.reverse 1) = step9Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step9Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state8 group9.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step9Rank2Eq : rankPair (rankAfter state8 group9.reverse 2) = step9Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step9Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state8 group9.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step9Rank3Eq : rankPair (rankAfter state8 group9.reverse 3) = step9Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step9Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state8 group9.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step9Rank4Eq : rankPair (rankAfter state8 group9.reverse 4) = step9Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step9Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state8 group9.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step9Rank5Eq : rankPair (rankAfter state8 group9.reverse 5) = step9Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step9Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state8 group9.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step9Rank6Eq : rankPair (rankAfter state8 group9.reverse 6) = step9Rank6 := by decide +kernel
private def state9 : Saved := [step9Rank0,step9Rank1,step9Rank2,step9Rank3,step9Rank4,step9Rank5,step9Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows9 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state9) k = row (unpack (run state8 group9)) k := by
  have point : row (unpack state9) k = rankAfter state8 group9.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step9Rank0.1,step9Rank0.2⟩ : Window) = rankAfter state8 group9.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step9Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step9Rank1.1,step9Rank1.2⟩ : Window) = rankAfter state8 group9.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step9Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step9Rank2.1,step9Rank2.2⟩ : Window) = rankAfter state8 group9.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step9Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step9Rank3.1,step9Rank3.2⟩ : Window) = rankAfter state8 group9.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step9Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step9Rank4.1,step9Rank4.2⟩ : Window) = rankAfter state8 group9.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step9Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step9Rank5.1,step9Rank5.2⟩ : Window) = rankAfter state8 group9.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step9Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step9Rank6.1,step9Rank6.2⟩ : Window) = rankAfter state8 group9.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step9Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state8 group9 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good9 : Exact [19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo9 hi9 state9 := by
  have fit : fits lo8 hi8 group9=true := by decide +kernel
  have exactRun := run_exact group9 [14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo8 hi8 state8 fit good8
  exact transfer_rows rows9 exactRun

private def group10 : List Step := [⟨21817143,[0,0,0,0,0,129298,603979776],[440745196,477757171,508465716,535191749,561170247,585700828,608174080]⟩,⟨22473252,[0,0,0,0,0,129298,603979776],[424239482,463218448,500230423,530938968,557665001,583643499,608174080]⟩,⟨24530581,[0,0,0,0,0,129298,603979776],[408778709,448770063,487749029,524761004,555469549,582195582,608174080]⟩]
private def lo10 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi10 : List ℕ := [408778709,448770063,487749029,524761004,555469549,582195582,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step10Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state9 group10.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step10Rank0Eq : rankPair (rankAfter state9 group10.reverse 0) = step10Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step10Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state9 group10.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step10Rank1Eq : rankPair (rankAfter state9 group10.reverse 1) = step10Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step10Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state9 group10.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step10Rank2Eq : rankPair (rankAfter state9 group10.reverse 2) = step10Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step10Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state9 group10.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step10Rank3Eq : rankPair (rankAfter state9 group10.reverse 3) = step10Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step10Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state9 group10.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step10Rank4Eq : rankPair (rankAfter state9 group10.reverse 4) = step10Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step10Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state9 group10.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step10Rank5Eq : rankPair (rankAfter state9 group10.reverse 5) = step10Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step10Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state9 group10.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step10Rank6Eq : rankPair (rankAfter state9 group10.reverse 6) = step10Rank6 := by decide +kernel
private def state10 : Saved := [step10Rank0,step10Rank1,step10Rank2,step10Rank3,step10Rank4,step10Rank5,step10Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows10 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state10) k = row (unpack (run state9 group10)) k := by
  have point : row (unpack state10) k = rankAfter state9 group10.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step10Rank0.1,step10Rank0.2⟩ : Window) = rankAfter state9 group10.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step10Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step10Rank1.1,step10Rank1.2⟩ : Window) = rankAfter state9 group10.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step10Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step10Rank2.1,step10Rank2.2⟩ : Window) = rankAfter state9 group10.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step10Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step10Rank3.1,step10Rank3.2⟩ : Window) = rankAfter state9 group10.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step10Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step10Rank4.1,step10Rank4.2⟩ : Window) = rankAfter state9 group10.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step10Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step10Rank5.1,step10Rank5.2⟩ : Window) = rankAfter state9 group10.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step10Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step10Rank6.1,step10Rank6.2⟩ : Window) = rankAfter state9 group10.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step10Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state9 group10 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good10 : Exact [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo10 hi10 state10 := by
  have fit : fits lo9 hi9 group10=true := by decide +kernel
  have exactRun := run_exact group10 [19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo9 hi9 state9 fit good9
  exact transfer_rows rows10 exactRun

private def group11 : List Step := [⟨25978498,[0,0,0,0,0,129298,603979776],[392682044,434757207,474748561,513727527,550739502,581448047,608174080]⟩,⟨26726033,[0,0,0,0,0,129298,603979776],[369393024,419408077,461483240,501474594,540453560,577465535,608174080]⟩,⟨30708545,[0,0,0,0,0,129298,603979776],[346360245,400101569,450116622,492191785,532183139,571162105,608174080]⟩]
private def lo11 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi11 : List ℕ := [346360245,400101569,450116622,492191785,532183139,571162105,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step11Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state10 group11.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step11Rank0Eq : rankPair (rankAfter state10 group11.reverse 0) = step11Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step11Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state10 group11.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step11Rank1Eq : rankPair (rankAfter state10 group11.reverse 1) = step11Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step11Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state10 group11.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step11Rank2Eq : rankPair (rankAfter state10 group11.reverse 2) = step11Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step11Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state10 group11.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step11Rank3Eq : rankPair (rankAfter state10 group11.reverse 3) = step11Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step11Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state10 group11.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step11Rank4Eq : rankPair (rankAfter state10 group11.reverse 4) = step11Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step11Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state10 group11.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step11Rank5Eq : rankPair (rankAfter state10 group11.reverse 5) = step11Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step11Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state10 group11.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step11Rank6Eq : rankPair (rankAfter state10 group11.reverse 6) = step11Rank6 := by decide +kernel
private def state11 : Saved := [step11Rank0,step11Rank1,step11Rank2,step11Rank3,step11Rank4,step11Rank5,step11Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows11 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state11) k = row (unpack (run state10 group11)) k := by
  have point : row (unpack state11) k = rankAfter state10 group11.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step11Rank0.1,step11Rank0.2⟩ : Window) = rankAfter state10 group11.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step11Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step11Rank1.1,step11Rank1.2⟩ : Window) = rankAfter state10 group11.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step11Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step11Rank2.1,step11Rank2.2⟩ : Window) = rankAfter state10 group11.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step11Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step11Rank3.1,step11Rank3.2⟩ : Window) = rankAfter state10 group11.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step11Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step11Rank4.1,step11Rank4.2⟩ : Window) = rankAfter state10 group11.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step11Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step11Rank5.1,step11Rank5.2⟩ : Window) = rankAfter state10 group11.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step11Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step11Rank6.1,step11Rank6.2⟩ : Window) = rankAfter state10 group11.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step11Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state10 group11 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good11 : Exact [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo11 hi11 state11 := by
  have fit : fits lo10 hi10 group11=true := by decide +kernel
  have exactRun := run_exact group11 [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo10 hi10 state10 fit good10
  exact transfer_rows rows11 exactRun

private def group12 : List Step := [⟨37011975,[0,0,0,0,0,129298,603979776],[322962523,383372220,437113544,487128597,529203760,569195114,608174080]⟩,⟨38978966,[0,0,0,0,0,129298,603979776],[300126974,361941489,422351186,476092510,526107563,568182726,608174080]⟩,⟨39991354,[0,0,0,0,0,129298,603979776],[275420816,340118328,401932843,462342540,516083864,566098917,608174080]⟩]
private def lo12 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi12 : List ℕ := [275420816,340118328,401932843,462342540,516083864,566098917,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step12Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state11 group12.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step12Rank0Eq : rankPair (rankAfter state11 group12.reverse 0) = step12Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step12Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state11 group12.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step12Rank1Eq : rankPair (rankAfter state11 group12.reverse 1) = step12Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step12Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state11 group12.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step12Rank2Eq : rankPair (rankAfter state11 group12.reverse 2) = step12Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step12Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state11 group12.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step12Rank3Eq : rankPair (rankAfter state11 group12.reverse 3) = step12Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step12Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state11 group12.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step12Rank4Eq : rankPair (rankAfter state11 group12.reverse 4) = step12Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step12Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state11 group12.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step12Rank5Eq : rankPair (rankAfter state11 group12.reverse 5) = step12Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step12Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state11 group12.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step12Rank6Eq : rankPair (rankAfter state11 group12.reverse 6) = step12Rank6 := by decide +kernel
private def state12 : Saved := [step12Rank0,step12Rank1,step12Rank2,step12Rank3,step12Rank4,step12Rank5,step12Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows12 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state12) k = row (unpack (run state11 group12)) k := by
  have point : row (unpack state12) k = rankAfter state11 group12.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step12Rank0.1,step12Rank0.2⟩ : Window) = rankAfter state11 group12.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step12Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step12Rank1.1,step12Rank1.2⟩ : Window) = rankAfter state11 group12.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step12Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step12Rank2.1,step12Rank2.2⟩ : Window) = rankAfter state11 group12.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step12Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step12Rank3.1,step12Rank3.2⟩ : Window) = rankAfter state11 group12.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step12Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step12Rank4.1,step12Rank4.2⟩ : Window) = rankAfter state11 group12.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step12Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step12Rank5.1,step12Rank5.2⟩ : Window) = rankAfter state11 group12.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step12Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step12Rank6.1,step12Rank6.2⟩ : Window) = rankAfter state11 group12.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step12Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state11 group12 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good12 : Exact [39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo12 hi12 state12 := by
  have fit : fits lo11 hi11 group12=true := by decide +kernel
  have exactRun := run_exact group12 [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo11 hi11 state11 fit good11
  exact transfer_rows rows12 exactRun

private def group13 : List Step := [⟨42075163,[0,0,0,0,0,129298,603979776],[248286345,317495979,382193491,444008006,504417703,558159027,608174080]⟩,⟨50015053,[0,0,0,0,0,129298,603979776],[222713370,298301398,367511032,432208544,494023059,554432756,608174080]⟩,⟨53741324,[0,0,0,0,0,129298,603979776],[195801033,276454694,352042722,421252356,485949868,547764383,608174080]⟩]
private def lo13 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi13 : List ℕ := [195801033,276454694,352042722,421252356,485949868,547764383,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step13Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state12 group13.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step13Rank0Eq : rankPair (rankAfter state12 group13.reverse 0) = step13Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step13Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state12 group13.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step13Rank1Eq : rankPair (rankAfter state12 group13.reverse 1) = step13Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step13Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state12 group13.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step13Rank2Eq : rankPair (rankAfter state12 group13.reverse 2) = step13Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step13Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state12 group13.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step13Rank3Eq : rankPair (rankAfter state12 group13.reverse 3) = step13Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step13Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state12 group13.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step13Rank4Eq : rankPair (rankAfter state12 group13.reverse 4) = step13Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step13Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state12 group13.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step13Rank5Eq : rankPair (rankAfter state12 group13.reverse 5) = step13Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step13Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state12 group13.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step13Rank6Eq : rankPair (rankAfter state12 group13.reverse 6) = step13Rank6 := by decide +kernel
private def state13 : Saved := [step13Rank0,step13Rank1,step13Rank2,step13Rank3,step13Rank4,step13Rank5,step13Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows13 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state13) k = row (unpack (run state12 group13)) k := by
  have point : row (unpack state13) k = rankAfter state12 group13.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step13Rank0.1,step13Rank0.2⟩ : Window) = rankAfter state12 group13.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step13Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step13Rank1.1,step13Rank1.2⟩ : Window) = rankAfter state12 group13.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step13Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step13Rank2.1,step13Rank2.2⟩ : Window) = rankAfter state12 group13.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step13Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step13Rank3.1,step13Rank3.2⟩ : Window) = rankAfter state12 group13.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step13Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step13Rank4.1,step13Rank4.2⟩ : Window) = rankAfter state12 group13.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step13Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step13Rank5.1,step13Rank5.2⟩ : Window) = rankAfter state12 group13.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step13Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step13Rank6.1,step13Rank6.2⟩ : Window) = rankAfter state12 group13.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step13Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state12 group13 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good13 : Exact [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo13 hi13 state13 := by
  have fit : fits lo12 hi12 group13=true := by decide +kernel
  have exactRun := run_exact group13 [39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo12 hi12 state12 fit good12
  exact transfer_rows rows13 exactRun

private def group14 : List Step := [⟨60409697,[0,0,0,0,0,129298,603979776],[170240993,256210730,336864391,412452419,481662053,546359565,608174080]⟩,⟨61814515,[0,0,0,0,0,129298,603979776],[142398580,232055508,318025245,398678906,474266934,543476568,608174080]⟩]
private def lo14 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi14 : List ℕ := [142398580,232055508,318025245,398678906,474266934,543476568,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step14Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state13 group14.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step14Rank0Eq : rankPair (rankAfter state13 group14.reverse 0) = step14Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step14Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state13 group14.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step14Rank1Eq : rankPair (rankAfter state13 group14.reverse 1) = step14Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step14Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state13 group14.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step14Rank2Eq : rankPair (rankAfter state13 group14.reverse 2) = step14Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step14Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state13 group14.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step14Rank3Eq : rankPair (rankAfter state13 group14.reverse 3) = step14Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step14Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state13 group14.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step14Rank4Eq : rankPair (rankAfter state13 group14.reverse 4) = step14Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step14Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state13 group14.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step14Rank5Eq : rankPair (rankAfter state13 group14.reverse 5) = step14Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step14Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state13 group14.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step14Rank6Eq : rankPair (rankAfter state13 group14.reverse 6) = step14Rank6 := by decide +kernel
private def state14 : Saved := [step14Rank0,step14Rank1,step14Rank2,step14Rank3,step14Rank4,step14Rank5,step14Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows14 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state14) k = row (unpack (run state13 group14)) k := by
  have point : row (unpack state14) k = rankAfter state13 group14.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step14Rank0.1,step14Rank0.2⟩ : Window) = rankAfter state13 group14.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step14Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step14Rank1.1,step14Rank1.2⟩ : Window) = rankAfter state13 group14.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step14Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step14Rank2.1,step14Rank2.2⟩ : Window) = rankAfter state13 group14.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step14Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step14Rank3.1,step14Rank3.2⟩ : Window) = rankAfter state13 group14.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step14Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step14Rank4.1,step14Rank4.2⟩ : Window) = rankAfter state13 group14.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step14Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step14Rank5.1,step14Rank5.2⟩ : Window) = rankAfter state13 group14.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step14Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step14Rank6.1,step14Rank6.2⟩ : Window) = rankAfter state13 group14.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step14Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state13 group14 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good14 : Exact [61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo14 hi14 state14 := by
  have fit : fits lo13 hi13 group14=true := by decide +kernel
  have exactRun := run_exact group14 [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo13 hi13 state13 fit good13
  exact transfer_rows rows14 exactRun

private def group15 : List Step := [⟨64697512,[0,0,0,0,0,129298,603979776],[111687571,207096092,296753020,382722757,463376418,538964446,608174080]⟩,⟨69209634,[0,0,0,0,0,129298,603979776],[77394718,180897205,276305726,365962654,451932391,532586052,608174080]⟩]
private def lo15 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi15 : List ℕ := [77394718,180897205,276305726,365962654,451932391,532586052,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step15Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state14 group15.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step15Rank0Eq : rankPair (rankAfter state14 group15.reverse 0) = step15Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step15Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state14 group15.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step15Rank1Eq : rankPair (rankAfter state14 group15.reverse 1) = step15Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step15Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state14 group15.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step15Rank2Eq : rankPair (rankAfter state14 group15.reverse 2) = step15Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step15Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state14 group15.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step15Rank3Eq : rankPair (rankAfter state14 group15.reverse 3) = step15Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step15Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state14 group15.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step15Rank4Eq : rankPair (rankAfter state14 group15.reverse 4) = step15Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step15Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state14 group15.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step15Rank5Eq : rankPair (rankAfter state14 group15.reverse 5) = step15Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step15Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state14 group15.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step15Rank6Eq : rankPair (rankAfter state14 group15.reverse 6) = step15Rank6 := by decide +kernel
private def state15 : Saved := [step15Rank0,step15Rank1,step15Rank2,step15Rank3,step15Rank4,step15Rank5,step15Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows15 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state15) k = row (unpack (run state14 group15)) k := by
  have point : row (unpack state15) k = rankAfter state14 group15.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step15Rank0.1,step15Rank0.2⟩ : Window) = rankAfter state14 group15.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step15Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step15Rank1.1,step15Rank1.2⟩ : Window) = rankAfter state14 group15.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step15Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step15Rank2.1,step15Rank2.2⟩ : Window) = rankAfter state14 group15.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step15Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step15Rank3.1,step15Rank3.2⟩ : Window) = rankAfter state14 group15.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step15Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step15Rank4.1,step15Rank4.2⟩ : Window) = rankAfter state14 group15.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step15Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step15Rank5.1,step15Rank5.2⟩ : Window) = rankAfter state14 group15.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step15Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step15Rank6.1,step15Rank6.2⟩ : Window) = rankAfter state14 group15.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step15Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state14 group15 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good15 : Exact [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo15 hi15 state15 := by
  have fit : fits lo14 hi14 group15=true := by decide +kernel
  have exactRun := run_exact group15 [61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo14 hi14 state14 fit good14
  exact transfer_rows rows15 exactRun

private def group16 : List Step := [⟨75588028,[0,0,0,0,0,129298,603979776],[45245406,152982746,256485233,351893754,441550682,527520419,608174080]⟩,⟨80653661,[0,0,0,0,0,129298,603979776],[9303513,125899067,233636407,337138894,432547415,522204343,608174080]⟩]
private def lo16 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi16 : List ℕ := [9303513,125899067,233636407,337138894,432547415,522204343,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step16Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state15 group16.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step16Rank0Eq : rankPair (rankAfter state15 group16.reverse 0) = step16Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step16Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state15 group16.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step16Rank1Eq : rankPair (rankAfter state15 group16.reverse 1) = step16Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step16Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state15 group16.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step16Rank2Eq : rankPair (rankAfter state15 group16.reverse 2) = step16Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step16Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state15 group16.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step16Rank3Eq : rankPair (rankAfter state15 group16.reverse 3) = step16Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step16Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state15 group16.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step16Rank4Eq : rankPair (rankAfter state15 group16.reverse 4) = step16Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step16Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state15 group16.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step16Rank5Eq : rankPair (rankAfter state15 group16.reverse 5) = step16Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step16Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state15 group16.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step16Rank6Eq : rankPair (rankAfter state15 group16.reverse 6) = step16Rank6 := by decide +kernel
private def state16 : Saved := [step16Rank0,step16Rank1,step16Rank2,step16Rank3,step16Rank4,step16Rank5,step16Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows16 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state16) k = row (unpack (run state15 group16)) k := by
  have point : row (unpack state16) k = rankAfter state15 group16.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step16Rank0.1,step16Rank0.2⟩ : Window) = rankAfter state15 group16.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step16Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step16Rank1.1,step16Rank1.2⟩ : Window) = rankAfter state15 group16.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step16Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step16Rank2.1,step16Rank2.2⟩ : Window) = rankAfter state15 group16.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step16Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step16Rank3.1,step16Rank3.2⟩ : Window) = rankAfter state15 group16.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step16Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step16Rank4.1,step16Rank4.2⟩ : Window) = rankAfter state15 group16.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step16Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step16Rank5.1,step16Rank5.2⟩ : Window) = rankAfter state15 group16.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step16Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step16Rank6.1,step16Rank6.2⟩ : Window) = rankAfter state15 group16.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step16Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state15 group16 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good16 : Exact [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo16 hi16 state16 := by
  have fit : fits lo15 hi15 group16=true := by decide +kernel
  have exactRun := run_exact group16 [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo15 hi15 state15 fit good15
  exact transfer_rows rows16 exactRun

private def group17 : List Step := [⟨85969737,[0,0,0,0,0,129298,603979776],[0,95273250,211868804,319606144,423108631,518517152,608174080]⟩,⟨89656928,[0,0,0,0,0,129298,603979776],[0,56506575,184930178,301525732,409263072,512765559,608174080]⟩]
private def lo17 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi17 : List ℕ := [0,56506575,184930178,301525732,409263072,512765559,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step17Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state16 group17.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step17Rank0Eq : rankPair (rankAfter state16 group17.reverse 0) = step17Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step17Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state16 group17.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step17Rank1Eq : rankPair (rankAfter state16 group17.reverse 1) = step17Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step17Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state16 group17.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step17Rank2Eq : rankPair (rankAfter state16 group17.reverse 2) = step17Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step17Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state16 group17.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step17Rank3Eq : rankPair (rankAfter state16 group17.reverse 3) = step17Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step17Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state16 group17.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step17Rank4Eq : rankPair (rankAfter state16 group17.reverse 4) = step17Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step17Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state16 group17.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step17Rank5Eq : rankPair (rankAfter state16 group17.reverse 5) = step17Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step17Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state16 group17.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step17Rank6Eq : rankPair (rankAfter state16 group17.reverse 6) = step17Rank6 := by decide +kernel
private def state17 : Saved := [step17Rank0,step17Rank1,step17Rank2,step17Rank3,step17Rank4,step17Rank5,step17Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows17 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state17) k = row (unpack (run state16 group17)) k := by
  have point : row (unpack state17) k = rankAfter state16 group17.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step17Rank0.1,step17Rank0.2⟩ : Window) = rankAfter state16 group17.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step17Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step17Rank1.1,step17Rank1.2⟩ : Window) = rankAfter state16 group17.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step17Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step17Rank2.1,step17Rank2.2⟩ : Window) = rankAfter state16 group17.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step17Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step17Rank3.1,step17Rank3.2⟩ : Window) = rankAfter state16 group17.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step17Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step17Rank4.1,step17Rank4.2⟩ : Window) = rankAfter state16 group17.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step17Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step17Rank5.1,step17Rank5.2⟩ : Window) = rankAfter state16 group17.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step17Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step17Rank6.1,step17Rank6.2⟩ : Window) = rankAfter state16 group17.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step17Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state16 group17 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good17 : Exact [89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo17 hi17 state17 := by
  have fit : fits lo16 hi16 group17=true := by decide +kernel
  have exactRun := run_exact group17 [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo16 hi16 state16 fit good16
  exact transfer_rows rows17 exactRun

private def group18 : List Step := [⟨95408521,[0,0,0,0,0,129298,603979776],[0,21021879,151915096,280338699,396934253,504671593,608174080]⟩,⟨103502487,[0,0,0,0,0,129298,603979776],[0,0,124524366,255417583,383841186,500436740,608174080]⟩]
private def lo18 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi18 : List ℕ := [0,0,124524366,255417583,383841186,500436740,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step18Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state17 group18.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step18Rank0Eq : rankPair (rankAfter state17 group18.reverse 0) = step18Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step18Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state17 group18.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step18Rank1Eq : rankPair (rankAfter state17 group18.reverse 1) = step18Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step18Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state17 group18.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step18Rank2Eq : rankPair (rankAfter state17 group18.reverse 2) = step18Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step18Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state17 group18.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step18Rank3Eq : rankPair (rankAfter state17 group18.reverse 3) = step18Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step18Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state17 group18.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step18Rank4Eq : rankPair (rankAfter state17 group18.reverse 4) = step18Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step18Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state17 group18.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step18Rank5Eq : rankPair (rankAfter state17 group18.reverse 5) = step18Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step18Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state17 group18.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step18Rank6Eq : rankPair (rankAfter state17 group18.reverse 6) = step18Rank6 := by decide +kernel
private def state18 : Saved := [step18Rank0,step18Rank1,step18Rank2,step18Rank3,step18Rank4,step18Rank5,step18Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows18 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state18) k = row (unpack (run state17 group18)) k := by
  have point : row (unpack state18) k = rankAfter state17 group18.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step18Rank0.1,step18Rank0.2⟩ : Window) = rankAfter state17 group18.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step18Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step18Rank1.1,step18Rank1.2⟩ : Window) = rankAfter state17 group18.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step18Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step18Rank2.1,step18Rank2.2⟩ : Window) = rankAfter state17 group18.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step18Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step18Rank3.1,step18Rank3.2⟩ : Window) = rankAfter state17 group18.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step18Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step18Rank4.1,step18Rank4.2⟩ : Window) = rankAfter state17 group18.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step18Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step18Rank5.1,step18Rank5.2⟩ : Window) = rankAfter state17 group18.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step18Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step18Rank6.1,step18Rank6.2⟩ : Window) = rankAfter state17 group18.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step18Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state17 group18 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good18 : Exact [103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo18 hi18 state18 := by
  have fit : fits lo17 hi17 group18=true := by decide +kernel
  have exactRun := run_exact group18 [89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo17 hi17 state17 fit good17
  exact transfer_rows rows18 exactRun

private def group19 : List Step := [⟨107737340,[0,0,0,0,0,129298,603979776],[0,0,88481918,232261706,363154923,491578526,608174080]⟩,⟨116595554,[0,0,0,0,0,129298,603979776],[0,0,58610284,205077472,348857260,479750477,608174080]⟩]
private def lo19 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi19 : List ℕ := [0,0,58610284,205077472,348857260,479750477,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step19Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state18 group19.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step19Rank0Eq : rankPair (rankAfter state18 group19.reverse 0) = step19Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step19Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state18 group19.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step19Rank1Eq : rankPair (rankAfter state18 group19.reverse 1) = step19Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step19Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state18 group19.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step19Rank2Eq : rankPair (rankAfter state18 group19.reverse 2) = step19Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step19Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state18 group19.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step19Rank3Eq : rankPair (rankAfter state18 group19.reverse 3) = step19Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step19Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state18 group19.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step19Rank4Eq : rankPair (rankAfter state18 group19.reverse 4) = step19Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step19Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state18 group19.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step19Rank5Eq : rankPair (rankAfter state18 group19.reverse 5) = step19Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step19Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state18 group19.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step19Rank6Eq : rankPair (rankAfter state18 group19.reverse 6) = step19Rank6 := by decide +kernel
private def state19 : Saved := [step19Rank0,step19Rank1,step19Rank2,step19Rank3,step19Rank4,step19Rank5,step19Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows19 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state19) k = row (unpack (run state18 group19)) k := by
  have point : row (unpack state19) k = rankAfter state18 group19.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step19Rank0.1,step19Rank0.2⟩ : Window) = rankAfter state18 group19.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step19Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step19Rank1.1,step19Rank1.2⟩ : Window) = rankAfter state18 group19.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step19Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step19Rank2.1,step19Rank2.2⟩ : Window) = rankAfter state18 group19.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step19Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step19Rank3.1,step19Rank3.2⟩ : Window) = rankAfter state18 group19.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step19Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step19Rank4.1,step19Rank4.2⟩ : Window) = rankAfter state18 group19.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step19Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step19Rank5.1,step19Rank5.2⟩ : Window) = rankAfter state18 group19.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step19Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step19Rank6.1,step19Rank6.2⟩ : Window) = rankAfter state18 group19.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step19Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state18 group19 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good19 : Exact [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo19 hi19 state19 := by
  have fit : fits lo18 hi18 group19=true := by decide +kernel
  have exactRun := run_exact group19 [103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo18 hi18 state18 fit good18
  exact transfer_rows rows19 exactRun

private def group20 : List Step := [⟨128423603,[0,0,0,0,0,129298,603979776],[0,0,32278121,187033887,333501075,477280863,608174080]⟩,⟨130893217,[0,0,0,0,0,129298,603979776],[0,0,2697713,163171338,317927104,464394292,608174080]⟩]
private def lo20 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi20 : List ℕ := [0,0,2697713,163171338,317927104,464394292,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step20Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state19 group20.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step20Rank0Eq : rankPair (rankAfter state19 group20.reverse 0) = step20Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step20Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state19 group20.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step20Rank1Eq : rankPair (rankAfter state19 group20.reverse 1) = step20Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step20Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state19 group20.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step20Rank2Eq : rankPair (rankAfter state19 group20.reverse 2) = step20Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step20Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state19 group20.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step20Rank3Eq : rankPair (rankAfter state19 group20.reverse 3) = step20Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step20Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state19 group20.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step20Rank4Eq : rankPair (rankAfter state19 group20.reverse 4) = step20Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step20Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state19 group20.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step20Rank5Eq : rankPair (rankAfter state19 group20.reverse 5) = step20Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step20Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state19 group20.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step20Rank6Eq : rankPair (rankAfter state19 group20.reverse 6) = step20Rank6 := by decide +kernel
private def state20 : Saved := [step20Rank0,step20Rank1,step20Rank2,step20Rank3,step20Rank4,step20Rank5,step20Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows20 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state20) k = row (unpack (run state19 group20)) k := by
  have point : row (unpack state20) k = rankAfter state19 group20.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step20Rank0.1,step20Rank0.2⟩ : Window) = rankAfter state19 group20.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step20Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step20Rank1.1,step20Rank1.2⟩ : Window) = rankAfter state19 group20.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step20Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step20Rank2.1,step20Rank2.2⟩ : Window) = rankAfter state19 group20.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step20Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step20Rank3.1,step20Rank3.2⟩ : Window) = rankAfter state19 group20.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step20Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step20Rank4.1,step20Rank4.2⟩ : Window) = rankAfter state19 group20.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step20Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step20Rank5.1,step20Rank5.2⟩ : Window) = rankAfter state19 group20.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step20Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step20Rank6.1,step20Rank6.2⟩ : Window) = rankAfter state19 group20.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step20Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state19 group20 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good20 : Exact [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo20 hi20 state20 := by
  have fit : fits lo19 hi19 group20=true := by decide +kernel
  have exactRun := run_exact group20 [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo19 hi19 state19 fit good19
  exact transfer_rows rows20 exactRun

private def group21 : List Step := [⟨143779788,[0,0,0,0,0,129298,603979776],[0,0,0,146477501,306951126,461706892,608174080]⟩,⟨146467188,[0,0,0,0,0,129298,603979776],[0,0,0,123599009,292944689,453418314,608174080]⟩]
private def lo21 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi21 : List ℕ := [0,0,0,123599009,292944689,453418314,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step21Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state20 group21.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step21Rank0Eq : rankPair (rankAfter state20 group21.reverse 0) = step21Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step21Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state20 group21.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step21Rank1Eq : rankPair (rankAfter state20 group21.reverse 1) = step21Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step21Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state20 group21.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step21Rank2Eq : rankPair (rankAfter state20 group21.reverse 2) = step21Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step21Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state20 group21.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step21Rank3Eq : rankPair (rankAfter state20 group21.reverse 3) = step21Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step21Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state20 group21.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step21Rank4Eq : rankPair (rankAfter state20 group21.reverse 4) = step21Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step21Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state20 group21.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step21Rank5Eq : rankPair (rankAfter state20 group21.reverse 5) = step21Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step21Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state20 group21.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step21Rank6Eq : rankPair (rankAfter state20 group21.reverse 6) = step21Rank6 := by decide +kernel
private def state21 : Saved := [step21Rank0,step21Rank1,step21Rank2,step21Rank3,step21Rank4,step21Rank5,step21Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows21 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state21) k = row (unpack (run state20 group21)) k := by
  have point : row (unpack state21) k = rankAfter state20 group21.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step21Rank0.1,step21Rank0.2⟩ : Window) = rankAfter state20 group21.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step21Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step21Rank1.1,step21Rank1.2⟩ : Window) = rankAfter state20 group21.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step21Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step21Rank2.1,step21Rank2.2⟩ : Window) = rankAfter state20 group21.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step21Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step21Rank3.1,step21Rank3.2⟩ : Window) = rankAfter state20 group21.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step21Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step21Rank4.1,step21Rank4.2⟩ : Window) = rankAfter state20 group21.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step21Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step21Rank5.1,step21Rank5.2⟩ : Window) = rankAfter state20 group21.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step21Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step21Rank6.1,step21Rank6.2⟩ : Window) = rankAfter state20 group21.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step21Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state20 group21 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good21 : Exact [146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo21 hi21 state21 := by
  have fit : fits lo20 hi20 group21=true := by decide +kernel
  have exactRun := run_exact group21 [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo20 hi20 state20 fit good20
  exact transfer_rows rows21 exactRun

private def group22 : List Step := [⟨154755766,[0,0,0,0,0,129298,603979776],[0,0,0,96613505,278354775,447700455,608174080]⟩,⟨160473625,[0,0,0,0,0,129298,603979776],[0,0,0,68898899,257087130,438828400,608174080]⟩]
private def lo22 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi22 : List ℕ := [0,0,0,68898899,257087130,438828400,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step22Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state21 group22.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step22Rank0Eq : rankPair (rankAfter state21 group22.reverse 0) = step22Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step22Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state21 group22.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step22Rank1Eq : rankPair (rankAfter state21 group22.reverse 1) = step22Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step22Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state21 group22.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step22Rank2Eq : rankPair (rankAfter state21 group22.reverse 2) = step22Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step22Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state21 group22.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step22Rank3Eq : rankPair (rankAfter state21 group22.reverse 3) = step22Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step22Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state21 group22.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step22Rank4Eq : rankPair (rankAfter state21 group22.reverse 4) = step22Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step22Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state21 group22.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step22Rank5Eq : rankPair (rankAfter state21 group22.reverse 5) = step22Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step22Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state21 group22.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step22Rank6Eq : rankPair (rankAfter state21 group22.reverse 6) = step22Rank6 := by decide +kernel
private def state22 : Saved := [step22Rank0,step22Rank1,step22Rank2,step22Rank3,step22Rank4,step22Rank5,step22Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows22 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state22) k = row (unpack (run state21 group22)) k := by
  have point : row (unpack state22) k = rankAfter state21 group22.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step22Rank0.1,step22Rank0.2⟩ : Window) = rankAfter state21 group22.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step22Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step22Rank1.1,step22Rank1.2⟩ : Window) = rankAfter state21 group22.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step22Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step22Rank2.1,step22Rank2.2⟩ : Window) = rankAfter state21 group22.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step22Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step22Rank3.1,step22Rank3.2⟩ : Window) = rankAfter state21 group22.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step22Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step22Rank4.1,step22Rank4.2⟩ : Window) = rankAfter state21 group22.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step22Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step22Rank5.1,step22Rank5.2⟩ : Window) = rankAfter state21 group22.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step22Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step22Rank6.1,step22Rank6.2⟩ : Window) = rankAfter state21 group22.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step22Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state21 group22 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good22 : Exact [160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo22 hi22 state22 := by
  have fit : fits lo21 hi21 group22=true := by decide +kernel
  have exactRun := run_exact group22 [146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo21 hi21 state21 fit good21
  exact transfer_rows rows22 exactRun

private def group23 : List Step := [⟨169345680,[0,0,0,0,0,129298,603979776],[0,0,0,46769295,238244579,426432810,608174080]⟩,⟨181741270,[0,0,0,0,0,129298,603979776],[0,0,0,30332182,228510565,419985849,608174080]⟩]
private def lo23 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi23 : List ℕ := [0,0,0,30332182,228510565,419985849,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step23Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state22 group23.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step23Rank0Eq : rankPair (rankAfter state22 group23.reverse 0) = step23Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step23Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state22 group23.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step23Rank1Eq : rankPair (rankAfter state22 group23.reverse 1) = step23Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step23Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state22 group23.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step23Rank2Eq : rankPair (rankAfter state22 group23.reverse 2) = step23Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step23Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state22 group23.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step23Rank3Eq : rankPair (rankAfter state22 group23.reverse 3) = step23Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step23Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state22 group23.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step23Rank4Eq : rankPair (rankAfter state22 group23.reverse 4) = step23Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step23Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state22 group23.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step23Rank5Eq : rankPair (rankAfter state22 group23.reverse 5) = step23Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step23Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state22 group23.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step23Rank6Eq : rankPair (rankAfter state22 group23.reverse 6) = step23Rank6 := by decide +kernel
private def state23 : Saved := [step23Rank0,step23Rank1,step23Rank2,step23Rank3,step23Rank4,step23Rank5,step23Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows23 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state23) k = row (unpack (run state22 group23)) k := by
  have point : row (unpack state23) k = rankAfter state22 group23.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step23Rank0.1,step23Rank0.2⟩ : Window) = rankAfter state22 group23.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step23Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step23Rank1.1,step23Rank1.2⟩ : Window) = rankAfter state22 group23.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step23Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step23Rank2.1,step23Rank2.2⟩ : Window) = rankAfter state22 group23.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step23Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step23Rank3.1,step23Rank3.2⟩ : Window) = rankAfter state22 group23.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step23Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step23Rank4.1,step23Rank4.2⟩ : Window) = rankAfter state22 group23.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step23Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step23Rank5.1,step23Rank5.2⟩ : Window) = rankAfter state22 group23.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step23Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step23Rank6.1,step23Rank6.2⟩ : Window) = rankAfter state22 group23.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step23Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state22 group23 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good23 : Exact [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo23 hi23 state23 := by
  have fit : fits lo22 hi22 group23=true := by decide +kernel
  have exactRun := run_exact group23 [160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo22 hi22 state22 fit good22
  exact transfer_rows rows23 exactRun

private def group24 : List Step := [⟨188188231,[0,0,0,0,0,129298,603979776],[0,0,0,0,218520413,416698796,608174080]⟩,⟨191475284,[0,0,0,0,0,129298,603979776],[0,0,0,0,190649145,409995697,608174080]⟩,⟨198178383,[0,0,0,0,0,129298,603979776],[0,0,0,0,154456134,388827528,608174080]⟩]
private def lo24 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi24 : List ℕ := [0,0,0,0,154456134,388827528,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step24Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state23 group24.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step24Rank0Eq : rankPair (rankAfter state23 group24.reverse 0) = step24Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step24Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state23 group24.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step24Rank1Eq : rankPair (rankAfter state23 group24.reverse 1) = step24Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step24Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state23 group24.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step24Rank2Eq : rankPair (rankAfter state23 group24.reverse 2) = step24Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step24Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state23 group24.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step24Rank3Eq : rankPair (rankAfter state23 group24.reverse 3) = step24Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step24Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state23 group24.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step24Rank4Eq : rankPair (rankAfter state23 group24.reverse 4) = step24Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step24Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state23 group24.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step24Rank5Eq : rankPair (rankAfter state23 group24.reverse 5) = step24Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step24Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state23 group24.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step24Rank6Eq : rankPair (rankAfter state23 group24.reverse 6) = step24Rank6 := by decide +kernel
private def state24 : Saved := [step24Rank0,step24Rank1,step24Rank2,step24Rank3,step24Rank4,step24Rank5,step24Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows24 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state24) k = row (unpack (run state23 group24)) k := by
  have point : row (unpack state24) k = rankAfter state23 group24.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step24Rank0.1,step24Rank0.2⟩ : Window) = rankAfter state23 group24.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step24Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step24Rank1.1,step24Rank1.2⟩ : Window) = rankAfter state23 group24.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step24Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step24Rank2.1,step24Rank2.2⟩ : Window) = rankAfter state23 group24.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step24Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step24Rank3.1,step24Rank3.2⟩ : Window) = rankAfter state23 group24.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step24Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step24Rank4.1,step24Rank4.2⟩ : Window) = rankAfter state23 group24.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step24Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step24Rank5.1,step24Rank5.2⟩ : Window) = rankAfter state23 group24.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step24Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step24Rank6.1,step24Rank6.2⟩ : Window) = rankAfter state23 group24.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step24Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state23 group24 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good24 : Exact [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo24 hi24 state24 := by
  have fit : fits lo23 hi23 group24=true := by decide +kernel
  have exactRun := run_exact group24 [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo23 hi23 state23 fit good23
  exact transfer_rows rows24 exactRun

private def group25 : List Step := [⟨219346552,[0,0,0,0,0,129298,603979776],[0,0,0,0,131635817,373802686,608174080]⟩,⟨234371394,[0,0,0,0,0,129298,603979776],[0,0,0,0,107667636,366007211,608174080]⟩,⟨242166869,[0,0,0,0,0,129298,603979776],[0,0,0,0,83111363,349834505,608174080]⟩]
private def lo25 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi25 : List ℕ := [0,0,0,0,83111363,349834505,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step25Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state24 group25.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step25Rank0Eq : rankPair (rankAfter state24 group25.reverse 0) = step25Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step25Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state24 group25.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step25Rank1Eq : rankPair (rankAfter state24 group25.reverse 1) = step25Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step25Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state24 group25.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step25Rank2Eq : rankPair (rankAfter state24 group25.reverse 2) = step25Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step25Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state24 group25.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step25Rank3Eq : rankPair (rankAfter state24 group25.reverse 3) = step25Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step25Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state24 group25.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step25Rank4Eq : rankPair (rankAfter state24 group25.reverse 4) = step25Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step25Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state24 group25.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step25Rank5Eq : rankPair (rankAfter state24 group25.reverse 5) = step25Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step25Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state24 group25.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step25Rank6Eq : rankPair (rankAfter state24 group25.reverse 6) = step25Rank6 := by decide +kernel
private def state25 : Saved := [step25Rank0,step25Rank1,step25Rank2,step25Rank3,step25Rank4,step25Rank5,step25Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows25 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state25) k = row (unpack (run state24 group25)) k := by
  have point : row (unpack state25) k = rankAfter state24 group25.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step25Rank0.1,step25Rank0.2⟩ : Window) = rankAfter state24 group25.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step25Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step25Rank1.1,step25Rank1.2⟩ : Window) = rankAfter state24 group25.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step25Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step25Rank2.1,step25Rank2.2⟩ : Window) = rankAfter state24 group25.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step25Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step25Rank3.1,step25Rank3.2⟩ : Window) = rankAfter state24 group25.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step25Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step25Rank4.1,step25Rank4.2⟩ : Window) = rankAfter state24 group25.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step25Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step25Rank5.1,step25Rank5.2⟩ : Window) = rankAfter state24 group25.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step25Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step25Rank6.1,step25Rank6.2⟩ : Window) = rankAfter state24 group25.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step25Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state24 group25 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good25 : Exact [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo25 hi25 state25 := by
  have fit : fits lo24 hi24 group25=true := by decide +kernel
  have exactRun := run_exact group25 [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo24 hi24 state24 fit good24
  exact transfer_rows rows25 exactRun

private def group26 : List Step := [⟨258339575,[0,0,0,0,0,129298,603979776],[0,0,0,0,61771919,341450938,608174080]⟩,⟨266723142,[0,0,0,0,0,129298,603979776],[0,0,0,0,21494159,328495061,608174080]⟩,⟨279679019,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,301173178,608174080]⟩]
private def lo26 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi26 : List ℕ := [0,0,0,0,0,301173178,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step26Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state25 group26.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step26Rank0Eq : rankPair (rankAfter state25 group26.reverse 0) = step26Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step26Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state25 group26.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step26Rank1Eq : rankPair (rankAfter state25 group26.reverse 1) = step26Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step26Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state25 group26.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step26Rank2Eq : rankPair (rankAfter state25 group26.reverse 2) = step26Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step26Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state25 group26.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step26Rank3Eq : rankPair (rankAfter state25 group26.reverse 3) = step26Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step26Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state25 group26.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step26Rank4Eq : rankPair (rankAfter state25 group26.reverse 4) = step26Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step26Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state25 group26.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step26Rank5Eq : rankPair (rankAfter state25 group26.reverse 5) = step26Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step26Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state25 group26.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step26Rank6Eq : rankPair (rankAfter state25 group26.reverse 6) = step26Rank6 := by decide +kernel
private def state26 : Saved := [step26Rank0,step26Rank1,step26Rank2,step26Rank3,step26Rank4,step26Rank5,step26Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows26 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state26) k = row (unpack (run state25 group26)) k := by
  have point : row (unpack state26) k = rankAfter state25 group26.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step26Rank0.1,step26Rank0.2⟩ : Window) = rankAfter state25 group26.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step26Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step26Rank1.1,step26Rank1.2⟩ : Window) = rankAfter state25 group26.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step26Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step26Rank2.1,step26Rank2.2⟩ : Window) = rankAfter state25 group26.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step26Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step26Rank3.1,step26Rank3.2⟩ : Window) = rankAfter state25 group26.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step26Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step26Rank4.1,step26Rank4.2⟩ : Window) = rankAfter state25 group26.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step26Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step26Rank5.1,step26Rank5.2⟩ : Window) = rankAfter state25 group26.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step26Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step26Rank6.1,step26Rank6.2⟩ : Window) = rankAfter state25 group26.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step26Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state25 group26 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good26 : Exact [279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo26 hi26 state26 := by
  have fit : fits lo25 hi25 group26=true := by decide +kernel
  have exactRun := run_exact group26 [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo25 hi25 state25 fit good25
  exact transfer_rows rows26 exactRun

private def group27 : List Step := [⟨307000902,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,296431939,608174080]⟩,⟨311742141,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,251248381,608174080]⟩,⟨356925699,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,235148973,608174080]⟩]
private def lo27 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi27 : List ℕ := [0,0,0,0,0,235148973,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step27Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state26 group27.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step27Rank0Eq : rankPair (rankAfter state26 group27.reverse 0) = step27Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step27Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state26 group27.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step27Rank1Eq : rankPair (rankAfter state26 group27.reverse 1) = step27Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step27Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state26 group27.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step27Rank2Eq : rankPair (rankAfter state26 group27.reverse 2) = step27Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step27Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state26 group27.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step27Rank3Eq : rankPair (rankAfter state26 group27.reverse 3) = step27Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step27Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state26 group27.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step27Rank4Eq : rankPair (rankAfter state26 group27.reverse 4) = step27Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step27Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state26 group27.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step27Rank5Eq : rankPair (rankAfter state26 group27.reverse 5) = step27Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step27Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state26 group27.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step27Rank6Eq : rankPair (rankAfter state26 group27.reverse 6) = step27Rank6 := by decide +kernel
private def state27 : Saved := [step27Rank0,step27Rank1,step27Rank2,step27Rank3,step27Rank4,step27Rank5,step27Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows27 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state27) k = row (unpack (run state26 group27)) k := by
  have point : row (unpack state27) k = rankAfter state26 group27.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step27Rank0.1,step27Rank0.2⟩ : Window) = rankAfter state26 group27.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step27Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step27Rank1.1,step27Rank1.2⟩ : Window) = rankAfter state26 group27.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step27Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step27Rank2.1,step27Rank2.2⟩ : Window) = rankAfter state26 group27.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step27Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step27Rank3.1,step27Rank3.2⟩ : Window) = rankAfter state26 group27.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step27Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step27Rank4.1,step27Rank4.2⟩ : Window) = rankAfter state26 group27.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step27Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step27Rank5.1,step27Rank5.2⟩ : Window) = rankAfter state26 group27.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step27Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step27Rank6.1,step27Rank6.2⟩ : Window) = rankAfter state26 group27.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step27Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state26 group27 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good27 : Exact [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo27 hi27 state27 := by
  have fit : fits lo26 hi26 group27=true := by decide +kernel
  have exactRun := run_exact group27 [279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo26 hi26 state26 fit good26
  exact transfer_rows rows27 exactRun

private def group28 : List Step := [⟨373025107,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,207113905,608174080]⟩,⟨401060175,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,189551801,608174080]⟩,⟨418622279,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,171419142,608174080]⟩]
private def lo28 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi28 : List ℕ := [0,0,0,0,0,171419142,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step28Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state27 group28.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step28Rank0Eq : rankPair (rankAfter state27 group28.reverse 0) = step28Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step28Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state27 group28.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step28Rank1Eq : rankPair (rankAfter state27 group28.reverse 1) = step28Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step28Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state27 group28.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step28Rank2Eq : rankPair (rankAfter state27 group28.reverse 2) = step28Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step28Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state27 group28.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step28Rank3Eq : rankPair (rankAfter state27 group28.reverse 3) = step28Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step28Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state27 group28.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step28Rank4Eq : rankPair (rankAfter state27 group28.reverse 4) = step28Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step28Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state27 group28.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step28Rank5Eq : rankPair (rankAfter state27 group28.reverse 5) = step28Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step28Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state27 group28.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step28Rank6Eq : rankPair (rankAfter state27 group28.reverse 6) = step28Rank6 := by decide +kernel
private def state28 : Saved := [step28Rank0,step28Rank1,step28Rank2,step28Rank3,step28Rank4,step28Rank5,step28Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows28 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state28) k = row (unpack (run state27 group28)) k := by
  have point : row (unpack state28) k = rankAfter state27 group28.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step28Rank0.1,step28Rank0.2⟩ : Window) = rankAfter state27 group28.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step28Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step28Rank1.1,step28Rank1.2⟩ : Window) = rankAfter state27 group28.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step28Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step28Rank2.1,step28Rank2.2⟩ : Window) = rankAfter state27 group28.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step28Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step28Rank3.1,step28Rank3.2⟩ : Window) = rankAfter state27 group28.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step28Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step28Rank4.1,step28Rank4.2⟩ : Window) = rankAfter state27 group28.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step28Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step28Rank5.1,step28Rank5.2⟩ : Window) = rankAfter state27 group28.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step28Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step28Rank6.1,step28Rank6.2⟩ : Window) = rankAfter state27 group28.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step28Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state27 group28 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good28 : Exact [418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo28 hi28 state28 := by
  have fit : fits lo27 hi27 group28=true := by decide +kernel
  have exactRun := run_exact group28 [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo27 hi27 state27 fit good27
  exact transfer_rows rows28 exactRun

private def group29 : List Step := [⟨436754938,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,165246023,608174080]⟩,⟨442928057,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,146333584,608174080]⟩,⟨461840496,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,113474931,608174080]⟩]
private def lo29 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi29 : List ℕ := [0,0,0,0,0,113474931,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step29Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state28 group29.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step29Rank0Eq : rankPair (rankAfter state28 group29.reverse 0) = step29Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step29Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state28 group29.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step29Rank1Eq : rankPair (rankAfter state28 group29.reverse 1) = step29Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step29Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state28 group29.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step29Rank2Eq : rankPair (rankAfter state28 group29.reverse 2) = step29Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step29Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state28 group29.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step29Rank3Eq : rankPair (rankAfter state28 group29.reverse 3) = step29Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step29Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state28 group29.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step29Rank4Eq : rankPair (rankAfter state28 group29.reverse 4) = step29Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step29Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state28 group29.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step29Rank5Eq : rankPair (rankAfter state28 group29.reverse 5) = step29Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step29Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state28 group29.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step29Rank6Eq : rankPair (rankAfter state28 group29.reverse 6) = step29Rank6 := by decide +kernel
private def state29 : Saved := [step29Rank0,step29Rank1,step29Rank2,step29Rank3,step29Rank4,step29Rank5,step29Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows29 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state29) k = row (unpack (run state28 group29)) k := by
  have point : row (unpack state29) k = rankAfter state28 group29.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step29Rank0.1,step29Rank0.2⟩ : Window) = rankAfter state28 group29.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step29Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step29Rank1.1,step29Rank1.2⟩ : Window) = rankAfter state28 group29.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step29Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step29Rank2.1,step29Rank2.2⟩ : Window) = rankAfter state28 group29.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step29Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step29Rank3.1,step29Rank3.2⟩ : Window) = rankAfter state28 group29.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step29Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step29Rank4.1,step29Rank4.2⟩ : Window) = rankAfter state28 group29.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step29Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step29Rank5.1,step29Rank5.2⟩ : Window) = rankAfter state28 group29.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step29Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step29Rank6.1,step29Rank6.2⟩ : Window) = rankAfter state28 group29.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step29Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state28 group29 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good29 : Exact [461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo29 hi29 state29 := by
  have fit : fits lo28 hi28 group29=true := by decide +kernel
  have exactRun := run_exact group29 [418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo28 hi28 state28 fit good28
  exact transfer_rows rows29 exactRun

private def group30 : List Step := [⟨494699149,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,92936500,608174080]⟩,⟨515237580,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,71765090,608174080]⟩,⟨536408990,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,64565070,608174080]⟩]
private def lo30 : List ℕ := [0,0,0,0,0,129298,603979776]
private def hi30 : List ℕ := [0,0,0,0,0,64565070,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state30 : Saved := eval% run state29 group30
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge30 : run state29 group30 = state30 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good30 : Exact [536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo30 hi30 state30 := by
  have fit : fits lo29 hi29 group30=true := by decide +kernel
  have exactRun := run_exact group30 [461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo29 hi29 state29 fit good29
  rw [edge30] at exactRun
  exact exactRun

private def group31 : List Step := [⟨543609010,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,42529640,608174080]⟩,⟨565644440,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,19830991,608174080]⟩,⟨588343089,[0,0,0,0,0,129298,603979776],[0,0,0,0,0,4323602,608174080]⟩,⟨603850478,[0,0,0,0,0,0,603979776],[0,0,0,0,0,0,608174080]⟩]
private def lo31 : List ℕ := [0,0,0,0,0,0,603979776]
private def hi31 : List ℕ := [0,0,0,0,0,0,608174080]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state31 : Saved := eval% run state30 group31
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge31 : run state30 group31 = state31 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good31 : Exact localWeights lo31 hi31 state31 := by
  have fit : fits lo30 hi30 group31=true := by decide +kernel
  have exactRun := run_exact group31 [536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo30 hi30 state30 fit good30
  rw [edge31] at exactRun
  exact exactRun

abbrev terminal : Window := row (unpack state31) 6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem bounds (q : ℕ) (lo : 603979776≤q) (hi : q<608174080) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 6 localWeights) 6).testBit q :=
  good31 6 (by decide) q lo hi

end SixBand


namespace R151Relation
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




private theorem dense_at (k : ℕ) (h : k≤6) (w : ℕ) (ws : List ℕ) :
    lookup (FourthPaged.dense 6 (w::ws)) k =
      FourthPaged.denseCell w (FourthPaged.dense 6 ws) k := by
  simp [FourthPaged.dense,FourthPaged.denseUp,lookup,List.getElem?_range (show k<7 by omega)]

private theorem dense_reach (f : ℕ → ℕ) (ps : List ℕ) (nd : ps.Nodup)
    (k q : ℕ) (within : k≤6) :
    (lookup (FourthPaged.dense 6 (ps.map f)) k).testBit q=true ↔ Reach f ps.toFinset k q := by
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
        ih nd'.2 j (q-f p) (by omega : j≤6)]

private def offsetWeight (p : ℕ) : ℕ := p^4 / 240
private def selectedPrimes : List ℕ := [617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7]
private def checkedPrimes : selectedPrimes.toFinset=(range 619).filter (fun p => 7≤p ∧ p.Prime) :=
  by decide +kernel
private def primesNodup : selectedPrimes.Nodup := by decide +kernel
private def checkedWeights : selectedPrimes.map offsetWeight = [603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private theorem selected_reach (q : ℕ) :
    (lookup (FourthPaged.dense 6 localWeights) 6).testBit q=true ↔
      ∃ s : Finset ℕ, s ⊆ (range 619).filter (fun p => 7≤p ∧ p.Prime) ∧
        s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q := by
  have h := dense_reach offsetWeight selectedPrimes primesNodup 6 q (le_refl _)
  have weightsMatch : selectedPrimes.map offsetWeight = localWeights := checkedWeights
  rw [weightsMatch,checkedPrimes] at h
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

end R151Relation

namespace R151Relation
open Finset FourthWindow FourthQuotientCount
open scoped Classical

private theorem restrict_pool (localCut globalCut cap q : ℕ)
    (smaller : localCut≤globalCut) (guard : cap≤localCut^4/240) (inside : q<cap) :
    (∃ s : Finset ℕ, s ⊆ (range globalCut).filter (fun p => 7≤p ∧ p.Prime) ∧
      s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) ↔
    (∃ s : Finset ℕ, s ⊆ (range localCut).filter (fun p => 7≤p ∧ p.Prime) ∧
      s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) := by
  constructor
  · rintro ⟨s,sub,card,total⟩
    refine ⟨s,?_,card,total⟩
    intro p hp
    have prime := (mem_filter.mp (sub hp)).2
    have small : p<localCut := by
      by_contra! big
      have size : localCut^4/240 ≤ p^4/240 :=
        Nat.div_le_div_right (Nat.pow_le_pow_left big 4)
      have part := Finset.single_le_sum (s:=s) (f:=fun n : ℕ => n^4/240)
        (fun i _ => Nat.zero_le _) hp
      rw [total] at part
      omega
    exact mem_filter.mpr ⟨mem_range.mpr small,prime⟩
  · rintro ⟨s,sub,card,total⟩
    refine ⟨s,?_,card,total⟩
    intro p hp
    obtain ⟨inRange,prime⟩ := mem_filter.mp (sub hp)
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp inRange).trans_le smaller),prime⟩

private abbrev terminal := SixBand.terminal

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def popChecked :
    FourthWinFast.pop 4194304 (slice terminal.bits terminal.offset 603979776 4194304)=594600 := by decide +kernel

private theorem at_point (q : ℕ) (lower : (603979776 : ℕ)≤q) (upper : q<(608174080 : ℕ)) :
    (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 637).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) q ↔ (expanded terminal).testBit q=true := by
  have membership := restrict_pool 619 637 608174080 q (by decide) (by decide) upper
  have same := SixBand.bounds q lower upper
  have bitIff : (lookup (FourthPaged.dense 6 localWeights) 6).testBit q=true ↔
      (expanded terminal).testBit q=true :=
    ⟨fun yes => same.trans yes,fun yes => same.symm.trans yes⟩
  exact membership.trans ((selected_reach q).symm.trans bitIff)

set_option maxRecDepth 8000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3
  have count := page_tally (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 637).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) terminal 603979776 4194304 594600
    (fun q h => at_point (603979776+q) (by omega) (by omega)) (by decide) popChecked
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [Finset.mem_filter] <;> rfl

end R151Relation

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := R151Relation.result
