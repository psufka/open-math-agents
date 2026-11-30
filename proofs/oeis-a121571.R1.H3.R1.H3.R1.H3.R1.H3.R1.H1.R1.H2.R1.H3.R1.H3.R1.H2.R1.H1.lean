import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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



def localWeights : List ℕ := [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]


namespace SixBand
open FourthWindow FourthWindowCheckpoint FourthQuotientCount
private def seedLo : List ℕ := [0,0,0,0,0,7342513,205520896]
private def seedHi : List ℕ := [209712953,209714119,209714662,209715010,209715129,209715190,209715200]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def group1 : List Step := [⟨10,[0,0,0,0,0,7342513,205520896],[209710016,209712963,209714129,209714672,209715020,209715139,209715200]⟩,⟨61,[0,0,0,0,0,7342513,205520896],[209706229,209710077,209713024,209714190,209714733,209715081,209715200]⟩,⟨119,[0,0,0,0,0,7342513,205520896],[209698539,209706348,209710196,209713143,209714309,209714852,209715200]⟩,⟨348,[0,0,0,0,0,7342513,205520896],[209687113,209698887,209706696,209710544,209713491,209714657,209715200]⟩,⟨543,[0,0,0,0,0,7342513,205520896],[209673411,209687656,209699430,209707239,209711087,209714034,209715200]⟩,⟨1166,[0,0,0,0,0,7342513,205520896],[209654245,209674577,209688822,209700596,209708405,209712253,209715200]⟩]
private def lo1 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi1 : List ℕ := [209654245,209674577,209688822,209700596,209708405,209712253,209715200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed group1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge1 : run seed group1 = state1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [1166,543,348,119,61,10] lo1 hi1 state1 := by
  have fit : fits seedLo seedHi group1=true := by decide +kernel
  have exactRun := run_exact group1 [] seedLo seedHi seed fit good0
  rw [edge1] at exactRun
  exact exactRun

private def group2 : List Step := [⟨2947,[0,0,0,0,0,7342513,205520896],[209624315,209657192,209677524,209691769,209703543,209711352,209715200]⟩,⟨3848,[0,0,0,0,0,7342513,205520896],[209577674,209628163,209661040,209681372,209695617,209707391,209715200]⟩,⟨7809,[0,0,0,0,0,7342513,205520896],[209527792,209585483,209635972,209668849,209689181,209703426,209715200]⟩,⟨11774,[0,0,0,0,0,7342513,205520896],[209455603,209539566,209597257,209647746,209680623,209700955,209715200]⟩,⟨14245,[0,0,0,0,0,7342513,205520896],[209363966,209469848,209553811,209611502,209661991,209694868,209715200]⟩,⟨20332,[0,0,0,0,0,7342513,205520896],[209265972,209384298,209490180,209574143,209631834,209682323,209715200]⟩,⟨32877,[0,0,0,0,0,7342513,205520896],[209136557,209298849,209417175,209523057,209607020,209664711,209715200]⟩,⟨50489,[0,0,0,0,0,7342513,205520896],[208989303,209187046,209349338,209467664,209573546,209657509,209715200]⟩,⟨57691,[0,0,0,0,0,7342513,205520896],[208785568,209046994,209244737,209407029,209525355,209631237,209715200]⟩,⟨83963,[0,0,0,0,0,7342513,205520896],[208500659,208869531,209130957,209328700,209490992,209609318,209715200]⟩]
private def lo2 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi2 : List ℕ := [208500659,208869531,209130957,209328700,209490992,209609318,209715200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 group2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge2 : run state1 group2 = state2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 := by
  have fit : fits lo1 hi1 group2=true := by decide +kernel
  have exactRun := run_exact group2 [1166,543,348,119,61,10] lo1 hi1 state1 fit good1
  rw [edge2] at exactRun
  exact exactRun

private def group3 : List Step := [⟨105882,[0,0,0,0,0,7342513,205520896],[208172956,208606541,208975413,209236839,209434582,209596874,209715200]⟩,⟨118326,[0,0,0,0,0,7342513,205520896],[207822320,208291282,208724867,209093739,209355165,209552908,209715200]⟩,⟨162292,[0,0,0,0,0,7342513,205520896],[207438447,207984612,208453574,208887159,209256031,209517457,209715200]⟩,⟨197743,[0,0,0,0,0,7342513,205520896],[207048031,207636190,208182355,208651317,209084902,209453774,209715200]⟩,⟨261426,[0,0,0,0,0,7342513,205520896],[206630093,207309457,207897616,208443781,208912743,209346328,209715200]⟩,⟨368872,[0,0,0,0,0,7342513,205520896],[205915029,206998965,207678329,208266488,208812653,209281615,209715200]⟩,⟨433585,[0,0,0,0,0,7342513,205520896],[205121531,206348614,207432550,208111914,208700073,209246238,209715200]⟩,⟨468962,[0,0,0,0,0,7342513,205520896],[204122679,205590493,206817576,207901512,208580876,209169035,209715200]⟩,⟨546165,[0,0,0,0,0,7342513,205520896],[203113423,204668844,206136658,207363741,208447677,209127041,209715200]⟩,⟨588159,[0,0,0,0,0,7342513,205520896],[201647897,203701582,205257003,206724817,207951900,209035836,209715200]⟩]
private def lo3 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi3 : List ℕ := [201647897,203701582,205257003,206724817,207951900,209035836,209715200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 group3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge3 : run state2 group3 = state3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 := by
  have fit : fits lo2 hi2 group3=true := by decide +kernel
  have exactRun := run_exact group3 [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 fit good2
  rw [edge3] at exactRun
  exact exactRun

private def group4 : List Step := [⟨679364,[0,0,0,0,0,7342513,205520896],[200161071,202327261,204380946,205936367,207404181,208631264,209715200]⟩,⟨1083936,[0,0,0,0,0,7342513,205520896],[198713452,201245007,203411197,205464882,207020303,208488117,209715200]⟩,⟨1227083,[0,0,0,0,0,7342513,205520896],[196999236,199940535,202472090,204638280,206691965,208247386,209715200]⟩,⟨1467814,[0,0,0,0,0,7342513,205520896],[195226232,198467050,201408349,203939904,206106094,208159779,209715200]⟩,⟨1555421,[0,0,0,0,0,7342513,205520896],[193049382,196781653,200022471,202963770,205495325,207661515,209715200]⟩,⟨2053685,[0,0,0,0,0,7342513,205520896],[190825460,195103067,198835338,202076156,205017455,207549010,209715200]⟩,⟨2166190,[0,0,0,0,0,7342513,205520896],[188519637,192991650,197269257,201001528,204242346,207183645,209715200]⟩,⟨2531555,[0,0,0,0,0,7342513,205520896],[185505928,191051192,195523205,199800812,203533083,206773901,209715200]⟩,⟨2941299,[0,0,0,0,0,7342513,205520896],[182666027,188447227,193992491,198464504,202742111,206474382,209715200]⟩,⟨3240818,[0,0,0,0,0,7342513,205520896],[179631268,185906845,191688045,197233309,201705322,205982929,209715200]⟩]
private def lo4 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi4 : List ℕ := [179631268,185906845,191688045,197233309,201705322,205982929,209715200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 group4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge4 : run state3 group4 = state4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 := by
  have fit : fits lo3 hi3 group4=true := by decide +kernel
  have exactRun := run_exact group4 [588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 fit good3
  rw [edge4] at exactRun
  exact exactRun

private def group5 : List Step := [⟨3732271,[0,0,0,0,0,7342513,205520896],[176829209,183363539,189639116,195420316,200965580,205437593,209715200]⟩,⟨4277607,[0,0,0,0,0,7342513,205520896],[172847985,181106816,187641146,193916723,199697923,205243187,209715200]⟩,⟨4472013,[0,0,0,0,0,7342513,205520896],[167015942,177319998,185578829,192113159,198388736,204169936,209715200]⟩,⟨5545264,[0,0,0,0,0,7342513,205520896],[161497715,172561206,182865262,191124093,197658423,203934000,209715200]⟩,⟨5781200,[0,0,0,0,0,7342513,205520896],[155820338,167278915,178342406,188646462,196905293,203439623,209715200]⟩]
private def lo5 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi5 : List ℕ := [155820338,167278915,178342406,188646462,196905293,203439623,209715200]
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
  have exactRun := run_exact group5 [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 fit good4
  rw [edge5] at exactRun
  exact exactRun

private def group6 : List Step := [⟨6275577,[0,0,0,0,0,7342513,205520896],[149815517,162095915,173554492,184617983,194922039,203180870,209715200]⟩,⟨6534330,[0,0,0,0,0,7342513,205520896],[142754811,156349847,168630245,180088822,191152313,201456369,209715200]⟩,⟨8258831,[0,0,0,0,0,7342513,205520896],[136957798,151013642,164608678,176889076,188347653,199411144,209715200]⟩]
private def lo6 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi6 : List ℕ := [136957798,151013642,164608678,176889076,188347653,199411144,209715200]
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

private def group7 : List Step := [⟨10304056,[0,0,0,0,0,7342513,205520896],[130723829,147261854,161317698,174912734,187193132,198651709,209715200]⟩,⟨11063491,[0,0,0,0,0,7342513,205520896],[123610360,141787320,158325345,172381189,185976225,198256623,209715200]⟩,⟨11458577,[0,0,0,0,0,7342513,205520896],[115134143,135068937,153245897,169783922,183839766,197434802,209715200]⟩]
private def lo7 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi7 : List ℕ := [115134143,135068937,153245897,169783922,183839766,197434802,209715200]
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

private def group8 : List Step := [⟨12280398,[0,0,0,0,0,7342513,205520896],[105597398,127414541,147349335,165526295,182064320,196120164,209715200]⟩,⟨13595036,[0,0,0,0,0,7342513,205520896],[96719182,119192434,141009577,160944371,179121331,195659356,209715200]⟩,⟨14055844,[0,0,0,0,0,7342513,205520896],[86244445,110775026,133248278,155065421,175000215,193177175,209715200]⟩]
private def lo8 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi8 : List ℕ := [86244445,110775026,133248278,155065421,175000215,193177175,209715200]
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

private def group9 : List Step := [⟨16538025,[0,0,0,0,0,7342513,205520896],[76803972,102782470,127313051,149786303,171603446,191538240,209715200]⟩,⟨18176960,[0,0,0,0,0,7342513,205520896],[68254899,94980932,120959430,145490011,167963263,189780406,209715200]⟩,⟨19934794,[0,0,0,0,0,7342513,205520896],[57481148,88189693,114915726,140894224,165424805,187898057,209715200]⟩]
private def lo9 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi9 : List ℕ := [57481148,88189693,114915726,140894224,165424805,187898057,209715200]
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

private def group10 : List Step := [⟨21817143,[0,0,0,0,0,7342513,205520896],[42286316,79298291,110006836,136732869,162711367,187241948,209715200]⟩,⟨22473252,[0,0,0,0,0,7342513,205520896],[25780602,64759568,101771543,132480088,159206121,185184619,209715200]⟩,⟨24530581,[0,0,0,0,0,7342513,205520896],[10319829,50311183,89290149,126302124,157010669,183736702,209715200]⟩]
private def lo10 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi10 : List ℕ := [10319829,50311183,89290149,126302124,157010669,183736702,209715200]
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

private def group11 : List Step := [⟨25978498,[0,0,0,0,0,7342513,205520896],[0,36298327,76289681,115268647,152280622,182989167,209715200]⟩,⟨26726033,[0,0,0,0,0,7342513,205520896],[0,20949197,63024360,103015714,141994680,179006655,209715200]⟩,⟨30708545,[0,0,0,0,0,7342513,205520896],[0,1642689,51657742,93732905,133724259,172703225,209715200]⟩]
private def lo11 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi11 : List ℕ := [0,1642689,51657742,93732905,133724259,172703225,209715200]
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

private def group12 : List Step := [⟨37011975,[0,0,0,0,0,7342513,205520896],[0,0,38654664,88669717,130744880,170736234,209715200]⟩,⟨38978966,[0,0,0,0,0,7342513,205520896],[0,0,23892306,77633630,127648683,169723846,209715200]⟩,⟨39991354,[0,0,0,0,0,7342513,205520896],[0,0,3473963,63883660,117624984,167640037,209715200]⟩]
private def lo12 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi12 : List ℕ := [0,0,3473963,63883660,117624984,167640037,209715200]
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

private def group13 : List Step := [⟨42075163,[0,0,0,0,0,7342513,205520896],[0,0,0,45549126,105958823,159700147,209715200]⟩,⟨50015053,[0,0,0,0,0,7342513,205520896],[0,0,0,33749664,95564179,155973876,209715200]⟩,⟨53741324,[0,0,0,0,0,7342513,205520896],[0,0,0,22793476,87490988,149305503,209715200]⟩]
private def lo13 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi13 : List ℕ := [0,0,0,22793476,87490988,149305503,209715200]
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

private def group14 : List Step := [⟨60409697,[0,0,0,0,0,7342513,205520896],[0,0,0,13993539,83203173,147900685,209715200]⟩,⟨61814515,[0,0,0,0,0,7342513,205520896],[0,0,0,220026,75808054,145017688,209715200]⟩,⟨64697512,[0,0,0,0,0,7342513,205520896],[0,0,0,0,64917538,140505566,209715200]⟩]
private def lo14 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi14 : List ℕ := [0,0,0,0,64917538,140505566,209715200]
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
private theorem good14 : Exact [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo14 hi14 state14 := by
  have fit : fits lo13 hi13 group14=true := by decide +kernel
  have exactRun := run_exact group14 [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo13 hi13 state13 fit good13
  exact transfer_rows rows14 exactRun

private def group15 : List Step := [⟨69209634,[0,0,0,0,0,7342513,205520896],[0,0,0,0,53473511,134127172,209715200]⟩,⟨75588028,[0,0,0,0,0,7342513,205520896],[0,0,0,0,43091802,129061539,209715200]⟩,⟨80653661,[0,0,0,0,0,7342513,205520896],[0,0,0,0,34088535,123745463,209715200]⟩]
private def lo15 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi15 : List ℕ := [0,0,0,0,34088535,123745463,209715200]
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
private theorem good15 : Exact [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo15 hi15 state15 := by
  have fit : fits lo14 hi14 group15=true := by decide +kernel
  have exactRun := run_exact group15 [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo14 hi14 state14 fit good14
  exact transfer_rows rows15 exactRun

private def group16 : List Step := [⟨85969737,[0,0,0,0,0,7342513,205520896],[0,0,0,0,24649751,120058272,209715200]⟩,⟨89656928,[0,0,0,0,0,7342513,205520896],[0,0,0,0,10804192,114306679,209715200]⟩,⟨95408521,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,106212713,209715200]⟩]
private def lo16 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi16 : List ℕ := [0,0,0,0,0,106212713,209715200]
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
private theorem good16 : Exact [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo16 hi16 state16 := by
  have fit : fits lo15 hi15 group16=true := by decide +kernel
  have exactRun := run_exact group16 [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo15 hi15 state15 fit good15
  exact transfer_rows rows16 exactRun

private def group17 : List Step := [⟨103502487,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,101977860,209715200]⟩,⟨107737340,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,93119646,209715200]⟩,⟨116595554,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,81291597,209715200]⟩]
private def lo17 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi17 : List ℕ := [0,0,0,0,0,81291597,209715200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state17 : Saved := eval% run state16 group17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge17 : run state16 group17 = state17 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good17 : Exact [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo17 hi17 state17 := by
  have fit : fits lo16 hi16 group17=true := by decide +kernel
  have exactRun := run_exact group17 [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo16 hi16 state16 fit good16
  rw [edge17] at exactRun
  exact exactRun

private def group18 : List Step := [⟨128423603,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,78821983,209715200]⟩,⟨130893217,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,65935412,209715200]⟩,⟨143779788,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,63248012,209715200]⟩,⟨146467188,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,54959434,209715200]⟩]
private def lo18 : List ℕ := [0,0,0,0,0,7342513,205520896]
private def hi18 : List ℕ := [0,0,0,0,0,54959434,209715200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state18 : Saved := eval% run state17 group18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge18 : run state17 group18 = state18 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good18 : Exact [146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo18 hi18 state18 := by
  have fit : fits lo17 hi17 group18=true := by decide +kernel
  have exactRun := run_exact group18 [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo17 hi17 state17 fit good17
  rw [edge18] at exactRun
  exact exactRun

private def group19 : List Step := [⟨154755766,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,49241575,209715200]⟩,⟨160473625,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,40369520,209715200]⟩,⟨169345680,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,27973930,209715200]⟩,⟨181741270,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,21526969,209715200]⟩,⟨188188231,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,18239916,209715200]⟩,⟨191475284,[0,0,0,0,0,7342513,205520896],[0,0,0,0,0,11536817,209715200]⟩,⟨198178383,[0,0,0,0,0,0,205520896],[0,0,0,0,0,0,209715200]⟩]
private def lo19 : List ℕ := [0,0,0,0,0,0,205520896]
private def hi19 : List ℕ := [0,0,0,0,0,0,209715200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state19 : Saved := eval% run state18 group19
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge19 : run state18 group19 = state19 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good19 : Exact localWeights lo19 hi19 state19 := by
  have fit : fits lo18 hi18 group19=true := by decide +kernel
  have exactRun := run_exact group19 [146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo18 hi18 state18 fit good18
  rw [edge19] at exactRun
  exact exactRun

abbrev terminal : Window := row (unpack state19) 6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem bounds (q : ℕ) (lo : 205520896≤q) (hi : q<209715200) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 6 localWeights) 6).testBit q :=
  good19 6 (by decide) q lo hi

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
private def selectedPrimes : List ℕ := [467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7]
private def checkedPrimes : selectedPrimes.toFinset=(range 474).filter (fun p => 7≤p ∧ p.Prime) :=
  by decide +kernel
private def primesNodup : selectedPrimes.Nodup := by decide +kernel
private def checkedWeights : selectedPrimes.map offsetWeight = [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private theorem selected_reach (q : ℕ) :
    (lookup (FourthPaged.dense 6 localWeights) 6).testBit q=true ↔
      ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧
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
    FourthWinFast.pop 4194304 (slice terminal.bits terminal.offset 205520896 4194304)=932239 := by decide +kernel

private theorem at_point (q : ℕ) (lower : (205520896 : ℕ)≤q) (upper : q<(209715200 : ℕ)) :
    (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 537).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) q ↔ (expanded terminal).testBit q=true := by
  have membership := restrict_pool 474 537 209715200 q (by decide) (by decide) upper
  have same := SixBand.bounds q lower upper
  have bitIff : (lookup (FourthPaged.dense 6 localWeights) 6).testBit q=true ↔
      (expanded terminal).testBit q=true :=
    ⟨fun yes => same.trans yes,fun yes => same.symm.trans yes⟩
  exact membership.trans ((selected_reach q).symm.trans bitIff)

set_option maxRecDepth 8000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1
  have count := page_tally (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 537).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) terminal 205520896 4194304 932239
    (fun q h => at_point (205520896+q) (by omega) (by omega)) (by decide) popChecked
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [Finset.mem_filter] <;> rfl

end R151Relation

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := R151Relation.result
