import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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



def localWeights : List ℕ := [660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]


namespace SixBand
open FourthWindow FourthWindowCheckpoint FourthQuotientCount
private def seedLo : List ℕ := [0,0,0,0,0,31509402,692060160]
private def seedHi : List ℕ := [696252217,696253383,696253926,696254274,696254393,696254454,696254464]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def group1 : List Step := [⟨10,[0,0,0,0,0,31509402,692060160],[696249280,696252227,696253393,696253936,696254284,696254403,696254464]⟩]
private def lo1 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi1 : List ℕ := [696249280,696252227,696253393,696253936,696254284,696254403,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed group1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge1 : run seed group1 = state1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [10] lo1 hi1 state1 := by
  have fit : fits seedLo seedHi group1=true := by decide +kernel
  have exactRun := run_exact group1 [] seedLo seedHi seed fit good0
  rw [edge1] at exactRun
  exact exactRun

private def group2 : List Step := [⟨61,[0,0,0,0,0,31509402,692060160],[696245493,696249341,696252288,696253454,696253997,696254345,696254464]⟩,⟨119,[0,0,0,0,0,31509402,692060160],[696237803,696245612,696249460,696252407,696253573,696254116,696254464]⟩,⟨348,[0,0,0,0,0,31509402,692060160],[696226377,696238151,696245960,696249808,696252755,696253921,696254464]⟩,⟨543,[0,0,0,0,0,31509402,692060160],[696212675,696226920,696238694,696246503,696250351,696253298,696254464]⟩,⟨1166,[0,0,0,0,0,31509402,692060160],[696193509,696213841,696228086,696239860,696247669,696251517,696254464]⟩,⟨2947,[0,0,0,0,0,31509402,692060160],[696163579,696196456,696216788,696231033,696242807,696250616,696254464]⟩,⟨3848,[0,0,0,0,0,31509402,692060160],[696116938,696167427,696200304,696220636,696234881,696246655,696254464]⟩,⟨7809,[0,0,0,0,0,31509402,692060160],[696067056,696124747,696175236,696208113,696228445,696242690,696254464]⟩,⟨11774,[0,0,0,0,0,31509402,692060160],[695994867,696078830,696136521,696187010,696219887,696240219,696254464]⟩,⟨14245,[0,0,0,0,0,31509402,692060160],[695903230,696009112,696093075,696150766,696201255,696234132,696254464]⟩]
private def lo2 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi2 : List ℕ := [695903230,696009112,696093075,696150766,696201255,696234132,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 group2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge2 : run state1 group2 = state2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 := by
  have fit : fits lo1 hi1 group2=true := by decide +kernel
  have exactRun := run_exact group2 [10] lo1 hi1 state1 fit good1
  rw [edge2] at exactRun
  exact exactRun

private def group3 : List Step := [⟨20332,[0,0,0,0,0,31509402,692060160],[695805236,695923562,696029444,696113407,696171098,696221587,696254464]⟩,⟨32877,[0,0,0,0,0,31509402,692060160],[695675821,695838113,695956439,696062321,696146284,696203975,696254464]⟩,⟨50489,[0,0,0,0,0,31509402,692060160],[695528567,695726310,695888602,696006928,696112810,696196773,696254464]⟩,⟨57691,[0,0,0,0,0,31509402,692060160],[695324832,695586258,695784001,695946293,696064619,696170501,696254464]⟩,⟨83963,[0,0,0,0,0,31509402,692060160],[695039923,695408795,695670221,695867964,696030256,696148582,696254464]⟩,⟨105882,[0,0,0,0,0,31509402,692060160],[694712220,695145805,695514677,695776103,695973846,696136138,696254464]⟩,⟨118326,[0,0,0,0,0,31509402,692060160],[694361584,694830546,695264131,695633003,695894429,696092172,696254464]⟩,⟨162292,[0,0,0,0,0,31509402,692060160],[693977711,694523876,694992838,695426423,695795295,696056721,696254464]⟩,⟨197743,[0,0,0,0,0,31509402,692060160],[693587295,694175454,694721619,695190581,695624166,695993038,696254464]⟩,⟨261426,[0,0,0,0,0,31509402,692060160],[693169357,693848721,694436880,694983045,695452007,695885592,696254464]⟩]
private def lo3 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi3 : List ℕ := [693169357,693848721,694436880,694983045,695452007,695885592,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 group3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge3 : run state2 group3 = state3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 := by
  have fit : fits lo2 hi2 group3=true := by decide +kernel
  have exactRun := run_exact group3 [14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo2 hi2 state2 fit good2
  rw [edge3] at exactRun
  exact exactRun

private def group4 : List Step := [⟨368872,[0,0,0,0,0,31509402,692060160],[692454293,693538229,694217593,694805752,695351917,695820879,696254464]⟩,⟨433585,[0,0,0,0,0,31509402,692060160],[691660795,692887878,693971814,694651178,695239337,695785502,696254464]⟩,⟨468962,[0,0,0,0,0,31509402,692060160],[690661943,692129757,693356840,694440776,695120140,695708299,696254464]⟩,⟨546165,[0,0,0,0,0,31509402,692060160],[689652687,691208108,692675922,693903005,694986941,695666305,696254464]⟩,⟨588159,[0,0,0,0,0,31509402,692060160],[688187161,690240846,691796267,693264081,694491164,695575100,696254464]⟩,⟨679364,[0,0,0,0,0,31509402,692060160],[686700335,688866525,690920210,692475631,693943445,695170528,696254464]⟩,⟨1083936,[0,0,0,0,0,31509402,692060160],[685252716,687784271,689950461,692004146,693559567,695027381,696254464]⟩,⟨1227083,[0,0,0,0,0,31509402,692060160],[683538500,686479799,689011354,691177544,693231229,694786650,696254464]⟩,⟨1467814,[0,0,0,0,0,31509402,692060160],[681765496,685006314,687947613,690479168,692645358,694699043,696254464]⟩,⟨1555421,[0,0,0,0,0,31509402,692060160],[679588646,683320917,686561735,689503034,692034589,694200779,696254464]⟩]
private def lo4 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi4 : List ℕ := [679588646,683320917,686561735,689503034,692034589,694200779,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 group4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge4 : run state3 group4 = state4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 := by
  have fit : fits lo3 hi3 group4=true := by decide +kernel
  have exactRun := run_exact group4 [261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo3 hi3 state3 fit good3
  rw [edge4] at exactRun
  exact exactRun

private def group5 : List Step := [⟨2053685,[0,0,0,0,0,31509402,692060160],[677364724,681642331,685374602,688615420,691556719,694088274,696254464]⟩,⟨2166190,[0,0,0,0,0,31509402,692060160],[675058901,679530914,683808521,687540792,690781610,693722909,696254464]⟩,⟨2531555,[0,0,0,0,0,31509402,692060160],[672045192,677590456,682062469,686340076,690072347,693313165,696254464]⟩,⟨2941299,[0,0,0,0,0,31509402,692060160],[669205291,674986491,680531755,685003768,689281375,693013646,696254464]⟩,⟨3240818,[0,0,0,0,0,31509402,692060160],[666170532,672446109,678227309,683772573,688244586,692522193,696254464]⟩,⟨3732271,[0,0,0,0,0,31509402,692060160],[663368473,669902803,676178380,681959580,687504844,691976857,696254464]⟩,⟨4277607,[0,0,0,0,0,31509402,692060160],[659387249,667646080,674180410,680455987,686237187,691782451,696254464]⟩,⟨4472013,[0,0,0,0,0,31509402,692060160],[653555206,663859262,672118093,678652423,684928000,690709200,696254464]⟩,⟨5545264,[0,0,0,0,0,31509402,692060160],[648036979,659100470,669404526,677663357,684197687,690473264,696254464]⟩]
private def lo5 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi5 : List ℕ := [648036979,659100470,669404526,677663357,684197687,690473264,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 group5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge5 : run state4 group5 = state5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 := by
  have fit : fits lo4 hi4 group5=true := by decide +kernel
  have exactRun := run_exact group5 [1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo4 hi4 state4 fit good4
  rw [edge5] at exactRun
  exact exactRun

private def group6 : List Step := [⟨5781200,[0,0,0,0,0,31509402,692060160],[642359602,653818179,664881670,675185726,683444557,689978887,696254464]⟩,⟨6275577,[0,0,0,0,0,31509402,692060160],[636354781,648635179,660093756,671157247,681461303,689720134,696254464]⟩,⟨6534330,[0,0,0,0,0,31509402,692060160],[629294075,642889111,655169509,666628086,677691577,687995633,696254464]⟩,⟨8258831,[0,0,0,0,0,31509402,692060160],[623497062,637552906,651147942,663428340,674886917,685950408,696254464]⟩]
private def lo6 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi6 : List ℕ := [623497062,637552906,651147942,663428340,674886917,685950408,696254464]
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
  have exactRun := run_exact group6 [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo5 hi5 state5 fit good5
  rw [edge6] at exactRun
  exact exactRun

private def group7 : List Step := [⟨10304056,[0,0,0,0,0,31509402,692060160],[617263093,633801118,647856962,661451998,673732396,685190973,696254464]⟩,⟨11063491,[0,0,0,0,0,31509402,692060160],[610149624,628326584,644864609,658920453,672515489,684795887,696254464]⟩,⟨11458577,[0,0,0,0,0,31509402,692060160],[601673407,621608201,639785161,656323186,670379030,683974066,696254464]⟩]
private def lo7 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi7 : List ℕ := [601673407,621608201,639785161,656323186,670379030,683974066,696254464]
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

private def group8 : List Step := [⟨12280398,[0,0,0,0,0,31509402,692060160],[592136662,613953805,633888599,652065559,668603584,682659428,696254464]⟩,⟨13595036,[0,0,0,0,0,31509402,692060160],[583258446,605731698,627548841,647483635,665660595,682198620,696254464]⟩,⟨14055844,[0,0,0,0,0,31509402,692060160],[572783709,597314290,619787542,641604685,661539479,679716439,696254464]⟩]
private def lo8 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi8 : List ℕ := [572783709,597314290,619787542,641604685,661539479,679716439,696254464]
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

private def group9 : List Step := [⟨16538025,[0,0,0,0,0,31509402,692060160],[563343236,589321734,613852315,636325567,658142710,678077504,696254464]⟩,⟨18176960,[0,0,0,0,0,31509402,692060160],[554794163,581520196,607498694,632029275,654502527,676319670,696254464]⟩,⟨19934794,[0,0,0,0,0,31509402,692060160],[544020412,574728957,601454990,627433488,651964069,674437321,696254464]⟩]
private def lo9 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi9 : List ℕ := [544020412,574728957,601454990,627433488,651964069,674437321,696254464]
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

private def group10 : List Step := [⟨21817143,[0,0,0,0,0,31509402,692060160],[528825580,565837555,596546100,623272133,649250631,673781212,696254464]⟩,⟨22473252,[0,0,0,0,0,31509402,692060160],[512319866,551298832,588310807,619019352,645745385,671723883,696254464]⟩,⟨24530581,[0,0,0,0,0,31509402,692060160],[496859093,536850447,575829413,612841388,643549933,670275966,696254464]⟩]
private def lo10 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi10 : List ℕ := [496859093,536850447,575829413,612841388,643549933,670275966,696254464]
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

private def group11 : List Step := [⟨25978498,[0,0,0,0,0,31509402,692060160],[480762428,522837591,562828945,601807911,638819886,669528431,696254464]⟩,⟨26726033,[0,0,0,0,0,31509402,692060160],[457473408,507488461,549563624,589554978,628533944,665545919,696254464]⟩,⟨30708545,[0,0,0,0,0,31509402,692060160],[434440629,488181953,538197006,580272169,620263523,659242489,696254464]⟩]
private def lo11 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi11 : List ℕ := [434440629,488181953,538197006,580272169,620263523,659242489,696254464]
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

private def group12 : List Step := [⟨37011975,[0,0,0,0,0,31509402,692060160],[411042907,471452604,525193928,575208981,617284144,657275498,696254464]⟩,⟨38978966,[0,0,0,0,0,31509402,692060160],[388207358,450021873,510431570,564172894,614187947,656263110,696254464]⟩,⟨39991354,[0,0,0,0,0,31509402,692060160],[363501200,428198712,490013227,550422924,604164248,654179301,696254464]⟩]
private def lo12 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi12 : List ℕ := [363501200,428198712,490013227,550422924,604164248,654179301,696254464]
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

private def group13 : List Step := [⟨42075163,[0,0,0,0,0,31509402,692060160],[336366729,405576363,470273875,532088390,592498087,646239411,696254464]⟩,⟨50015053,[0,0,0,0,0,31509402,692060160],[310793754,386381782,455591416,520288928,582103443,642513140,696254464]⟩,⟨53741324,[0,0,0,0,0,31509402,692060160],[283881417,364535078,440123106,509332740,574030252,635844767,696254464]⟩]
private def lo13 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi13 : List ℕ := [283881417,364535078,440123106,509332740,574030252,635844767,696254464]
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

private def group14 : List Step := [⟨60409697,[0,0,0,0,0,31509402,692060160],[258321377,344291114,424944775,500532803,569742437,634439949,696254464]⟩,⟨61814515,[0,0,0,0,0,31509402,692060160],[230478964,320135892,406105629,486759290,562347318,631556952,696254464]⟩]
private def lo14 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi14 : List ℕ := [230478964,320135892,406105629,486759290,562347318,631556952,696254464]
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

private def group15 : List Step := [⟨64697512,[0,0,0,0,0,31509402,692060160],[199767955,295176476,384833404,470803141,551456802,627044830,696254464]⟩,⟨69209634,[0,0,0,0,0,31509402,692060160],[165475102,268977589,364386110,454043038,540012775,620666436,696254464]⟩]
private def lo15 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi15 : List ℕ := [165475102,268977589,364386110,454043038,540012775,620666436,696254464]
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

private def group16 : List Step := [⟨75588028,[0,0,0,0,0,31509402,692060160],[133325790,241063130,344565617,439974138,529631066,615600803,696254464]⟩,⟨80653661,[0,0,0,0,0,31509402,692060160],[97383897,213979451,321716791,425219278,520627799,610284727,696254464]⟩]
private def lo16 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi16 : List ℕ := [97383897,213979451,321716791,425219278,520627799,610284727,696254464]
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

private def group17 : List Step := [⟨85969737,[0,0,0,0,0,31509402,692060160],[54930031,183353634,299949188,407686528,511189015,606597536,696254464]⟩,⟨89656928,[0,0,0,0,0,31509402,692060160],[13693742,144586959,273010562,389606116,497343456,600845943,696254464]⟩]
private def lo17 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi17 : List ℕ := [13693742,144586959,273010562,389606116,497343456,600845943,696254464]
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

private def group18 : List Step := [⟨95408521,[0,0,0,0,0,31509402,692060160],[0,109102263,239995480,368419083,485014637,592751977,696254464]⟩,⟨103502487,[0,0,0,0,0,31509402,692060160],[0,68824962,212604750,343497967,471921570,588517124,696254464]⟩]
private def lo18 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi18 : List ℕ := [0,68824962,212604750,343497967,471921570,588517124,696254464]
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

private def group19 : List Step := [⟨107737340,[0,0,0,0,0,31509402,692060160],[0,30095114,176562302,320342090,451235307,579658910,696254464]⟩,⟨116595554,[0,0,0,0,0,31509402,692060160],[0,0,146690668,293157856,436937644,567830861,696254464]⟩]
private def lo19 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi19 : List ℕ := [0,0,146690668,293157856,436937644,567830861,696254464]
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

private def group20 : List Step := [⟨128423603,[0,0,0,0,0,31509402,692060160],[0,0,120358505,275114271,421581459,565361247,696254464]⟩,⟨130893217,[0,0,0,0,0,31509402,692060160],[0,0,90778097,251251722,406007488,552474676,696254464]⟩]
private def lo20 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi20 : List ℕ := [0,0,90778097,251251722,406007488,552474676,696254464]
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

private def group21 : List Step := [⟨143779788,[0,0,0,0,0,31509402,692060160],[0,0,65212205,234557885,395031510,549787276,696254464]⟩,⟨146467188,[0,0,0,0,0,31509402,692060160],[0,0,29938123,211679393,381025073,541498698,696254464]⟩]
private def lo21 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi21 : List ℕ := [0,0,29938123,211679393,381025073,541498698,696254464]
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

private def group22 : List Step := [⟨154755766,[0,0,0,0,0,31509402,692060160],[0,0,0,184693889,366435159,535780839,696254464]⟩,⟨160473625,[0,0,0,0,0,31509402,692060160],[0,0,0,156979283,345167514,526908784,696254464]⟩]
private def lo22 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi22 : List ℕ := [0,0,0,156979283,345167514,526908784,696254464]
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

private def group23 : List Step := [⟨169345680,[0,0,0,0,0,31509402,692060160],[0,0,0,134849679,326324963,514513194,696254464]⟩,⟨181741270,[0,0,0,0,0,31509402,692060160],[0,0,0,118412566,316590949,508066233,696254464]⟩]
private def lo23 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi23 : List ℕ := [0,0,0,118412566,316590949,508066233,696254464]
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

private def group24 : List Step := [⟨188188231,[0,0,0,0,0,31509402,692060160],[0,0,0,87254245,306600797,504779180,696254464]⟩,⟨191475284,[0,0,0,0,0,31509402,692060160],[0,0,0,44358135,278729529,498076081,696254464]⟩]
private def lo24 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi24 : List ℕ := [0,0,0,44358135,278729529,498076081,696254464]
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
private theorem good24 : Exact [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo24 hi24 state24 := by
  have fit : fits lo23 hi23 group24=true := by decide +kernel
  have exactRun := run_exact group24 [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo23 hi23 state23 fit good23
  exact transfer_rows rows24 exactRun

private def group25 : List Step := [⟨198178383,[0,0,0,0,0,31509402,692060160],[0,0,0,369649,242536518,476907912,696254464]⟩,⟨219346552,[0,0,0,0,0,31509402,692060160],[0,0,0,0,219716201,461883070,696254464]⟩]
private def lo25 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi25 : List ℕ := [0,0,0,0,219716201,461883070,696254464]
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
private theorem good25 : Exact [219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo25 hi25 state25 := by
  have fit : fits lo24 hi24 group25=true := by decide +kernel
  have exactRun := run_exact group25 [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo24 hi24 state24 fit good24
  exact transfer_rows rows25 exactRun

private def group26 : List Step := [⟨234371394,[0,0,0,0,0,31509402,692060160],[0,0,0,0,195748020,454087595,696254464]⟩,⟨242166869,[0,0,0,0,0,31509402,692060160],[0,0,0,0,171191747,437914889,696254464]⟩,⟨258339575,[0,0,0,0,0,31509402,692060160],[0,0,0,0,149852303,429531322,696254464]⟩]
private def lo26 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi26 : List ℕ := [0,0,0,0,149852303,429531322,696254464]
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
private theorem good26 : Exact [258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo26 hi26 state26 := by
  have fit : fits lo25 hi25 group26=true := by decide +kernel
  have exactRun := run_exact group26 [219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo25 hi25 state25 fit good25
  exact transfer_rows rows26 exactRun

private def group27 : List Step := [⟨266723142,[0,0,0,0,0,31509402,692060160],[0,0,0,0,109574543,416575445,696254464]⟩,⟨279679019,[0,0,0,0,0,31509402,692060160],[0,0,0,0,77511421,389253562,696254464]⟩,⟨307000902,[0,0,0,0,0,31509402,692060160],[0,0,0,0,27586624,384512323,696254464]⟩]
private def lo27 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi27 : List ℕ := [0,0,0,0,27586624,384512323,696254464]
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
private theorem good27 : Exact [307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo27 hi27 state27 := by
  have fit : fits lo26 hi26 group27=true := by decide +kernel
  have exactRun := run_exact group27 [258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo26 hi26 state26 fit good26
  exact transfer_rows rows27 exactRun

private def group28 : List Step := [⟨311742141,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,339328765,696254464]⟩,⟨356925699,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,323229357,696254464]⟩,⟨373025107,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,295194289,696254464]⟩]
private def lo28 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi28 : List ℕ := [0,0,0,0,0,295194289,696254464]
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
private theorem good28 : Exact [373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo28 hi28 state28 := by
  have fit : fits lo27 hi27 group28=true := by decide +kernel
  have exactRun := run_exact group28 [307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo27 hi27 state27 fit good27
  exact transfer_rows rows28 exactRun

private def group29 : List Step := [⟨401060175,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,277632185,696254464]⟩,⟨418622279,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,259499526,696254464]⟩,⟨436754938,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,253326407,696254464]⟩]
private def lo29 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi29 : List ℕ := [0,0,0,0,0,253326407,696254464]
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
private theorem good29 : Exact [436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo29 hi29 state29 := by
  have fit : fits lo28 hi28 group29=true := by decide +kernel
  have exactRun := run_exact group29 [373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo28 hi28 state28 fit good28
  exact transfer_rows rows29 exactRun

private def group30 : List Step := [⟨442928057,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,234413968,696254464]⟩,⟨461840496,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,201555315,696254464]⟩,⟨494699149,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,181016884,696254464]⟩]
private def lo30 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi30 : List ℕ := [0,0,0,0,0,181016884,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step30Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state29 group30.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step30Rank0Eq : rankPair (rankAfter state29 group30.reverse 0) = step30Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step30Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state29 group30.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step30Rank1Eq : rankPair (rankAfter state29 group30.reverse 1) = step30Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step30Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state29 group30.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step30Rank2Eq : rankPair (rankAfter state29 group30.reverse 2) = step30Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step30Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state29 group30.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step30Rank3Eq : rankPair (rankAfter state29 group30.reverse 3) = step30Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step30Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state29 group30.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step30Rank4Eq : rankPair (rankAfter state29 group30.reverse 4) = step30Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step30Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state29 group30.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step30Rank5Eq : rankPair (rankAfter state29 group30.reverse 5) = step30Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step30Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state29 group30.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step30Rank6Eq : rankPair (rankAfter state29 group30.reverse 6) = step30Rank6 := by decide +kernel
private def state30 : Saved := [step30Rank0,step30Rank1,step30Rank2,step30Rank3,step30Rank4,step30Rank5,step30Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows30 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state30) k = row (unpack (run state29 group30)) k := by
  have point : row (unpack state30) k = rankAfter state29 group30.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step30Rank0.1,step30Rank0.2⟩ : Window) = rankAfter state29 group30.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step30Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step30Rank1.1,step30Rank1.2⟩ : Window) = rankAfter state29 group30.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step30Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step30Rank2.1,step30Rank2.2⟩ : Window) = rankAfter state29 group30.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step30Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step30Rank3.1,step30Rank3.2⟩ : Window) = rankAfter state29 group30.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step30Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step30Rank4.1,step30Rank4.2⟩ : Window) = rankAfter state29 group30.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step30Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step30Rank5.1,step30Rank5.2⟩ : Window) = rankAfter state29 group30.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step30Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step30Rank6.1,step30Rank6.2⟩ : Window) = rankAfter state29 group30.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step30Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state29 group30 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good30 : Exact [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo30 hi30 state30 := by
  have fit : fits lo29 hi29 group30=true := by decide +kernel
  have exactRun := run_exact group30 [436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo29 hi29 state29 fit good29
  exact transfer_rows rows30 exactRun

private def group31 : List Step := [⟨515237580,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,159845474,696254464]⟩,⟨536408990,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,152645454,696254464]⟩,⟨543609010,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,130610024,696254464]⟩]
private def lo31 : List ℕ := [0,0,0,0,0,31509402,692060160]
private def hi31 : List ℕ := [0,0,0,0,0,130610024,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step31Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state30 group31.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step31Rank0Eq : rankPair (rankAfter state30 group31.reverse 0) = step31Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step31Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state30 group31.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step31Rank1Eq : rankPair (rankAfter state30 group31.reverse 1) = step31Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step31Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state30 group31.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step31Rank2Eq : rankPair (rankAfter state30 group31.reverse 2) = step31Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step31Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state30 group31.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step31Rank3Eq : rankPair (rankAfter state30 group31.reverse 3) = step31Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step31Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state30 group31.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step31Rank4Eq : rankPair (rankAfter state30 group31.reverse 4) = step31Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step31Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state30 group31.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step31Rank5Eq : rankPair (rankAfter state30 group31.reverse 5) = step31Rank5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step31Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state30 group31.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step31Rank6Eq : rankPair (rankAfter state30 group31.reverse 6) = step31Rank6 := by decide +kernel
private def state31 : Saved := [step31Rank0,step31Rank1,step31Rank2,step31Rank3,step31Rank4,step31Rank5,step31Rank6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows31 (k : ℕ) (hk : k ≤ 6) :
    row (unpack state31) k = row (unpack (run state30 group31)) k := by
  have point : row (unpack state31) k = rankAfter state30 group31.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step31Rank0.1,step31Rank0.2⟩ : Window) = rankAfter state30 group31.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step31Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step31Rank1.1,step31Rank1.2⟩ : Window) = rankAfter state30 group31.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step31Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step31Rank2.1,step31Rank2.2⟩ : Window) = rankAfter state30 group31.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step31Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step31Rank3.1,step31Rank3.2⟩ : Window) = rankAfter state30 group31.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step31Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step31Rank4.1,step31Rank4.2⟩ : Window) = rankAfter state30 group31.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step31Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step31Rank5.1,step31Rank5.2⟩ : Window) = rankAfter state30 group31.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step31Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨step31Rank6.1,step31Rank6.2⟩ : Window) = rankAfter state30 group31.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step31Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state30 group31 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good31 : Exact [543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo31 hi31 state31 := by
  have fit : fits lo30 hi30 group31=true := by decide +kernel
  have exactRun := run_exact group31 [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo30 hi30 state30 fit good30
  exact transfer_rows rows31 exactRun

private def group32 : List Step := [⟨565644440,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,107911375,696254464]⟩,⟨588343089,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,92403986,696254464]⟩,⟨603850478,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,84536331,696254464]⟩,⟨611718133,[0,0,0,0,0,31509402,692060160],[0,0,0,0,0,35703706,696254464]⟩,⟨660550758,[0,0,0,0,0,0,692060160],[0,0,0,0,0,0,696254464]⟩]
private def lo32 : List ℕ := [0,0,0,0,0,0,692060160]
private def hi32 : List ℕ := [0,0,0,0,0,0,696254464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state32 : Saved := eval% run state31 group32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge32 : run state31 group32 = state32 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good32 : Exact localWeights lo32 hi32 state32 := by
  have fit : fits lo31 hi31 group32=true := by decide +kernel
  have exactRun := run_exact group32 [543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] lo31 hi31 state31 fit good31
  rw [edge32] at exactRun
  exact exactRun

abbrev terminal : Window := row (unpack state32) 6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem bounds (q : ℕ) (lo : 692060160≤q) (hi : q<696254464) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 6 localWeights) 6).testBit q :=
  good32 6 (by decide) q lo hi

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
private def selectedPrimes : List ℕ := [631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7]
private def checkedPrimes : selectedPrimes.toFinset=(range 640).filter (fun p => 7≤p ∧ p.Prime) :=
  by decide +kernel
private def primesNodup : selectedPrimes.Nodup := by decide +kernel
private def checkedWeights : selectedPrimes.map offsetWeight = [660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private theorem selected_reach (q : ℕ) :
    (lookup (FourthPaged.dense 6 localWeights) 6).testBit q=true ↔
      ∃ s : Finset ℕ, s ⊆ (range 640).filter (fun p => 7≤p ∧ p.Prime) ∧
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
    FourthWinFast.pop 4194304 (slice terminal.bits terminal.offset 692060160 4194304)=590838 := by decide +kernel

private theorem at_point (q : ℕ) (lower : (692060160 : ℕ)≤q) (upper : q<(696254464 : ℕ)) :
    (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 704).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) q ↔ (expanded terminal).testBit q=true := by
  have membership := restrict_pool 640 704 696254464 q (by decide) (by decide) upper
  have same := SixBand.bounds q lower upper
  have bitIff : (lookup (FourthPaged.dense 6 localWeights) 6).testBit q=true ↔
      (expanded terminal).testBit q=true :=
    ⟨fun yes => same.trans yes,fun yes => same.symm.trans yes⟩
  exact membership.trans ((selected_reach q).symm.trans bitIff)

set_option maxRecDepth 8000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1
  have count := page_tally (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 704).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) terminal 692060160 4194304 590838
    (fun q h => at_point (692060160+q) (by omega) (by omega)) (by decide) popChecked
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [Finset.mem_filter] <;> rfl

end R151Relation

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := R151Relation.result
