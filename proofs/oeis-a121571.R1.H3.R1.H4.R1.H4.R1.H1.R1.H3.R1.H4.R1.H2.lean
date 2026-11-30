import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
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


namespace SixBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount

private def low0 : List ℕ := [0,0,0,0,0,0,184549374]
private def high0 : List ℕ := [192935735,192936901,192937444,192937792,192937911,192937972,192937982]
private theorem good0 : Exact [] low0 high0 seed := init _ _

private def steps1 : List Step := [⟨10,[0,0,0,0,0,0,184549374],[192932798,192935745,192936911,192937454,192937802,192937921,192937982]⟩,⟨61,[0,0,0,0,0,0,184549374],[192929011,192932859,192935806,192936972,192937515,192937863,192937982]⟩,⟨119,[0,0,0,0,0,0,184549374],[192921321,192929130,192932978,192935925,192937091,192937634,192937982]⟩,⟨348,[0,0,0,0,0,0,184549374],[192909895,192921669,192929478,192933326,192936273,192937439,192937982]⟩]
private def low1 : List ℕ := [0,0,0,0,0,0,184549374]
private def high1 : List ℕ := [192909895,192921669,192929478,192933326,192936273,192937439,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1Rank0 : ℕ × ℕ := eval% rankPair (rankAfter seed steps1.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge1Rank0Eq : rankPair (rankAfter seed steps1.reverse 0)=edge1Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1Rank1 : ℕ × ℕ := eval% rankPair (rankAfter seed steps1.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge1Rank1Eq : rankPair (rankAfter seed steps1.reverse 1)=edge1Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1Rank2 : ℕ × ℕ := eval% rankPair (rankAfter seed steps1.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge1Rank2Eq : rankPair (rankAfter seed steps1.reverse 2)=edge1Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1Rank3 : ℕ × ℕ := eval% rankPair (rankAfter seed steps1.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge1Rank3Eq : rankPair (rankAfter seed steps1.reverse 3)=edge1Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1Rank4 : ℕ × ℕ := eval% rankPair (rankAfter seed steps1.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge1Rank4Eq : rankPair (rankAfter seed steps1.reverse 4)=edge1Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1Rank5 : ℕ × ℕ := eval% rankPair (rankAfter seed steps1.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge1Rank5Eq : rankPair (rankAfter seed steps1.reverse 5)=edge1Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1Rank6 : ℕ × ℕ := eval% rankPair (rankAfter seed steps1.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge1Rank6Eq : rankPair (rankAfter seed steps1.reverse 6)=edge1Rank6 := by decide +kernel
private def state1 : Saved := [edge1Rank0,edge1Rank1,edge1Rank2,edge1Rank3,edge1Rank4,edge1Rank5,edge1Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows1 (k : ℕ) (hk : k≤6) :
    row (unpack state1) k = row (unpack (run seed steps1)) k := by
  have point : row (unpack state1) k = rankAfter seed steps1.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge1Rank0.1,edge1Rank0.2⟩ : Window) =
        rankAfter seed steps1.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge1Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge1Rank1.1,edge1Rank1.2⟩ : Window) =
        rankAfter seed steps1.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge1Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge1Rank2.1,edge1Rank2.2⟩ : Window) =
        rankAfter seed steps1.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge1Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge1Rank3.1,edge1Rank3.2⟩ : Window) =
        rankAfter seed steps1.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge1Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge1Rank4.1,edge1Rank4.2⟩ : Window) =
        rankAfter seed steps1.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge1Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge1Rank5.1,edge1Rank5.2⟩ : Window) =
        rankAfter seed steps1.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge1Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge1Rank6.1,edge1Rank6.2⟩ : Window) =
        rankAfter seed steps1.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge1Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match seed steps1 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [348,119,61,10] low1 high1 state1 := by
  have legal : fits low0 high0 steps1=true := by decide +kernel
  have sound := run_exact steps1 [] low0 high0 seed legal good0
  exact transfer_rows rows1 sound

private def steps2 : List Step := [⟨543,[0,0,0,0,0,0,184549374],[192896193,192910438,192922212,192930021,192933869,192936816,192937982]⟩,⟨1166,[0,0,0,0,0,0,184549374],[192877027,192897359,192911604,192923378,192931187,192935035,192937982]⟩,⟨2947,[0,0,0,0,0,0,184549374],[192847097,192879974,192900306,192914551,192926325,192934134,192937982]⟩,⟨3848,[0,0,0,0,0,0,184549374],[192800456,192850945,192883822,192904154,192918399,192930173,192937982]⟩]
private def low2 : List ℕ := [0,0,0,0,0,0,184549374]
private def high2 : List ℕ := [192800456,192850945,192883822,192904154,192918399,192930173,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state1 steps2.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge2Rank0Eq : rankPair (rankAfter state1 steps2.reverse 0)=edge2Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state1 steps2.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge2Rank1Eq : rankPair (rankAfter state1 steps2.reverse 1)=edge2Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state1 steps2.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge2Rank2Eq : rankPair (rankAfter state1 steps2.reverse 2)=edge2Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state1 steps2.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge2Rank3Eq : rankPair (rankAfter state1 steps2.reverse 3)=edge2Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state1 steps2.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge2Rank4Eq : rankPair (rankAfter state1 steps2.reverse 4)=edge2Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state1 steps2.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge2Rank5Eq : rankPair (rankAfter state1 steps2.reverse 5)=edge2Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state1 steps2.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge2Rank6Eq : rankPair (rankAfter state1 steps2.reverse 6)=edge2Rank6 := by decide +kernel
private def state2 : Saved := [edge2Rank0,edge2Rank1,edge2Rank2,edge2Rank3,edge2Rank4,edge2Rank5,edge2Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows2 (k : ℕ) (hk : k≤6) :
    row (unpack state2) k = row (unpack (run state1 steps2)) k := by
  have point : row (unpack state2) k = rankAfter state1 steps2.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge2Rank0.1,edge2Rank0.2⟩ : Window) =
        rankAfter state1 steps2.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge2Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge2Rank1.1,edge2Rank1.2⟩ : Window) =
        rankAfter state1 steps2.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge2Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge2Rank2.1,edge2Rank2.2⟩ : Window) =
        rankAfter state1 steps2.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge2Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge2Rank3.1,edge2Rank3.2⟩ : Window) =
        rankAfter state1 steps2.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge2Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge2Rank4.1,edge2Rank4.2⟩ : Window) =
        rankAfter state1 steps2.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge2Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge2Rank5.1,edge2Rank5.2⟩ : Window) =
        rankAfter state1 steps2.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge2Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge2Rank6.1,edge2Rank6.2⟩ : Window) =
        rankAfter state1 steps2.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge2Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state1 steps2 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [3848,2947,1166,543,348,119,61,10] low2 high2 state2 := by
  have legal : fits low1 high1 steps2=true := by decide +kernel
  have sound := run_exact steps2 [348,119,61,10] low1 high1 state1 legal good1
  exact transfer_rows rows2 sound

private def steps3 : List Step := [⟨7809,[0,0,0,0,0,0,184549374],[192750574,192808265,192858754,192891631,192911963,192926208,192937982]⟩,⟨11774,[0,0,0,0,0,0,184549374],[192678385,192762348,192820039,192870528,192903405,192923737,192937982]⟩,⟨14245,[0,0,0,0,0,0,184549374],[192586748,192692630,192776593,192834284,192884773,192917650,192937982]⟩,⟨20332,[0,0,0,0,0,0,184549374],[192488754,192607080,192712962,192796925,192854616,192905105,192937982]⟩]
private def low3 : List ℕ := [0,0,0,0,0,0,184549374]
private def high3 : List ℕ := [192488754,192607080,192712962,192796925,192854616,192905105,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state2 steps3.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge3Rank0Eq : rankPair (rankAfter state2 steps3.reverse 0)=edge3Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state2 steps3.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge3Rank1Eq : rankPair (rankAfter state2 steps3.reverse 1)=edge3Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state2 steps3.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge3Rank2Eq : rankPair (rankAfter state2 steps3.reverse 2)=edge3Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state2 steps3.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge3Rank3Eq : rankPair (rankAfter state2 steps3.reverse 3)=edge3Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state2 steps3.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge3Rank4Eq : rankPair (rankAfter state2 steps3.reverse 4)=edge3Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state2 steps3.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge3Rank5Eq : rankPair (rankAfter state2 steps3.reverse 5)=edge3Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state2 steps3.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge3Rank6Eq : rankPair (rankAfter state2 steps3.reverse 6)=edge3Rank6 := by decide +kernel
private def state3 : Saved := [edge3Rank0,edge3Rank1,edge3Rank2,edge3Rank3,edge3Rank4,edge3Rank5,edge3Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows3 (k : ℕ) (hk : k≤6) :
    row (unpack state3) k = row (unpack (run state2 steps3)) k := by
  have point : row (unpack state3) k = rankAfter state2 steps3.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge3Rank0.1,edge3Rank0.2⟩ : Window) =
        rankAfter state2 steps3.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge3Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge3Rank1.1,edge3Rank1.2⟩ : Window) =
        rankAfter state2 steps3.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge3Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge3Rank2.1,edge3Rank2.2⟩ : Window) =
        rankAfter state2 steps3.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge3Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge3Rank3.1,edge3Rank3.2⟩ : Window) =
        rankAfter state2 steps3.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge3Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge3Rank4.1,edge3Rank4.2⟩ : Window) =
        rankAfter state2 steps3.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge3Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge3Rank5.1,edge3Rank5.2⟩ : Window) =
        rankAfter state2 steps3.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge3Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge3Rank6.1,edge3Rank6.2⟩ : Window) =
        rankAfter state2 steps3.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge3Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state2 steps3 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low3 high3 state3 := by
  have legal : fits low2 high2 steps3=true := by decide +kernel
  have sound := run_exact steps3 [3848,2947,1166,543,348,119,61,10] low2 high2 state2 legal good2
  exact transfer_rows rows3 sound

private def steps4 : List Step := [⟨32877,[0,0,0,0,0,0,184549374],[192359339,192521631,192639957,192745839,192829802,192887493,192937982]⟩,⟨50489,[0,0,0,0,0,0,184549374],[192212085,192409828,192572120,192690446,192796328,192880291,192937982]⟩,⟨57691,[0,0,0,0,0,0,184549374],[192008350,192269776,192467519,192629811,192748137,192854019,192937982]⟩,⟨83963,[0,0,0,0,0,0,184549374],[191723441,192092313,192353739,192551482,192713774,192832100,192937982]⟩]
private def low4 : List ℕ := [0,0,0,0,0,0,184549374]
private def high4 : List ℕ := [191723441,192092313,192353739,192551482,192713774,192832100,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state3 steps4.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge4Rank0Eq : rankPair (rankAfter state3 steps4.reverse 0)=edge4Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state3 steps4.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge4Rank1Eq : rankPair (rankAfter state3 steps4.reverse 1)=edge4Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state3 steps4.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge4Rank2Eq : rankPair (rankAfter state3 steps4.reverse 2)=edge4Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state3 steps4.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge4Rank3Eq : rankPair (rankAfter state3 steps4.reverse 3)=edge4Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state3 steps4.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge4Rank4Eq : rankPair (rankAfter state3 steps4.reverse 4)=edge4Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state3 steps4.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge4Rank5Eq : rankPair (rankAfter state3 steps4.reverse 5)=edge4Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state3 steps4.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge4Rank6Eq : rankPair (rankAfter state3 steps4.reverse 6)=edge4Rank6 := by decide +kernel
private def state4 : Saved := [edge4Rank0,edge4Rank1,edge4Rank2,edge4Rank3,edge4Rank4,edge4Rank5,edge4Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows4 (k : ℕ) (hk : k≤6) :
    row (unpack state4) k = row (unpack (run state3 steps4)) k := by
  have point : row (unpack state4) k = rankAfter state3 steps4.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge4Rank0.1,edge4Rank0.2⟩ : Window) =
        rankAfter state3 steps4.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge4Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge4Rank1.1,edge4Rank1.2⟩ : Window) =
        rankAfter state3 steps4.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge4Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge4Rank2.1,edge4Rank2.2⟩ : Window) =
        rankAfter state3 steps4.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge4Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge4Rank3.1,edge4Rank3.2⟩ : Window) =
        rankAfter state3 steps4.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge4Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge4Rank4.1,edge4Rank4.2⟩ : Window) =
        rankAfter state3 steps4.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge4Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge4Rank5.1,edge4Rank5.2⟩ : Window) =
        rankAfter state3 steps4.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge4Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge4Rank6.1,edge4Rank6.2⟩ : Window) =
        rankAfter state3 steps4.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge4Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state3 steps4 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low4 high4 state4 := by
  have legal : fits low3 high3 steps4=true := by decide +kernel
  have sound := run_exact steps4 [20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low3 high3 state3 legal good3
  exact transfer_rows rows4 sound

private def steps5 : List Step := [⟨105882,[0,0,0,0,0,0,184549374],[191395738,191829323,192198195,192459621,192657364,192819656,192937982]⟩,⟨118326,[0,0,0,0,0,0,184549374],[191045102,191514064,191947649,192316521,192577947,192775690,192937982]⟩,⟨162292,[0,0,0,0,0,0,184549374],[190661229,191207394,191676356,192109941,192478813,192740239,192937982]⟩,⟨197743,[0,0,0,0,0,0,184549374],[190270813,190858972,191405137,191874099,192307684,192676556,192937982]⟩]
private def low5 : List ℕ := [0,0,0,0,0,0,184549374]
private def high5 : List ℕ := [190270813,190858972,191405137,191874099,192307684,192676556,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state4 steps5.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge5Rank0Eq : rankPair (rankAfter state4 steps5.reverse 0)=edge5Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state4 steps5.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge5Rank1Eq : rankPair (rankAfter state4 steps5.reverse 1)=edge5Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state4 steps5.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge5Rank2Eq : rankPair (rankAfter state4 steps5.reverse 2)=edge5Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state4 steps5.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge5Rank3Eq : rankPair (rankAfter state4 steps5.reverse 3)=edge5Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state4 steps5.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge5Rank4Eq : rankPair (rankAfter state4 steps5.reverse 4)=edge5Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state4 steps5.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge5Rank5Eq : rankPair (rankAfter state4 steps5.reverse 5)=edge5Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state4 steps5.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge5Rank6Eq : rankPair (rankAfter state4 steps5.reverse 6)=edge5Rank6 := by decide +kernel
private def state5 : Saved := [edge5Rank0,edge5Rank1,edge5Rank2,edge5Rank3,edge5Rank4,edge5Rank5,edge5Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows5 (k : ℕ) (hk : k≤6) :
    row (unpack state5) k = row (unpack (run state4 steps5)) k := by
  have point : row (unpack state5) k = rankAfter state4 steps5.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge5Rank0.1,edge5Rank0.2⟩ : Window) =
        rankAfter state4 steps5.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge5Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge5Rank1.1,edge5Rank1.2⟩ : Window) =
        rankAfter state4 steps5.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge5Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge5Rank2.1,edge5Rank2.2⟩ : Window) =
        rankAfter state4 steps5.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge5Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge5Rank3.1,edge5Rank3.2⟩ : Window) =
        rankAfter state4 steps5.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge5Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge5Rank4.1,edge5Rank4.2⟩ : Window) =
        rankAfter state4 steps5.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge5Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge5Rank5.1,edge5Rank5.2⟩ : Window) =
        rankAfter state4 steps5.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge5Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge5Rank6.1,edge5Rank6.2⟩ : Window) =
        rankAfter state4 steps5.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge5Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state4 steps5 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low5 high5 state5 := by
  have legal : fits low4 high4 steps5=true := by decide +kernel
  have sound := run_exact steps5 [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low4 high4 state4 legal good4
  exact transfer_rows rows5 sound

private def steps6 : List Step := [⟨261426,[0,0,0,0,0,0,184549374],[189852875,190532239,191120398,191666563,192135525,192569110,192937982]⟩,⟨368872,[0,0,0,0,0,0,184549374],[189137811,190221747,190901111,191489270,192035435,192504397,192937982]⟩,⟨433585,[0,0,0,0,0,0,184549374],[188344313,189571396,190655332,191334696,191922855,192469020,192937982]⟩,⟨468962,[0,0,0,0,0,0,184549374],[187345461,188813275,190040358,191124294,191803658,192391817,192937982]⟩]
private def low6 : List ℕ := [0,0,0,0,0,0,184549374]
private def high6 : List ℕ := [187345461,188813275,190040358,191124294,191803658,192391817,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state5 steps6.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge6Rank0Eq : rankPair (rankAfter state5 steps6.reverse 0)=edge6Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state5 steps6.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge6Rank1Eq : rankPair (rankAfter state5 steps6.reverse 1)=edge6Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state5 steps6.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge6Rank2Eq : rankPair (rankAfter state5 steps6.reverse 2)=edge6Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state5 steps6.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge6Rank3Eq : rankPair (rankAfter state5 steps6.reverse 3)=edge6Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state5 steps6.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge6Rank4Eq : rankPair (rankAfter state5 steps6.reverse 4)=edge6Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state5 steps6.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge6Rank5Eq : rankPair (rankAfter state5 steps6.reverse 5)=edge6Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state5 steps6.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge6Rank6Eq : rankPair (rankAfter state5 steps6.reverse 6)=edge6Rank6 := by decide +kernel
private def state6 : Saved := [edge6Rank0,edge6Rank1,edge6Rank2,edge6Rank3,edge6Rank4,edge6Rank5,edge6Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows6 (k : ℕ) (hk : k≤6) :
    row (unpack state6) k = row (unpack (run state5 steps6)) k := by
  have point : row (unpack state6) k = rankAfter state5 steps6.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge6Rank0.1,edge6Rank0.2⟩ : Window) =
        rankAfter state5 steps6.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge6Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge6Rank1.1,edge6Rank1.2⟩ : Window) =
        rankAfter state5 steps6.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge6Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge6Rank2.1,edge6Rank2.2⟩ : Window) =
        rankAfter state5 steps6.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge6Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge6Rank3.1,edge6Rank3.2⟩ : Window) =
        rankAfter state5 steps6.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge6Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge6Rank4.1,edge6Rank4.2⟩ : Window) =
        rankAfter state5 steps6.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge6Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge6Rank5.1,edge6Rank5.2⟩ : Window) =
        rankAfter state5 steps6.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge6Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge6Rank6.1,edge6Rank6.2⟩ : Window) =
        rankAfter state5 steps6.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge6Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state5 steps6 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low6 high6 state6 := by
  have legal : fits low5 high5 steps6=true := by decide +kernel
  have sound := run_exact steps6 [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low5 high5 state5 legal good5
  exact transfer_rows rows6 sound

private def steps7 : List Step := [⟨546165,[0,0,0,0,0,0,184549374],[186336205,187891626,189359440,190586523,191670459,192349823,192937982]⟩,⟨588159,[0,0,0,0,0,0,184549374],[184870679,186924364,188479785,189947599,191174682,192258618,192937982]⟩,⟨679364,[0,0,0,0,0,0,184549374],[183383853,185550043,187603728,189159149,190626963,191854046,192937982]⟩,⟨1083936,[0,0,0,0,0,0,184549374],[181936234,184467789,186633979,188687664,190243085,191710899,192937982]⟩]
private def low7 : List ℕ := [0,0,0,0,0,0,184549374]
private def high7 : List ℕ := [181936234,184467789,186633979,188687664,190243085,191710899,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state6 steps7.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge7Rank0Eq : rankPair (rankAfter state6 steps7.reverse 0)=edge7Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state6 steps7.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge7Rank1Eq : rankPair (rankAfter state6 steps7.reverse 1)=edge7Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state6 steps7.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge7Rank2Eq : rankPair (rankAfter state6 steps7.reverse 2)=edge7Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state6 steps7.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge7Rank3Eq : rankPair (rankAfter state6 steps7.reverse 3)=edge7Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state6 steps7.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge7Rank4Eq : rankPair (rankAfter state6 steps7.reverse 4)=edge7Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state6 steps7.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge7Rank5Eq : rankPair (rankAfter state6 steps7.reverse 5)=edge7Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state6 steps7.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge7Rank6Eq : rankPair (rankAfter state6 steps7.reverse 6)=edge7Rank6 := by decide +kernel
private def state7 : Saved := [edge7Rank0,edge7Rank1,edge7Rank2,edge7Rank3,edge7Rank4,edge7Rank5,edge7Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows7 (k : ℕ) (hk : k≤6) :
    row (unpack state7) k = row (unpack (run state6 steps7)) k := by
  have point : row (unpack state7) k = rankAfter state6 steps7.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge7Rank0.1,edge7Rank0.2⟩ : Window) =
        rankAfter state6 steps7.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge7Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge7Rank1.1,edge7Rank1.2⟩ : Window) =
        rankAfter state6 steps7.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge7Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge7Rank2.1,edge7Rank2.2⟩ : Window) =
        rankAfter state6 steps7.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge7Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge7Rank3.1,edge7Rank3.2⟩ : Window) =
        rankAfter state6 steps7.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge7Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge7Rank4.1,edge7Rank4.2⟩ : Window) =
        rankAfter state6 steps7.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge7Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge7Rank5.1,edge7Rank5.2⟩ : Window) =
        rankAfter state6 steps7.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge7Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge7Rank6.1,edge7Rank6.2⟩ : Window) =
        rankAfter state6 steps7.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge7Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state6 steps7 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good7 : Exact [1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low7 high7 state7 := by
  have legal : fits low6 high6 steps7=true := by decide +kernel
  have sound := run_exact steps7 [468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low6 high6 state6 legal good6
  exact transfer_rows rows7 sound

private def steps8 : List Step := [⟨1227083,[0,0,0,0,0,0,184549374],[180222018,183163317,185694872,187861062,189914747,191470168,192937982]⟩,⟨1467814,[0,0,0,0,0,0,184549374],[178449014,181689832,184631131,187162686,189328876,191382561,192937982]⟩,⟨1555421,[0,0,0,0,0,0,184549374],[176272164,180004435,183245253,186186552,188718107,190884297,192937982]⟩,⟨2053685,[0,0,0,0,0,0,184549374],[174048242,178325849,182058120,185298938,188240237,190771792,192937982]⟩]
private def low8 : List ℕ := [0,0,0,0,0,0,184549374]
private def high8 : List ℕ := [174048242,178325849,182058120,185298938,188240237,190771792,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state7 steps8.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge8Rank0Eq : rankPair (rankAfter state7 steps8.reverse 0)=edge8Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state7 steps8.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge8Rank1Eq : rankPair (rankAfter state7 steps8.reverse 1)=edge8Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state7 steps8.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge8Rank2Eq : rankPair (rankAfter state7 steps8.reverse 2)=edge8Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state7 steps8.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge8Rank3Eq : rankPair (rankAfter state7 steps8.reverse 3)=edge8Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state7 steps8.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge8Rank4Eq : rankPair (rankAfter state7 steps8.reverse 4)=edge8Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state7 steps8.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge8Rank5Eq : rankPair (rankAfter state7 steps8.reverse 5)=edge8Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state7 steps8.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge8Rank6Eq : rankPair (rankAfter state7 steps8.reverse 6)=edge8Rank6 := by decide +kernel
private def state8 : Saved := [edge8Rank0,edge8Rank1,edge8Rank2,edge8Rank3,edge8Rank4,edge8Rank5,edge8Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows8 (k : ℕ) (hk : k≤6) :
    row (unpack state8) k = row (unpack (run state7 steps8)) k := by
  have point : row (unpack state8) k = rankAfter state7 steps8.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge8Rank0.1,edge8Rank0.2⟩ : Window) =
        rankAfter state7 steps8.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge8Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge8Rank1.1,edge8Rank1.2⟩ : Window) =
        rankAfter state7 steps8.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge8Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge8Rank2.1,edge8Rank2.2⟩ : Window) =
        rankAfter state7 steps8.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge8Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge8Rank3.1,edge8Rank3.2⟩ : Window) =
        rankAfter state7 steps8.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge8Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge8Rank4.1,edge8Rank4.2⟩ : Window) =
        rankAfter state7 steps8.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge8Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge8Rank5.1,edge8Rank5.2⟩ : Window) =
        rankAfter state7 steps8.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge8Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge8Rank6.1,edge8Rank6.2⟩ : Window) =
        rankAfter state7 steps8.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge8Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state7 steps8 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good8 : Exact [2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low8 high8 state8 := by
  have legal : fits low7 high7 steps8=true := by decide +kernel
  have sound := run_exact steps8 [1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low7 high7 state7 legal good7
  exact transfer_rows rows8 sound

private def steps9 : List Step := [⟨2166190,[0,0,0,0,0,0,184549374],[171742419,176214432,180492039,184224310,187465128,190406427,192937982]⟩,⟨2531555,[0,0,0,0,0,0,184549374],[168728710,174273974,178745987,183023594,186755865,189996683,192937982]⟩,⟨2941299,[0,0,0,0,0,0,184549374],[165888809,171670009,177215273,181687286,185964893,189697164,192937982]⟩,⟨3240818,[0,0,0,0,0,0,184549374],[162854050,169129627,174910827,180456091,184928104,189205711,192937982]⟩]
private def low9 : List ℕ := [0,0,0,0,0,0,184549374]
private def high9 : List ℕ := [162854050,169129627,174910827,180456091,184928104,189205711,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state8 steps9.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge9Rank0Eq : rankPair (rankAfter state8 steps9.reverse 0)=edge9Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state8 steps9.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge9Rank1Eq : rankPair (rankAfter state8 steps9.reverse 1)=edge9Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state8 steps9.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge9Rank2Eq : rankPair (rankAfter state8 steps9.reverse 2)=edge9Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state8 steps9.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge9Rank3Eq : rankPair (rankAfter state8 steps9.reverse 3)=edge9Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state8 steps9.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge9Rank4Eq : rankPair (rankAfter state8 steps9.reverse 4)=edge9Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state8 steps9.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge9Rank5Eq : rankPair (rankAfter state8 steps9.reverse 5)=edge9Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state8 steps9.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge9Rank6Eq : rankPair (rankAfter state8 steps9.reverse 6)=edge9Rank6 := by decide +kernel
private def state9 : Saved := [edge9Rank0,edge9Rank1,edge9Rank2,edge9Rank3,edge9Rank4,edge9Rank5,edge9Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows9 (k : ℕ) (hk : k≤6) :
    row (unpack state9) k = row (unpack (run state8 steps9)) k := by
  have point : row (unpack state9) k = rankAfter state8 steps9.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge9Rank0.1,edge9Rank0.2⟩ : Window) =
        rankAfter state8 steps9.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge9Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge9Rank1.1,edge9Rank1.2⟩ : Window) =
        rankAfter state8 steps9.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge9Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge9Rank2.1,edge9Rank2.2⟩ : Window) =
        rankAfter state8 steps9.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge9Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge9Rank3.1,edge9Rank3.2⟩ : Window) =
        rankAfter state8 steps9.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge9Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge9Rank4.1,edge9Rank4.2⟩ : Window) =
        rankAfter state8 steps9.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge9Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge9Rank5.1,edge9Rank5.2⟩ : Window) =
        rankAfter state8 steps9.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge9Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge9Rank6.1,edge9Rank6.2⟩ : Window) =
        rankAfter state8 steps9.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge9Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state8 steps9 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good9 : Exact [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low9 high9 state9 := by
  have legal : fits low8 high8 steps9=true := by decide +kernel
  have sound := run_exact steps9 [2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low8 high8 state8 legal good8
  exact transfer_rows rows9 sound

private def steps10 : List Step := [⟨3732271,[0,0,0,0,0,0,184549374],[160051991,166586321,172861898,178643098,184188362,188660375,192937982]⟩,⟨4277607,[0,0,0,0,0,0,184549374],[156070767,164329598,170863928,177139505,182920705,188465969,192937982]⟩,⟨4472013,[0,0,0,0,0,0,184549374],[150238724,160542780,168801611,175335941,181611518,187392718,192937982]⟩,⟨5545264,[0,0,0,0,0,0,184549374],[144720497,155783988,166088044,174346875,180881205,187156782,192937982]⟩]
private def low10 : List ℕ := [0,0,0,0,0,0,184549374]
private def high10 : List ℕ := [144720497,155783988,166088044,174346875,180881205,187156782,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state9 steps10.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge10Rank0Eq : rankPair (rankAfter state9 steps10.reverse 0)=edge10Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state9 steps10.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge10Rank1Eq : rankPair (rankAfter state9 steps10.reverse 1)=edge10Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state9 steps10.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge10Rank2Eq : rankPair (rankAfter state9 steps10.reverse 2)=edge10Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state9 steps10.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge10Rank3Eq : rankPair (rankAfter state9 steps10.reverse 3)=edge10Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state9 steps10.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge10Rank4Eq : rankPair (rankAfter state9 steps10.reverse 4)=edge10Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state9 steps10.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge10Rank5Eq : rankPair (rankAfter state9 steps10.reverse 5)=edge10Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state9 steps10.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge10Rank6Eq : rankPair (rankAfter state9 steps10.reverse 6)=edge10Rank6 := by decide +kernel
private def state10 : Saved := [edge10Rank0,edge10Rank1,edge10Rank2,edge10Rank3,edge10Rank4,edge10Rank5,edge10Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows10 (k : ℕ) (hk : k≤6) :
    row (unpack state10) k = row (unpack (run state9 steps10)) k := by
  have point : row (unpack state10) k = rankAfter state9 steps10.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge10Rank0.1,edge10Rank0.2⟩ : Window) =
        rankAfter state9 steps10.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge10Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge10Rank1.1,edge10Rank1.2⟩ : Window) =
        rankAfter state9 steps10.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge10Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge10Rank2.1,edge10Rank2.2⟩ : Window) =
        rankAfter state9 steps10.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge10Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge10Rank3.1,edge10Rank3.2⟩ : Window) =
        rankAfter state9 steps10.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge10Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge10Rank4.1,edge10Rank4.2⟩ : Window) =
        rankAfter state9 steps10.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge10Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge10Rank5.1,edge10Rank5.2⟩ : Window) =
        rankAfter state9 steps10.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge10Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge10Rank6.1,edge10Rank6.2⟩ : Window) =
        rankAfter state9 steps10.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge10Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state9 steps10 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good10 : Exact [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low10 high10 state10 := by
  have legal : fits low9 high9 steps10=true := by decide +kernel
  have sound := run_exact steps10 [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low9 high9 state9 legal good9
  exact transfer_rows rows10 sound

private def steps11 : List Step := [⟨5781200,[0,0,0,0,0,0,184549374],[139043120,150501697,161565188,171869244,180128075,186662405,192937982]⟩,⟨6275577,[0,0,0,0,0,0,184549374],[133038299,145318697,156777274,167840765,178144821,186403652,192937982]⟩,⟨6534330,[0,0,0,0,0,0,184549374],[125977593,139572629,151853027,163311604,174375095,184679151,192937982]⟩,⟨8258831,[0,0,0,0,0,0,184549374],[120180580,134236424,147831460,160111858,171570435,182633926,192937982]⟩]
private def low11 : List ℕ := [0,0,0,0,0,0,184549374]
private def high11 : List ℕ := [120180580,134236424,147831460,160111858,171570435,182633926,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state10 steps11.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge11Rank0Eq : rankPair (rankAfter state10 steps11.reverse 0)=edge11Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state10 steps11.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge11Rank1Eq : rankPair (rankAfter state10 steps11.reverse 1)=edge11Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state10 steps11.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge11Rank2Eq : rankPair (rankAfter state10 steps11.reverse 2)=edge11Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state10 steps11.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge11Rank3Eq : rankPair (rankAfter state10 steps11.reverse 3)=edge11Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state10 steps11.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge11Rank4Eq : rankPair (rankAfter state10 steps11.reverse 4)=edge11Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state10 steps11.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge11Rank5Eq : rankPair (rankAfter state10 steps11.reverse 5)=edge11Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state10 steps11.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge11Rank6Eq : rankPair (rankAfter state10 steps11.reverse 6)=edge11Rank6 := by decide +kernel
private def state11 : Saved := [edge11Rank0,edge11Rank1,edge11Rank2,edge11Rank3,edge11Rank4,edge11Rank5,edge11Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows11 (k : ℕ) (hk : k≤6) :
    row (unpack state11) k = row (unpack (run state10 steps11)) k := by
  have point : row (unpack state11) k = rankAfter state10 steps11.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge11Rank0.1,edge11Rank0.2⟩ : Window) =
        rankAfter state10 steps11.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge11Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge11Rank1.1,edge11Rank1.2⟩ : Window) =
        rankAfter state10 steps11.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge11Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge11Rank2.1,edge11Rank2.2⟩ : Window) =
        rankAfter state10 steps11.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge11Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge11Rank3.1,edge11Rank3.2⟩ : Window) =
        rankAfter state10 steps11.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge11Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge11Rank4.1,edge11Rank4.2⟩ : Window) =
        rankAfter state10 steps11.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge11Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge11Rank5.1,edge11Rank5.2⟩ : Window) =
        rankAfter state10 steps11.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge11Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge11Rank6.1,edge11Rank6.2⟩ : Window) =
        rankAfter state10 steps11.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge11Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state10 steps11 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good11 : Exact [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low11 high11 state11 := by
  have legal : fits low10 high10 steps11=true := by decide +kernel
  have sound := run_exact steps11 [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low10 high10 state10 legal good10
  exact transfer_rows rows11 sound

private def steps12 : List Step := [⟨10304056,[0,0,0,0,0,0,184549374],[113946611,130484636,144540480,158135516,170415914,181874491,192937982]⟩,⟨11063491,[0,0,0,0,0,0,184549374],[106833142,125010102,141548127,155603971,169199007,181479405,192937982]⟩,⟨11458577,[0,0,0,0,0,0,184549374],[98356925,118291719,136468679,153006704,167062548,180657584,192937982]⟩,⟨12280398,[0,0,0,0,0,0,184549374],[88820180,110637323,130572117,148749077,165287102,179342946,192937982]⟩]
private def low12 : List ℕ := [0,0,0,0,0,0,184549374]
private def high12 : List ℕ := [88820180,110637323,130572117,148749077,165287102,179342946,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state11 steps12.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge12Rank0Eq : rankPair (rankAfter state11 steps12.reverse 0)=edge12Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state11 steps12.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge12Rank1Eq : rankPair (rankAfter state11 steps12.reverse 1)=edge12Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state11 steps12.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge12Rank2Eq : rankPair (rankAfter state11 steps12.reverse 2)=edge12Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state11 steps12.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge12Rank3Eq : rankPair (rankAfter state11 steps12.reverse 3)=edge12Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state11 steps12.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge12Rank4Eq : rankPair (rankAfter state11 steps12.reverse 4)=edge12Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state11 steps12.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge12Rank5Eq : rankPair (rankAfter state11 steps12.reverse 5)=edge12Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state11 steps12.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge12Rank6Eq : rankPair (rankAfter state11 steps12.reverse 6)=edge12Rank6 := by decide +kernel
private def state12 : Saved := [edge12Rank0,edge12Rank1,edge12Rank2,edge12Rank3,edge12Rank4,edge12Rank5,edge12Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows12 (k : ℕ) (hk : k≤6) :
    row (unpack state12) k = row (unpack (run state11 steps12)) k := by
  have point : row (unpack state12) k = rankAfter state11 steps12.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge12Rank0.1,edge12Rank0.2⟩ : Window) =
        rankAfter state11 steps12.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge12Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge12Rank1.1,edge12Rank1.2⟩ : Window) =
        rankAfter state11 steps12.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge12Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge12Rank2.1,edge12Rank2.2⟩ : Window) =
        rankAfter state11 steps12.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge12Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge12Rank3.1,edge12Rank3.2⟩ : Window) =
        rankAfter state11 steps12.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge12Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge12Rank4.1,edge12Rank4.2⟩ : Window) =
        rankAfter state11 steps12.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge12Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge12Rank5.1,edge12Rank5.2⟩ : Window) =
        rankAfter state11 steps12.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge12Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge12Rank6.1,edge12Rank6.2⟩ : Window) =
        rankAfter state11 steps12.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge12Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state11 steps12 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good12 : Exact [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low12 high12 state12 := by
  have legal : fits low11 high11 steps12=true := by decide +kernel
  have sound := run_exact steps12 [8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low11 high11 state11 legal good11
  exact transfer_rows rows12 sound

private def steps13 : List Step := [⟨13595036,[0,0,0,0,0,0,184549374],[79941964,102415216,124232359,144167153,162344113,178882138,192937982]⟩,⟨14055844,[0,0,0,0,0,0,184549374],[69467227,93997808,116471060,138288203,158222997,176399957,192937982]⟩,⟨16538025,[0,0,0,0,0,0,184549374],[60026754,86005252,110535833,133009085,154826228,174761022,192937982]⟩,⟨18176960,[0,0,0,0,0,0,184549374],[51477681,78203714,104182212,128712793,151186045,173003188,192937982]⟩]
private def low13 : List ℕ := [0,0,0,0,0,0,184549374]
private def high13 : List ℕ := [51477681,78203714,104182212,128712793,151186045,173003188,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state12 steps13.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge13Rank0Eq : rankPair (rankAfter state12 steps13.reverse 0)=edge13Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state12 steps13.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge13Rank1Eq : rankPair (rankAfter state12 steps13.reverse 1)=edge13Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state12 steps13.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge13Rank2Eq : rankPair (rankAfter state12 steps13.reverse 2)=edge13Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state12 steps13.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge13Rank3Eq : rankPair (rankAfter state12 steps13.reverse 3)=edge13Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state12 steps13.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge13Rank4Eq : rankPair (rankAfter state12 steps13.reverse 4)=edge13Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state12 steps13.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge13Rank5Eq : rankPair (rankAfter state12 steps13.reverse 5)=edge13Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state12 steps13.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge13Rank6Eq : rankPair (rankAfter state12 steps13.reverse 6)=edge13Rank6 := by decide +kernel
private def state13 : Saved := [edge13Rank0,edge13Rank1,edge13Rank2,edge13Rank3,edge13Rank4,edge13Rank5,edge13Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows13 (k : ℕ) (hk : k≤6) :
    row (unpack state13) k = row (unpack (run state12 steps13)) k := by
  have point : row (unpack state13) k = rankAfter state12 steps13.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge13Rank0.1,edge13Rank0.2⟩ : Window) =
        rankAfter state12 steps13.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge13Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge13Rank1.1,edge13Rank1.2⟩ : Window) =
        rankAfter state12 steps13.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge13Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge13Rank2.1,edge13Rank2.2⟩ : Window) =
        rankAfter state12 steps13.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge13Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge13Rank3.1,edge13Rank3.2⟩ : Window) =
        rankAfter state12 steps13.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge13Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge13Rank4.1,edge13Rank4.2⟩ : Window) =
        rankAfter state12 steps13.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge13Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge13Rank5.1,edge13Rank5.2⟩ : Window) =
        rankAfter state12 steps13.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge13Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge13Rank6.1,edge13Rank6.2⟩ : Window) =
        rankAfter state12 steps13.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge13Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state12 steps13 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good13 : Exact [18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low13 high13 state13 := by
  have legal : fits low12 high12 steps13=true := by decide +kernel
  have sound := run_exact steps13 [12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low12 high12 state12 legal good12
  exact transfer_rows rows13 sound

private def steps14 : List Step := [⟨19934794,[0,0,0,0,0,0,184549374],[40703930,71412475,98138508,124117006,148647587,171120839,192937982]⟩,⟨21817143,[0,0,0,0,0,0,184549374],[25509098,62521073,93229618,119955651,145934149,170464730,192937982]⟩,⟨22473252,[0,0,0,0,0,0,184549374],[9003384,47982350,84994325,115702870,142428903,168407401,192937982]⟩,⟨24530581,[0,0,0,0,0,0,184549374],[0,33533965,72512931,109524906,140233451,166959484,192937982]⟩]
private def low14 : List ℕ := [0,0,0,0,0,0,184549374]
private def high14 : List ℕ := [0,33533965,72512931,109524906,140233451,166959484,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state13 steps14.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge14Rank0Eq : rankPair (rankAfter state13 steps14.reverse 0)=edge14Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state13 steps14.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge14Rank1Eq : rankPair (rankAfter state13 steps14.reverse 1)=edge14Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state13 steps14.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge14Rank2Eq : rankPair (rankAfter state13 steps14.reverse 2)=edge14Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state13 steps14.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge14Rank3Eq : rankPair (rankAfter state13 steps14.reverse 3)=edge14Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state13 steps14.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge14Rank4Eq : rankPair (rankAfter state13 steps14.reverse 4)=edge14Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state13 steps14.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge14Rank5Eq : rankPair (rankAfter state13 steps14.reverse 5)=edge14Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state13 steps14.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge14Rank6Eq : rankPair (rankAfter state13 steps14.reverse 6)=edge14Rank6 := by decide +kernel
private def state14 : Saved := [edge14Rank0,edge14Rank1,edge14Rank2,edge14Rank3,edge14Rank4,edge14Rank5,edge14Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows14 (k : ℕ) (hk : k≤6) :
    row (unpack state14) k = row (unpack (run state13 steps14)) k := by
  have point : row (unpack state14) k = rankAfter state13 steps14.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge14Rank0.1,edge14Rank0.2⟩ : Window) =
        rankAfter state13 steps14.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge14Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge14Rank1.1,edge14Rank1.2⟩ : Window) =
        rankAfter state13 steps14.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge14Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge14Rank2.1,edge14Rank2.2⟩ : Window) =
        rankAfter state13 steps14.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge14Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge14Rank3.1,edge14Rank3.2⟩ : Window) =
        rankAfter state13 steps14.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge14Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge14Rank4.1,edge14Rank4.2⟩ : Window) =
        rankAfter state13 steps14.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge14Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge14Rank5.1,edge14Rank5.2⟩ : Window) =
        rankAfter state13 steps14.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge14Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge14Rank6.1,edge14Rank6.2⟩ : Window) =
        rankAfter state13 steps14.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge14Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state13 steps14 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good14 : Exact [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low14 high14 state14 := by
  have legal : fits low13 high13 steps14=true := by decide +kernel
  have sound := run_exact steps14 [18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low13 high13 state13 legal good13
  exact transfer_rows rows14 sound

private def steps15 : List Step := [⟨25978498,[0,0,0,0,0,0,184549374],[0,19521109,59512463,98491429,135503404,166211949,192937982]⟩,⟨26726033,[0,0,0,0,0,0,184549374],[0,4171979,46247142,86238496,125217462,162229437,192937982]⟩,⟨30708545,[0,0,0,0,0,0,184549374],[0,0,34880524,76955687,116947041,155926007,192937982]⟩,⟨37011975,[0,0,0,0,0,0,184549374],[0,0,21877446,71892499,113967662,153959016,192937982]⟩]
private def low15 : List ℕ := [0,0,0,0,0,0,184549374]
private def high15 : List ℕ := [0,0,21877446,71892499,113967662,153959016,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state14 steps15.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge15Rank0Eq : rankPair (rankAfter state14 steps15.reverse 0)=edge15Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state14 steps15.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge15Rank1Eq : rankPair (rankAfter state14 steps15.reverse 1)=edge15Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state14 steps15.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge15Rank2Eq : rankPair (rankAfter state14 steps15.reverse 2)=edge15Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state14 steps15.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge15Rank3Eq : rankPair (rankAfter state14 steps15.reverse 3)=edge15Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state14 steps15.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge15Rank4Eq : rankPair (rankAfter state14 steps15.reverse 4)=edge15Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state14 steps15.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge15Rank5Eq : rankPair (rankAfter state14 steps15.reverse 5)=edge15Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state14 steps15.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge15Rank6Eq : rankPair (rankAfter state14 steps15.reverse 6)=edge15Rank6 := by decide +kernel
private def state15 : Saved := [edge15Rank0,edge15Rank1,edge15Rank2,edge15Rank3,edge15Rank4,edge15Rank5,edge15Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows15 (k : ℕ) (hk : k≤6) :
    row (unpack state15) k = row (unpack (run state14 steps15)) k := by
  have point : row (unpack state15) k = rankAfter state14 steps15.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge15Rank0.1,edge15Rank0.2⟩ : Window) =
        rankAfter state14 steps15.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge15Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge15Rank1.1,edge15Rank1.2⟩ : Window) =
        rankAfter state14 steps15.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge15Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge15Rank2.1,edge15Rank2.2⟩ : Window) =
        rankAfter state14 steps15.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge15Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge15Rank3.1,edge15Rank3.2⟩ : Window) =
        rankAfter state14 steps15.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge15Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge15Rank4.1,edge15Rank4.2⟩ : Window) =
        rankAfter state14 steps15.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge15Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge15Rank5.1,edge15Rank5.2⟩ : Window) =
        rankAfter state14 steps15.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge15Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge15Rank6.1,edge15Rank6.2⟩ : Window) =
        rankAfter state14 steps15.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge15Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state14 steps15 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good15 : Exact [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low15 high15 state15 := by
  have legal : fits low14 high14 steps15=true := by decide +kernel
  have sound := run_exact steps15 [24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low14 high14 state14 legal good14
  exact transfer_rows rows15 sound

private def steps16 : List Step := [⟨38978966,[0,0,0,0,0,0,184549374],[0,0,7115088,60856412,110871465,152946628,192937982]⟩,⟨39991354,[0,0,0,0,0,0,184549374],[0,0,0,47106442,100847766,150862819,192937982]⟩,⟨42075163,[0,0,0,0,0,0,184549374],[0,0,0,28771908,89181605,142922929,192937982]⟩,⟨50015053,[0,0,0,0,0,0,184549374],[0,0,0,16972446,78786961,139196658,192937982]⟩]
private def low16 : List ℕ := [0,0,0,0,0,0,184549374]
private def high16 : List ℕ := [0,0,0,16972446,78786961,139196658,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state15 steps16.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge16Rank0Eq : rankPair (rankAfter state15 steps16.reverse 0)=edge16Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state15 steps16.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge16Rank1Eq : rankPair (rankAfter state15 steps16.reverse 1)=edge16Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state15 steps16.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge16Rank2Eq : rankPair (rankAfter state15 steps16.reverse 2)=edge16Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state15 steps16.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge16Rank3Eq : rankPair (rankAfter state15 steps16.reverse 3)=edge16Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state15 steps16.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge16Rank4Eq : rankPair (rankAfter state15 steps16.reverse 4)=edge16Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state15 steps16.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge16Rank5Eq : rankPair (rankAfter state15 steps16.reverse 5)=edge16Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state15 steps16.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge16Rank6Eq : rankPair (rankAfter state15 steps16.reverse 6)=edge16Rank6 := by decide +kernel
private def state16 : Saved := [edge16Rank0,edge16Rank1,edge16Rank2,edge16Rank3,edge16Rank4,edge16Rank5,edge16Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows16 (k : ℕ) (hk : k≤6) :
    row (unpack state16) k = row (unpack (run state15 steps16)) k := by
  have point : row (unpack state16) k = rankAfter state15 steps16.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge16Rank0.1,edge16Rank0.2⟩ : Window) =
        rankAfter state15 steps16.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge16Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge16Rank1.1,edge16Rank1.2⟩ : Window) =
        rankAfter state15 steps16.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge16Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge16Rank2.1,edge16Rank2.2⟩ : Window) =
        rankAfter state15 steps16.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge16Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge16Rank3.1,edge16Rank3.2⟩ : Window) =
        rankAfter state15 steps16.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge16Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge16Rank4.1,edge16Rank4.2⟩ : Window) =
        rankAfter state15 steps16.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge16Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge16Rank5.1,edge16Rank5.2⟩ : Window) =
        rankAfter state15 steps16.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge16Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge16Rank6.1,edge16Rank6.2⟩ : Window) =
        rankAfter state15 steps16.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge16Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state15 steps16 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good16 : Exact [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low16 high16 state16 := by
  have legal : fits low15 high15 steps16=true := by decide +kernel
  have sound := run_exact steps16 [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low15 high15 state15 legal good15
  exact transfer_rows rows16 sound

private def steps17 : List Step := [⟨53741324,[0,0,0,0,0,0,184549374],[0,0,0,6016258,70713770,132528285,192937982]⟩,⟨60409697,[0,0,0,0,0,0,184549374],[0,0,0,0,66425955,131123467,192937982]⟩,⟨61814515,[0,0,0,0,0,0,184549374],[0,0,0,0,59030836,128240470,192937982]⟩,⟨64697512,[0,0,0,0,0,0,184549374],[0,0,0,0,48140320,123728348,192937982]⟩]
private def low17 : List ℕ := [0,0,0,0,0,0,184549374]
private def high17 : List ℕ := [0,0,0,0,48140320,123728348,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state16 steps17.reverse 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge17Rank0Eq : rankPair (rankAfter state16 steps17.reverse 0)=edge17Rank0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state16 steps17.reverse 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge17Rank1Eq : rankPair (rankAfter state16 steps17.reverse 1)=edge17Rank1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state16 steps17.reverse 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge17Rank2Eq : rankPair (rankAfter state16 steps17.reverse 2)=edge17Rank2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state16 steps17.reverse 3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge17Rank3Eq : rankPair (rankAfter state16 steps17.reverse 3)=edge17Rank3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state16 steps17.reverse 4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge17Rank4Eq : rankPair (rankAfter state16 steps17.reverse 4)=edge17Rank4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state16 steps17.reverse 5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge17Rank5Eq : rankPair (rankAfter state16 steps17.reverse 5)=edge17Rank5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17Rank6 : ℕ × ℕ := eval% rankPair (rankAfter state16 steps17.reverse 6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem edge17Rank6Eq : rankPair (rankAfter state16 steps17.reverse 6)=edge17Rank6 := by decide +kernel
private def state17 : Saved := [edge17Rank0,edge17Rank1,edge17Rank2,edge17Rank3,edge17Rank4,edge17Rank5,edge17Rank6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows17 (k : ℕ) (hk : k≤6) :
    row (unpack state17) k = row (unpack (run state16 steps17)) k := by
  have point : row (unpack state17) k = rankAfter state16 steps17.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨edge17Rank0.1,edge17Rank0.2⟩ : Window) =
        rankAfter state16 steps17.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge17Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge17Rank1.1,edge17Rank1.2⟩ : Window) =
        rankAfter state16 steps17.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge17Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge17Rank2.1,edge17Rank2.2⟩ : Window) =
        rankAfter state16 steps17.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge17Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge17Rank3.1,edge17Rank3.2⟩ : Window) =
        rankAfter state16 steps17.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge17Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge17Rank4.1,edge17Rank4.2⟩ : Window) =
        rankAfter state16 steps17.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge17Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge17Rank5.1,edge17Rank5.2⟩ : Window) =
        rankAfter state16 steps17.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge17Rank5Eq.symm).trans
        (unpack_pair _)
    · change (⟨edge17Rank6.1,edge17Rank6.2⟩ : Window) =
        rankAfter state16 steps17.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) edge17Rank6Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state16 steps17 k hk)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good17 : Exact [64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low17 high17 state17 := by
  have legal : fits low16 high16 steps17=true := by decide +kernel
  have sound := run_exact steps17 [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low16 high16 state16 legal good16
  exact transfer_rows rows17 sound

private def steps18 : List Step := [⟨69209634,[0,0,0,0,0,0,184549374],[0,0,0,0,36696293,117349954,192937982]⟩,⟨75588028,[0,0,0,0,0,0,184549374],[0,0,0,0,26314584,112284321,192937982]⟩,⟨80653661,[0,0,0,0,0,0,184549374],[0,0,0,0,17311317,106968245,192937982]⟩,⟨85969737,[0,0,0,0,0,0,184549374],[0,0,0,0,7872533,103281054,192937982]⟩]
private def low18 : List ℕ := [0,0,0,0,0,0,184549374]
private def high18 : List ℕ := [0,0,0,0,7872533,103281054,192937982]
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

private def steps19 : List Step := [⟨89656928,[0,0,0,0,0,0,184549374],[0,0,0,0,0,97529461,192937982]⟩,⟨95408521,[0,0,0,0,0,0,184549374],[0,0,0,0,0,89435495,192937982]⟩,⟨103502487,[0,0,0,0,0,0,184549374],[0,0,0,0,0,85200642,192937982]⟩,⟨107737340,[0,0,0,0,0,0,184549374],[0,0,0,0,0,76342428,192937982]⟩]
private def low19 : List ℕ := [0,0,0,0,0,0,184549374]
private def high19 : List ℕ := [0,0,0,0,0,76342428,192937982]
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

private def steps20 : List Step := [⟨116595554,[0,0,0,0,0,0,184549374],[0,0,0,0,0,64514379,192937982]⟩,⟨128423603,[0,0,0,0,0,0,184549374],[0,0,0,0,0,62044765,192937982]⟩,⟨130893217,[0,0,0,0,0,0,184549374],[0,0,0,0,0,49158194,192937982]⟩,⟨143779788,[0,0,0,0,0,0,184549374],[0,0,0,0,0,46470794,192937982]⟩]
private def low20 : List ℕ := [0,0,0,0,0,0,184549374]
private def high20 : List ℕ := [0,0,0,0,0,46470794,192937982]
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

private def steps21 : List Step := [⟨146467188,[0,0,0,0,0,0,184549374],[0,0,0,0,0,38182216,192937982]⟩,⟨154755766,[0,0,0,0,0,0,184549374],[0,0,0,0,0,32464357,192937982]⟩,⟨160473625,[0,0,0,0,0,0,184549374],[0,0,0,0,0,23592302,192937982]⟩,⟨169345680,[0,0,0,0,0,0,184549374],[0,0,0,0,0,11196712,192937982]⟩]
private def low21 : List ℕ := [0,0,0,0,0,0,184549374]
private def high21 : List ℕ := [0,0,0,0,0,11196712,192937982]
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

private def steps22 : List Step := [⟨181741270,[0,0,0,0,0,0,184549374],[0,0,0,0,0,4749751,192937982]⟩,⟨188188231,[0,0,0,0,0,0,184549374],[0,0,0,0,0,1462698,192937982]⟩,⟨191475284,[0,0,0,0,0,0,184549374],[0,0,0,0,0,0,192937982]⟩,⟨198178383,[0,0,0,0,0,0,184549374],[0,0,0,0,0,0,192937982]⟩]
private def low22 : List ℕ := [0,0,0,0,0,0,184549374]
private def high22 : List ℕ := [0,0,0,0,0,0,192937982]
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

abbrev terminal := row (unpack state22) 6
theorem bounds (q : ℕ) (lower : 184549374≤q) (under : q<192937982) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 6 [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 6).testBit q :=
  good22 6 (by decide) q lower under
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
    (lookup (FourthPaged.dense 6 [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 6).testBit q=true ↔
      ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧
        s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q := by
  have h := dense_reach offsetWeight selectedPrimes primesNodup 6 q (le_refl _)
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

end R151Relation

namespace R151Relation
open Finset FourthWindow FourthQuotientCount
open scoped Classical

private abbrev terminal := shift SixBand.terminal 2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked :
    FourthWinFast.pop 8388608 (slice terminal.bits terminal.offset 184549376 8388608)=2029668 := by
  decide +kernel

private theorem at_point (q : ℕ) (lower : 184549376≤q) (under : q<192937984) :
    ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (q)) ↔ (expanded terminal).testBit q=true := by
  by_cases beyond : 2≤q
  · have lower' : 184549374≤q-2 := by omega
    have upper' : q-2<192937982 := by omega
    have bit := SixBand.bounds (q-2) lower' upper'
    simp only [expand_shift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,beyond,true_and]
    exact (selected_reach (q-2)).symm.trans (by rw [bit])
  · simp only [expand_shift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,beyond,false_and]

theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2
  let P (q : ℕ) : Prop := ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 474).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (q))
  have count := page_tally P terminal 184549376 8388608 2029668
    (fun q h => at_point (184549376+q) (by omega) (by omega)) (by decide) checked
  refine (congrArg Finset.card ?_).trans count
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter] <;> rfl

end R151Relation

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := R151Relation.result
