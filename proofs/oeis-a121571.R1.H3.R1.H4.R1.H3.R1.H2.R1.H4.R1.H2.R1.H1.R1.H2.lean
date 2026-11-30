import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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

private def low0 : List ℕ := [0,0,0,0,176160766]
private def high0 : List ℕ := [184548836,184549184,184549303,184549364,184549374]
private theorem good0 : Exact [] low0 high0 seed := init _ _

private def steps1 : List Step := [⟨10,[0,0,0,0,176160766],[184548303,184548846,184549194,184549313,184549374]⟩,⟨61,[0,0,0,0,176160766],[184547198,184548364,184548907,184549255,184549374]⟩,⟨119,[0,0,0,0,176160766],[184544370,184547317,184548483,184549026,184549374]⟩,⟨348,[0,0,0,0,176160766],[184540870,184544718,184547665,184548831,184549374]⟩,⟨543,[0,0,0,0,176160766],[184533604,184541413,184545261,184548208,184549374]⟩]
private def low1 : List ℕ := [0,0,0,0,176160766]
private def high1 : List ℕ := [184533604,184541413,184545261,184548208,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed steps1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge1 : run seed steps1=state1 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [543,348,119,61,10] low1 high1 state1 := by
  have legal : fits low0 high0 steps1=true := by decide +kernel
  have sound := run_exact steps1 [] low0 high0 seed legal good0
  rw [edge1] at sound
  exact sound

private def steps2 : List Step := [⟨1166,[0,0,0,0,176160766],[184522996,184534770,184542579,184546427,184549374]⟩,⟨2947,[0,0,0,0,176160766],[184511698,184525943,184537717,184545526,184549374]⟩,⟨3848,[0,0,0,0,176160766],[184495214,184515546,184529791,184541565,184549374]⟩,⟨7809,[0,0,0,0,176160766],[184470146,184503023,184523355,184537600,184549374]⟩,⟨11774,[0,0,0,0,176160766],[184431431,184481920,184514797,184535129,184549374]⟩]
private def low2 : List ℕ := [0,0,0,0,176160766]
private def high2 : List ℕ := [184431431,184481920,184514797,184535129,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 steps2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge2 : run state1 steps2=state2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [11774,7809,3848,2947,1166,543,348,119,61,10] low2 high2 state2 := by
  have legal : fits low1 high1 steps2=true := by decide +kernel
  have sound := run_exact steps2 [543,348,119,61,10] low1 high1 state1 legal good1
  rw [edge2] at sound
  exact sound

private def steps3 : List Step := [⟨14245,[0,0,0,0,176160766],[184387985,184445676,184496165,184529042,184549374]⟩,⟨20332,[0,0,0,0,176160766],[184324354,184408317,184466008,184516497,184549374]⟩,⟨32877,[0,0,0,0,176160766],[184251349,184357231,184441194,184498885,184549374]⟩,⟨50489,[0,0,0,0,176160766],[184183512,184301838,184407720,184491683,184549374]⟩,⟨57691,[0,0,0,0,176160766],[184078911,184241203,184359529,184465411,184549374]⟩]
private def low3 : List ℕ := [0,0,0,0,176160766]
private def high3 : List ℕ := [184078911,184241203,184359529,184465411,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 steps3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge3 : run state2 steps3=state3 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low3 high3 state3 := by
  have legal : fits low2 high2 steps3=true := by decide +kernel
  have sound := run_exact steps3 [11774,7809,3848,2947,1166,543,348,119,61,10] low2 high2 state2 legal good2
  rw [edge3] at sound
  exact sound

private def steps4 : List Step := [⟨83963,[0,0,0,0,176160766],[183965131,184162874,184325166,184443492,184549374]⟩,⟨105882,[0,0,0,0,176160766],[183809587,184071013,184268756,184431048,184549374]⟩,⟨118326,[0,0,0,0,176160766],[183559041,183927913,184189339,184387082,184549374]⟩,⟨162292,[0,0,0,0,176160766],[183287748,183721333,184090205,184351631,184549374]⟩,⟨197743,[0,0,0,0,176160766],[183016529,183485491,183919076,184287948,184549374]⟩]
private def low4 : List ℕ := [0,0,0,0,176160766]
private def high4 : List ℕ := [183016529,183485491,183919076,184287948,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 steps4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge4 : run state3 steps4=state4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low4 high4 state4 := by
  have legal : fits low3 high3 steps4=true := by decide +kernel
  have sound := run_exact steps4 [57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low3 high3 state3 legal good3
  rw [edge4] at sound
  exact sound

private def steps5 : List Step := [⟨261426,[0,0,0,0,176160766],[182731790,183277955,183746917,184180502,184549374]⟩,⟨368872,[0,0,0,0,176160766],[182512503,183100662,183646827,184115789,184549374]⟩,⟨433585,[0,0,0,0,176160766],[182266724,182946088,183534247,184080412,184549374]⟩,⟨468962,[0,0,0,0,176160766],[181651750,182735686,183415050,184003209,184549374]⟩,⟨546165,[0,0,0,0,176160766],[180970832,182197915,183281851,183961215,184549374]⟩]
private def low5 : List ℕ := [0,0,0,0,176160766]
private def high5 : List ℕ := [180970832,182197915,183281851,183961215,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 steps5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge5 : run state4 steps5=state5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low5 high5 state5 := by
  have legal : fits low4 high4 steps5=true := by decide +kernel
  have sound := run_exact steps5 [197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low4 high4 state4 legal good4
  rw [edge5] at sound
  exact sound

private def steps6 : List Step := [⟨588159,[0,0,0,0,176160766],[180091177,181558991,182786074,183870010,184549374]⟩,⟨679364,[0,0,0,0,176160766],[179215120,180770541,182238355,183465438,184549374]⟩,⟨1083936,[0,0,0,0,176160766],[178245371,180299056,181854477,183322291,184549374]⟩,⟨1227083,[0,0,0,0,176160766],[177306264,179472454,181526139,183081560,184549374]⟩,⟨1467814,[0,0,0,0,176160766],[176242523,178774078,180940268,182993953,184549374]⟩]
private def low6 : List ℕ := [0,0,0,0,176160766]
private def high6 : List ℕ := [176242523,178774078,180940268,182993953,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : Saved := eval% run state5 steps6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge6 : run state5 steps6=state6 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact [1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low6 high6 state6 := by
  have legal : fits low5 high5 steps6=true := by decide +kernel
  have sound := run_exact steps6 [546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low5 high5 state5 legal good5
  rw [edge6] at sound
  exact sound

private def steps7 : List Step := [⟨1555421,[0,0,0,0,176160766],[174856645,177797944,180329499,182495689,184549374]⟩,⟨2053685,[0,0,0,0,176160766],[173669512,176910330,179851629,182383184,184549374]⟩,⟨2166190,[0,0,0,0,176160766],[172103431,175835702,179076520,182017819,184549374]⟩,⟨2531555,[0,0,0,0,176160766],[170357379,174634986,178367257,181608075,184549374]⟩,⟨2941299,[0,0,0,0,176160766],[168826665,173298678,177576285,181308556,184549374]⟩]
private def low7 : List ℕ := [0,0,0,0,176160766]
private def high7 : List ℕ := [168826665,173298678,177576285,181308556,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state7 : Saved := eval% run state6 steps7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge7 : run state6 steps7=state7 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good7 : Exact [2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low7 high7 state7 := by
  have legal : fits low6 high6 steps7=true := by decide +kernel
  have sound := run_exact steps7 [1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low6 high6 state6 legal good6
  rw [edge7] at sound
  exact sound

private def steps8 : List Step := [⟨3240818,[0,0,0,0,176160766],[166522219,172067483,176539496,180817103,184549374]⟩,⟨3732271,[0,0,0,0,176160766],[164473290,170254490,175799754,180271767,184549374]⟩,⟨4277607,[0,0,0,0,176160766],[162475320,168750897,174532097,180077361,184549374]⟩,⟨4472013,[0,0,0,0,176160766],[160413003,166947333,173222910,179004110,184549374]⟩,⟨5545264,[0,0,0,0,176160766],[157699436,165958267,172492597,178768174,184549374]⟩]
private def low8 : List ℕ := [0,0,0,0,176160766]
private def high8 : List ℕ := [157699436,165958267,172492597,178768174,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state8 : Saved := eval% run state7 steps8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge8 : run state7 steps8=state8 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good8 : Exact [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low8 high8 state8 := by
  have legal : fits low7 high7 steps8=true := by decide +kernel
  have sound := run_exact steps8 [2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low7 high7 state7 legal good7
  rw [edge8] at sound
  exact sound

private def steps9 : List Step := [⟨5781200,[0,0,0,0,176160766],[153176580,163480636,171739467,178273797,184549374]⟩,⟨6275577,[0,0,0,0,176160766],[148388666,159452157,169756213,178015044,184549374]⟩,⟨6534330,[0,0,0,0,176160766],[143464419,154922996,165986487,176290543,184549374]⟩,⟨8258831,[0,0,0,0,176160766],[139442852,151723250,163181827,174245318,184549374]⟩,⟨10304056,[0,0,0,0,176160766],[136151872,149746908,162027306,173485883,184549374]⟩]
private def low9 : List ℕ := [0,0,0,0,176160766]
private def high9 : List ℕ := [136151872,149746908,162027306,173485883,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state9 : Saved := eval% run state8 steps9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge9 : run state8 steps9=state9 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good9 : Exact [10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low9 high9 state9 := by
  have legal : fits low8 high8 steps9=true := by decide +kernel
  have sound := run_exact steps9 [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low8 high8 state8 legal good8
  rw [edge9] at sound
  exact sound

private def steps10 : List Step := [⟨11063491,[0,0,0,0,176160766],[133159519,147215363,160810399,173090797,184549374]⟩,⟨11458577,[0,0,0,0,176160766],[128080071,144618096,158673940,172268976,184549374]⟩,⟨12280398,[0,0,0,0,176160766],[122183509,140360469,156898494,170954338,184549374]⟩,⟨13595036,[0,0,0,0,176160766],[115843751,135778545,153955505,170493530,184549374]⟩,⟨14055844,[0,0,0,0,176160766],[108082452,129899595,149834389,168011349,184549374]⟩]
private def low10 : List ℕ := [0,0,0,0,176160766]
private def high10 : List ℕ := [108082452,129899595,149834389,168011349,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state10 : Saved := eval% run state9 steps10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge10 : run state9 steps10=state10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good10 : Exact [14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low10 high10 state10 := by
  have legal : fits low9 high9 steps10=true := by decide +kernel
  have sound := run_exact steps10 [10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low9 high9 state9 legal good9
  rw [edge10] at sound
  exact sound

private def steps11 : List Step := [⟨16538025,[0,0,0,0,176160766],[102147225,124620477,146437620,166372414,184549374]⟩,⟨18176960,[0,0,0,0,176160766],[95793604,120324185,142797437,164614580,184549374]⟩,⟨19934794,[0,0,0,0,176160766],[89749900,115728398,140258979,162732231,184549374]⟩,⟨21817143,[0,0,0,0,176160766],[84841010,111567043,137545541,162076122,184549374]⟩,⟨22473252,[0,0,0,0,176160766],[76605717,107314262,134040295,160018793,184549374]⟩]
private def low11 : List ℕ := [0,0,0,0,176160766]
private def high11 : List ℕ := [76605717,107314262,134040295,160018793,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state11 : Saved := eval% run state10 steps11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge11 : run state10 steps11=state11 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good11 : Exact [22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low11 high11 state11 := by
  have legal : fits low10 high10 steps11=true := by decide +kernel
  have sound := run_exact steps11 [14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low10 high10 state10 legal good10
  rw [edge11] at sound
  exact sound

private def steps12 : List Step := [⟨24530581,[0,0,0,0,176160766],[64124323,101136298,131844843,158570876,184549374]⟩,⟨25978498,[0,0,0,0,176160766],[51123855,90102821,127114796,157823341,184549374]⟩,⟨26726033,[0,0,0,0,176160766],[37858534,77849888,116828854,153840829,184549374]⟩,⟨30708545,[0,0,0,0,176160766],[26491916,68567079,108558433,147537399,184549374]⟩,⟨37011975,[0,0,0,0,176160766],[13488838,63503891,105579054,145570408,184549374]⟩]
private def low12 : List ℕ := [0,0,0,0,176160766]
private def high12 : List ℕ := [13488838,63503891,105579054,145570408,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state12 : Saved := eval% run state11 steps12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge12 : run state11 steps12=state12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good12 : Exact [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low12 high12 state12 := by
  have legal : fits low11 high11 steps12=true := by decide +kernel
  have sound := run_exact steps12 [22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low11 high11 state11 legal good11
  rw [edge12] at sound
  exact sound

private def steps13 : List Step := [⟨38978966,[0,0,0,0,176160766],[0,52467804,102482857,144558020,184549374]⟩,⟨39991354,[0,0,0,0,176160766],[0,38717834,92459158,142474211,184549374]⟩,⟨42075163,[0,0,0,0,176160766],[0,20383300,80792997,134534321,184549374]⟩,⟨50015053,[0,0,0,0,176160766],[0,8583838,70398353,130808050,184549374]⟩,⟨53741324,[0,0,0,0,176160766],[0,0,62325162,124139677,184549374]⟩]
private def low13 : List ℕ := [0,0,0,0,176160766]
private def high13 : List ℕ := [0,0,62325162,124139677,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state13 : Saved := eval% run state12 steps13
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge13 : run state12 steps13=state13 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good13 : Exact [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low13 high13 state13 := by
  have legal : fits low12 high12 steps13=true := by decide +kernel
  have sound := run_exact steps13 [37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low12 high12 state12 legal good12
  rw [edge13] at sound
  exact sound

private def steps14 : List Step := [⟨60409697,[0,0,0,0,176160766],[0,0,58037347,122734859,184549374]⟩,⟨61814515,[0,0,0,0,176160766],[0,0,50642228,119851862,184549374]⟩,⟨64697512,[0,0,0,0,176160766],[0,0,39751712,115339740,184549374]⟩,⟨69209634,[0,0,0,0,176160766],[0,0,28307685,108961346,184549374]⟩,⟨75588028,[0,0,0,0,176160766],[0,0,17925976,103895713,184549374]⟩]
private def low14 : List ℕ := [0,0,0,0,176160766]
private def high14 : List ℕ := [0,0,17925976,103895713,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state14 : Saved := eval% run state13 steps14
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge14 : run state13 steps14=state14 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good14 : Exact [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low14 high14 state14 := by
  have legal : fits low13 high13 steps14=true := by decide +kernel
  have sound := run_exact steps14 [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low13 high13 state13 legal good13
  rw [edge14] at sound
  exact sound

private def steps15 : List Step := [⟨80653661,[0,0,0,0,176160766],[0,0,8922709,98579637,184549374]⟩,⟨85969737,[0,0,0,0,176160766],[0,0,0,94892446,184549374]⟩,⟨89656928,[0,0,0,0,176160766],[0,0,0,89140853,184549374]⟩,⟨95408521,[0,0,0,0,176160766],[0,0,0,81046887,184549374]⟩,⟨103502487,[0,0,0,0,176160766],[0,0,0,76812034,184549374]⟩]
private def low15 : List ℕ := [0,0,0,0,176160766]
private def high15 : List ℕ := [0,0,0,76812034,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state15 : Saved := eval% run state14 steps15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge15 : run state14 steps15=state15 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good15 : Exact [103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low15 high15 state15 := by
  have legal : fits low14 high14 steps15=true := by decide +kernel
  have sound := run_exact steps15 [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low14 high14 state14 legal good14
  rw [edge15] at sound
  exact sound

private def steps16 : List Step := [⟨107737340,[0,0,0,0,176160766],[0,0,0,67953820,184549374]⟩,⟨116595554,[0,0,0,0,176160766],[0,0,0,56125771,184549374]⟩,⟨128423603,[0,0,0,0,176160766],[0,0,0,53656157,184549374]⟩,⟨130893217,[0,0,0,0,176160766],[0,0,0,40769586,184549374]⟩,⟨143779788,[0,0,0,0,176160766],[0,0,0,38082186,184549374]⟩]
private def low16 : List ℕ := [0,0,0,0,176160766]
private def high16 : List ℕ := [0,0,0,38082186,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state16 : Saved := eval% run state15 steps16
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge16 : run state15 steps16=state16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good16 : Exact [143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low16 high16 state16 := by
  have legal : fits low15 high15 steps16=true := by decide +kernel
  have sound := run_exact steps16 [103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low15 high15 state15 legal good15
  rw [edge16] at sound
  exact sound

private def steps17 : List Step := [⟨146467188,[0,0,0,0,176160766],[0,0,0,29793608,184549374]⟩,⟨154755766,[0,0,0,0,176160766],[0,0,0,24075749,184549374]⟩,⟨160473625,[0,0,0,0,176160766],[0,0,0,15203694,184549374]⟩,⟨169345680,[0,0,0,0,176160766],[0,0,0,2808104,184549374]⟩,⟨181741270,[0,0,0,0,176160766],[0,0,0,0,184549374]⟩]
private def low17 : List ℕ := [0,0,0,0,176160766]
private def high17 : List ℕ := [0,0,0,0,184549374]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state17 : Saved := eval% run state16 steps17
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge17 : run state16 steps17=state17 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good17 : Exact [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low17 high17 state17 := by
  have legal : fits low16 high16 steps17=true := by decide +kernel
  have sound := run_exact steps17 [143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low16 high16 state16 legal good16
  rw [edge17] at sound
  exact sound

abbrev terminal := row (unpack state17) 4
theorem bounds (q : ℕ) (lower : 176160766≤q) (under : q<184549374) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 4 [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 4).testBit q :=
  good17 4 (by decide) q lower under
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
private def selectedPrimes : List ℕ := [457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7]
private def checkedPrimes : selectedPrimes.toFinset=(range 459).filter (fun p => 7≤p ∧ p.Prime) :=
  by decide +kernel
private def primesNodup : selectedPrimes.Nodup := by decide +kernel
private def checkedWeights : selectedPrimes.map offsetWeight = [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private theorem selected_reach (q : ℕ) :
    (lookup (FourthPaged.dense 4 [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 4).testBit q=true ↔
      ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧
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

private def mark : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mark xs

private theorem mark_mem (xs : List ℕ) (i : ℕ) :
    (mark xs).testBit i = true ↔ i∈xs := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    simp only [mark,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,List.mem_cons]
    exact or_congr (by omega) Iff.rfl

private def highOffsets : List ℕ := [433345,2072280,2315694,2971803,3954629,4554461,4610738,5015269,5029132,5712463,6329907,6368572,6436810,6477049,6668067,6897618,7092919,7151728,7224584,7546814,7553727,8115984,8194644,8212256,8250921,8306249]

private abbrev lowWindow := shift FourBand.terminal 2
private abbrev terminal := union lowWindow ⟨176160768,mark highOffsets⟩

private theorem low_at (q : ℕ) (lower : 176160768≤q) (upper : q<184549376) :
    (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ↔ (expanded lowWindow).testBit q=true := by
  have beyond : 2≤q := by omega
  have lower' : 176160766≤q-2 := by omega
  have upper' : q-2<184549374 := by omega
  have bit := FourBand.bounds (q-2) lower' upper'
  simp only [lowWindow,expand_shift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,beyond,true_and]
  exact (selected_reach (q-2)).symm.trans (by rw [bit])

private theorem at_point (q : ℕ) (lower : 176160768≤q) (upper : q<184549376) :
    (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈([176594113,178233048,178476462,179132571,180115397,180715229,180771506,181176037,181189900,181873231,182490675,182529340,182597578,182637817,182828835,183058386,183253687,183312496,183385352,183707582,183714495,184276752,184355412,184373024,184411689,184467017] : List ℕ)) q ↔ (expanded terminal).testBit q=true := by
  have high : (expanded (⟨176160768,mark highOffsets⟩ : Window)).testBit q=true ↔
      q∈([176594113,178233048,178476462,179132571,180115397,180715229,180771506,181176037,181189900,181873231,182490675,182529340,182597578,182637817,182828835,183058386,183253687,183312496,183385352,183707582,183714495,184276752,184355412,184373024,184411689,184467017] : List ℕ) := by
    simp only [expanded,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,lower,true_and,
      mark_mem,highOffsets,List.mem_cons,List.not_mem_nil,or_false]
    omega
  rw [terminal,expand_union,Nat.testBit_lor,Bool.or_eq_true, ← low_at q lower upper,high]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked : FourthWinFast.pop 8388608 (slice terminal.bits terminal.offset 176160768 8388608)=8331158 :=
  by decide +kernel

theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2
  have count := page_tally (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈([176594113,178233048,178476462,179132571,180115397,180715229,180771506,181176037,181189900,181873231,182490675,182529340,182597578,182637817,182828835,183058386,183253687,183312496,183385352,183707582,183714495,184276752,184355412,184373024,184411689,184467017] : List ℕ)) terminal 176160768 8388608 8331158
    (fun q h => at_point (176160768+q) (by omega) (by omega)) (by decide) checked
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [mem_filter] <;> rfl

end R149Relation

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := R149Relation.result
