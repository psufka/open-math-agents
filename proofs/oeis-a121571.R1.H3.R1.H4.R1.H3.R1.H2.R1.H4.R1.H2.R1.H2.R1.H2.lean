import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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

private def low0 : List ℕ := [0,0,0,0,184549374]
private def high0 : List ℕ := [192937444,192937792,192937911,192937972,192937982]
private theorem good0 : Exact [] low0 high0 seed := init _ _

private def steps1 : List Step := [⟨10,[0,0,0,0,184549374],[192936911,192937454,192937802,192937921,192937982]⟩,⟨61,[0,0,0,0,184549374],[192935806,192936972,192937515,192937863,192937982]⟩,⟨119,[0,0,0,0,184549374],[192932978,192935925,192937091,192937634,192937982]⟩,⟨348,[0,0,0,0,184549374],[192929478,192933326,192936273,192937439,192937982]⟩,⟨543,[0,0,0,0,184549374],[192922212,192930021,192933869,192936816,192937982]⟩]
private def low1 : List ℕ := [0,0,0,0,184549374]
private def high1 : List ℕ := [192922212,192930021,192933869,192936816,192937982]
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

private def steps2 : List Step := [⟨1166,[0,0,0,0,184549374],[192911604,192923378,192931187,192935035,192937982]⟩,⟨2947,[0,0,0,0,184549374],[192900306,192914551,192926325,192934134,192937982]⟩,⟨3848,[0,0,0,0,184549374],[192883822,192904154,192918399,192930173,192937982]⟩,⟨7809,[0,0,0,0,184549374],[192858754,192891631,192911963,192926208,192937982]⟩,⟨11774,[0,0,0,0,184549374],[192820039,192870528,192903405,192923737,192937982]⟩]
private def low2 : List ℕ := [0,0,0,0,184549374]
private def high2 : List ℕ := [192820039,192870528,192903405,192923737,192937982]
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

private def steps3 : List Step := [⟨14245,[0,0,0,0,184549374],[192776593,192834284,192884773,192917650,192937982]⟩,⟨20332,[0,0,0,0,184549374],[192712962,192796925,192854616,192905105,192937982]⟩,⟨32877,[0,0,0,0,184549374],[192639957,192745839,192829802,192887493,192937982]⟩,⟨50489,[0,0,0,0,184549374],[192572120,192690446,192796328,192880291,192937982]⟩,⟨57691,[0,0,0,0,184549374],[192467519,192629811,192748137,192854019,192937982]⟩]
private def low3 : List ℕ := [0,0,0,0,184549374]
private def high3 : List ℕ := [192467519,192629811,192748137,192854019,192937982]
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

private def steps4 : List Step := [⟨83963,[0,0,0,0,184549374],[192353739,192551482,192713774,192832100,192937982]⟩,⟨105882,[0,0,0,0,184549374],[192198195,192459621,192657364,192819656,192937982]⟩,⟨118326,[0,0,0,0,184549374],[191947649,192316521,192577947,192775690,192937982]⟩,⟨162292,[0,0,0,0,184549374],[191676356,192109941,192478813,192740239,192937982]⟩,⟨197743,[0,0,0,0,184549374],[191405137,191874099,192307684,192676556,192937982]⟩]
private def low4 : List ℕ := [0,0,0,0,184549374]
private def high4 : List ℕ := [191405137,191874099,192307684,192676556,192937982]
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

private def steps5 : List Step := [⟨261426,[0,0,0,0,184549374],[191120398,191666563,192135525,192569110,192937982]⟩,⟨368872,[0,0,0,0,184549374],[190901111,191489270,192035435,192504397,192937982]⟩,⟨433585,[0,0,0,0,184549374],[190655332,191334696,191922855,192469020,192937982]⟩,⟨468962,[0,0,0,0,184549374],[190040358,191124294,191803658,192391817,192937982]⟩,⟨546165,[0,0,0,0,184549374],[189359440,190586523,191670459,192349823,192937982]⟩]
private def low5 : List ℕ := [0,0,0,0,184549374]
private def high5 : List ℕ := [189359440,190586523,191670459,192349823,192937982]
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

private def steps6 : List Step := [⟨588159,[0,0,0,0,184549374],[188479785,189947599,191174682,192258618,192937982]⟩,⟨679364,[0,0,0,0,184549374],[187603728,189159149,190626963,191854046,192937982]⟩,⟨1083936,[0,0,0,0,184549374],[186633979,188687664,190243085,191710899,192937982]⟩,⟨1227083,[0,0,0,0,184549374],[185694872,187861062,189914747,191470168,192937982]⟩,⟨1467814,[0,0,0,0,184549374],[184631131,187162686,189328876,191382561,192937982]⟩]
private def low6 : List ℕ := [0,0,0,0,184549374]
private def high6 : List ℕ := [184631131,187162686,189328876,191382561,192937982]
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

private def steps7 : List Step := [⟨1555421,[0,0,0,0,184549374],[183245253,186186552,188718107,190884297,192937982]⟩,⟨2053685,[0,0,0,0,184549374],[182058120,185298938,188240237,190771792,192937982]⟩,⟨2166190,[0,0,0,0,184549374],[180492039,184224310,187465128,190406427,192937982]⟩,⟨2531555,[0,0,0,0,184549374],[178745987,183023594,186755865,189996683,192937982]⟩,⟨2941299,[0,0,0,0,184549374],[177215273,181687286,185964893,189697164,192937982]⟩]
private def low7 : List ℕ := [0,0,0,0,184549374]
private def high7 : List ℕ := [177215273,181687286,185964893,189697164,192937982]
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

private def steps8 : List Step := [⟨3240818,[0,0,0,0,184549374],[174910827,180456091,184928104,189205711,192937982]⟩,⟨3732271,[0,0,0,0,184549374],[172861898,178643098,184188362,188660375,192937982]⟩,⟨4277607,[0,0,0,0,184549374],[170863928,177139505,182920705,188465969,192937982]⟩,⟨4472013,[0,0,0,0,184549374],[168801611,175335941,181611518,187392718,192937982]⟩,⟨5545264,[0,0,0,0,184549374],[166088044,174346875,180881205,187156782,192937982]⟩]
private def low8 : List ℕ := [0,0,0,0,184549374]
private def high8 : List ℕ := [166088044,174346875,180881205,187156782,192937982]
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

private def steps9 : List Step := [⟨5781200,[0,0,0,0,184549374],[161565188,171869244,180128075,186662405,192937982]⟩,⟨6275577,[0,0,0,0,184549374],[156777274,167840765,178144821,186403652,192937982]⟩,⟨6534330,[0,0,0,0,184549374],[151853027,163311604,174375095,184679151,192937982]⟩,⟨8258831,[0,0,0,0,184549374],[147831460,160111858,171570435,182633926,192937982]⟩,⟨10304056,[0,0,0,0,184549374],[144540480,158135516,170415914,181874491,192937982]⟩]
private def low9 : List ℕ := [0,0,0,0,184549374]
private def high9 : List ℕ := [144540480,158135516,170415914,181874491,192937982]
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

private def steps10 : List Step := [⟨11063491,[0,0,0,0,184549374],[141548127,155603971,169199007,181479405,192937982]⟩,⟨11458577,[0,0,0,0,184549374],[136468679,153006704,167062548,180657584,192937982]⟩,⟨12280398,[0,0,0,0,184549374],[130572117,148749077,165287102,179342946,192937982]⟩,⟨13595036,[0,0,0,0,184549374],[124232359,144167153,162344113,178882138,192937982]⟩,⟨14055844,[0,0,0,0,184549374],[116471060,138288203,158222997,176399957,192937982]⟩]
private def low10 : List ℕ := [0,0,0,0,184549374]
private def high10 : List ℕ := [116471060,138288203,158222997,176399957,192937982]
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

private def steps11 : List Step := [⟨16538025,[0,0,0,0,184549374],[110535833,133009085,154826228,174761022,192937982]⟩,⟨18176960,[0,0,0,0,184549374],[104182212,128712793,151186045,173003188,192937982]⟩,⟨19934794,[0,0,0,0,184549374],[98138508,124117006,148647587,171120839,192937982]⟩,⟨21817143,[0,0,0,0,184549374],[93229618,119955651,145934149,170464730,192937982]⟩,⟨22473252,[0,0,0,0,184549374],[84994325,115702870,142428903,168407401,192937982]⟩]
private def low11 : List ℕ := [0,0,0,0,184549374]
private def high11 : List ℕ := [84994325,115702870,142428903,168407401,192937982]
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

private def steps12 : List Step := [⟨24530581,[0,0,0,0,184549374],[72512931,109524906,140233451,166959484,192937982]⟩,⟨25978498,[0,0,0,0,184549374],[59512463,98491429,135503404,166211949,192937982]⟩,⟨26726033,[0,0,0,0,184549374],[46247142,86238496,125217462,162229437,192937982]⟩,⟨30708545,[0,0,0,0,184549374],[34880524,76955687,116947041,155926007,192937982]⟩,⟨37011975,[0,0,0,0,184549374],[21877446,71892499,113967662,153959016,192937982]⟩]
private def low12 : List ℕ := [0,0,0,0,184549374]
private def high12 : List ℕ := [21877446,71892499,113967662,153959016,192937982]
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

private def steps13 : List Step := [⟨38978966,[0,0,0,0,184549374],[7115088,60856412,110871465,152946628,192937982]⟩,⟨39991354,[0,0,0,0,184549374],[0,47106442,100847766,150862819,192937982]⟩,⟨42075163,[0,0,0,0,184549374],[0,28771908,89181605,142922929,192937982]⟩,⟨50015053,[0,0,0,0,184549374],[0,16972446,78786961,139196658,192937982]⟩,⟨53741324,[0,0,0,0,184549374],[0,6016258,70713770,132528285,192937982]⟩]
private def low13 : List ℕ := [0,0,0,0,184549374]
private def high13 : List ℕ := [0,6016258,70713770,132528285,192937982]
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

private def steps14 : List Step := [⟨60409697,[0,0,0,0,184549374],[0,0,66425955,131123467,192937982]⟩,⟨61814515,[0,0,0,0,184549374],[0,0,59030836,128240470,192937982]⟩,⟨64697512,[0,0,0,0,184549374],[0,0,48140320,123728348,192937982]⟩,⟨69209634,[0,0,0,0,184549374],[0,0,36696293,117349954,192937982]⟩,⟨75588028,[0,0,0,0,184549374],[0,0,26314584,112284321,192937982]⟩]
private def low14 : List ℕ := [0,0,0,0,184549374]
private def high14 : List ℕ := [0,0,26314584,112284321,192937982]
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

private def steps15 : List Step := [⟨80653661,[0,0,0,0,184549374],[0,0,17311317,106968245,192937982]⟩,⟨85969737,[0,0,0,0,184549374],[0,0,7872533,103281054,192937982]⟩,⟨89656928,[0,0,0,0,184549374],[0,0,0,97529461,192937982]⟩,⟨95408521,[0,0,0,0,184549374],[0,0,0,89435495,192937982]⟩,⟨103502487,[0,0,0,0,184549374],[0,0,0,85200642,192937982]⟩]
private def low15 : List ℕ := [0,0,0,0,184549374]
private def high15 : List ℕ := [0,0,0,85200642,192937982]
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

private def steps16 : List Step := [⟨107737340,[0,0,0,0,184549374],[0,0,0,76342428,192937982]⟩,⟨116595554,[0,0,0,0,184549374],[0,0,0,64514379,192937982]⟩,⟨128423603,[0,0,0,0,184549374],[0,0,0,62044765,192937982]⟩,⟨130893217,[0,0,0,0,184549374],[0,0,0,49158194,192937982]⟩,⟨143779788,[0,0,0,0,184549374],[0,0,0,46470794,192937982]⟩]
private def low16 : List ℕ := [0,0,0,0,184549374]
private def high16 : List ℕ := [0,0,0,46470794,192937982]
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

private def steps17 : List Step := [⟨146467188,[0,0,0,0,184549374],[0,0,0,38182216,192937982]⟩,⟨154755766,[0,0,0,0,184549374],[0,0,0,32464357,192937982]⟩,⟨160473625,[0,0,0,0,184549374],[0,0,0,23592302,192937982]⟩,⟨169345680,[0,0,0,0,184549374],[0,0,0,11196712,192937982]⟩,⟨181741270,[0,0,0,0,184549374],[0,0,0,4749751,192937982]⟩]
private def low17 : List ℕ := [0,0,0,0,184549374]
private def high17 : List ℕ := [0,0,0,4749751,192937982]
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

private def steps18 : List Step := [⟨188188231,[0,0,0,0,184549374],[0,0,0,1462698,192937982]⟩,⟨191475284,[0,0,0,0,184549374],[0,0,0,0,192937982]⟩]
private def low18 : List ℕ := [0,0,0,0,184549374]
private def high18 : List ℕ := [0,0,0,0,192937982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state18 : Saved := eval% run state17 steps18
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def edge18 : run state17 steps18=state18 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem good18 : Exact [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low18 high18 state18 := by
  have legal : fits low17 high17 steps18=true := by decide +kernel
  have sound := run_exact steps18 [181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] low17 high17 state17 legal good17
  rw [edge18] at sound
  exact sound

abbrev terminal := row (unpack state18) 4
theorem bounds (q : ℕ) (lower : 184549374≤q) (under : q<192937982) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 4 [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 4).testBit q :=
  good18 4 (by decide) q lower under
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
private def selectedPrimes : List ℕ := [463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7]
private def checkedPrimes : selectedPrimes.toFinset=(range 464).filter (fun p => 7≤p ∧ p.Prime) :=
  by decide +kernel
private def primesNodup : selectedPrimes.Nodup := by decide +kernel
private def checkedWeights : selectedPrimes.map offsetWeight = [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private theorem selected_reach (q : ℕ) :
    (lookup (FourthPaged.dense 4 [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 4).testBit q=true ↔
      ∃ s : Finset ℕ, s ⊆ (range 464).filter (fun p => 7≤p ∧ p.Prime) ∧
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

private def highOffsets : List ℕ := [8372721,8371775,8338530,8335049,8316616,8316487,8299865,8288142,8283154,8281295,8276449,8259400,8242412,8241056,8236210,8203593,8168012,8153611,8144784,8141507,8139748,8129307,8097606,8080680,8055507,8050285,8036422,8006570,7983659,7949483,7910197,7898093,7826439,7816204,7798592,7735217,7719179,7714192,7707279,7690142,7678940,7655199,7641336,7632033,7625186,7586303,7575614,7516709,7488675,7400412,7394176,7381772,7380313,7327550,7312193,7280398,7253384,7241984,7214891,7180528,7157675,7150762,7101398,7058083,6999090,6985227,6980879,6978955,6975782,6966657,6959744,6939604,6926418,6919505,6833378,6828532,6819515,6814669,6755676,6708880,6696867,6597275,6580696,6564658,6558782,6558653,6524419,6505849,6501566,6490372,6489426,6484578,6358707,6353861,6322846,6310548,6271262,6259158,6225825,6215257,6202071,6177269,6163406,6096282,6080997,6067134,6040758,5961345,5949445,5944090,5933855,5852868,5849740,5828469,5758875,5749684,5742837,5741263,5702598,5606326,5603049,5569716,5554359,5518740,5511827,5336847,5201910,5196759,5175734,5116741,5093433,5057932,5044069,4941761,4862631,4806824,4771203,4732538,4714926,4698347,4676433,4619217,4513428,4501324,4457423,4444237,4440497,4437324,4428199,4401823,4387960,4294920,4213933,4158409,4119940,4115094,4042238,4023668,3985003,3983429,3967391,3946120,3876526,3845215,3753993,3687367,3557824,3454498,3417900,3367559,3358907,3220417,3059412,2980282,2957092,2818488,2805302,2798389,2670365,2575751,2561888,2537086,2519474,2456099,2403303,2344494,2237591,2232745,2209557,2101080,1962866,1919642,1905779,1799990,1696664,1581482,1485210,1444971,1301578,1222448,1040555,922953,761640,645469,479757,474911,462145,266844,37293]

private abbrev lowWindow := shift FourBand.terminal 2
private abbrev terminal := union lowWindow ⟨184549376,mark highOffsets⟩

private theorem low_at (q : ℕ) (lower : 184549376≤q) (upper : q<192937984) :
    (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 464).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ↔ (expanded lowWindow).testBit q=true := by
  have beyond : 2≤q := by omega
  have lower' : 184549374≤q-2 := by omega
  have upper' : q-2<192937982 := by omega
  have bit := FourBand.bounds (q-2) lower' upper'
  simp only [lowWindow,expand_shift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,beyond,true_and]
  exact (selected_reach (q-2)).symm.trans (by rw [bit])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem translated :
    highOffsets.map (fun i => 184549376+i) = (((List.range 209).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x3b2207740d99120040081103b82dcb04df0074304bb8429910970054c04bb87f6922bf43841089ec0ccd01b7c28c91ef54421e1895414660d89c749c165fc8580265d82f4845f9827fb11330f78f0fa98137b06c0442f10af085cbd0d89c245706afc97e30a704e6191b60958c7061703074016ccce1b0eff47c331a6182c881a754863b165141b0130350a933399c43627043f007840319423a506c044eac0ce081b01541bc12ee08ce412ee399c4b6cc0bbb585081030c3ea605bd00081216e8488a042ec2bba00ec812f07aebc12ee1e49c300a265d82f48208d429480ce0860e20d89d06340eed4362719c2136350b9f014eb09fed3c5b030e0531743f6823e706afc062625c2578100333482350eff48b2306c06ab8483c64141f14884e67116c308aad0d89d8fa44d468d9ff22c9497091133040c315668df80674f42f482adf4338203a700c6508e9467080d89d6b704f16cd8e42591412ee47260488a25c2406260fa98531743f687a4f5915904427e81d939e23bd8c4a5087321cfa9d3b5351a16a5a1d6c0ce081b017d06171960d89c60e211330f78f338f0e5b96865c12ee16a51a7bd86f98a8d80d89d9d3d64e79c1ee5e0409d2f8c085351ab1a15cb629d885c5cba1d4012ee0c77afae5e02bc91ad >>> (18*i)) &&& 262143); (v,v::z.2)) (184549376,[])).2) := by decide +kernel

private theorem at_point (q : ℕ) (lower : 184549376≤q) (upper : q<192937984) :
    (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 464).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈((((List.range 209).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x3b2207740d99120040081103b82dcb04df0074304bb8429910970054c04bb87f6922bf43841089ec0ccd01b7c28c91ef54421e1895414660d89c749c165fc8580265d82f4845f9827fb11330f78f0fa98137b06c0442f10af085cbd0d89c245706afc97e30a704e6191b60958c7061703074016ccce1b0eff47c331a6182c881a754863b165141b0130350a933399c43627043f007840319423a506c044eac0ce081b01541bc12ee08ce412ee399c4b6cc0bbb585081030c3ea605bd00081216e8488a042ec2bba00ec812f07aebc12ee1e49c300a265d82f48208d429480ce0860e20d89d06340eed4362719c2136350b9f014eb09fed3c5b030e0531743f6823e706afc062625c2578100333482350eff48b2306c06ab8483c64141f14884e67116c308aad0d89d8fa44d468d9ff22c9497091133040c315668df80674f42f482adf4338203a700c6508e9467080d89d6b704f16cd8e42591412ee47260488a25c2406260fa98531743f687a4f5915904427e81d939e23bd8c4a5087321cfa9d3b5351a16a5a1d6c0ce081b017d06171960d89c60e211330f78f338f0e5b96865c12ee16a51a7bd86f98a8d80d89d9d3d64e79c1ee5e0409d2f8c085351ab1a15cb629d885c5cba1d4012ee0c77afae5e02bc91ad >>> (18*i)) &&& 262143); (v,v::z.2)) (184549376,[])).2) : List ℕ)) q ↔ (expanded terminal).testBit q=true := by
  have high : (expanded (⟨184549376,mark highOffsets⟩ : Window)).testBit q=true ↔
      q∈((((List.range 209).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x3b2207740d99120040081103b82dcb04df0074304bb8429910970054c04bb87f6922bf43841089ec0ccd01b7c28c91ef54421e1895414660d89c749c165fc8580265d82f4845f9827fb11330f78f0fa98137b06c0442f10af085cbd0d89c245706afc97e30a704e6191b60958c7061703074016ccce1b0eff47c331a6182c881a754863b165141b0130350a933399c43627043f007840319423a506c044eac0ce081b01541bc12ee08ce412ee399c4b6cc0bbb585081030c3ea605bd00081216e8488a042ec2bba00ec812f07aebc12ee1e49c300a265d82f48208d429480ce0860e20d89d06340eed4362719c2136350b9f014eb09fed3c5b030e0531743f6823e706afc062625c2578100333482350eff48b2306c06ab8483c64141f14884e67116c308aad0d89d8fa44d468d9ff22c9497091133040c315668df80674f42f482adf4338203a700c6508e9467080d89d6b704f16cd8e42591412ee47260488a25c2406260fa98531743f687a4f5915904427e81d939e23bd8c4a5087321cfa9d3b5351a16a5a1d6c0ce081b017d06171960d89c60e211330f78f338f0e5b96865c12ee16a51a7bd86f98a8d80d89d9d3d64e79c1ee5e0409d2f8c085351ab1a15cb629d885c5cba1d4012ee0c77afae5e02bc91ad >>> (18*i)) &&& 262143); (v,v::z.2)) (184549376,[])).2) : List ℕ) := by
    simp only [expanded,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,lower,true_and,
      mark_mem, ← translated]
    constructor
    · intro hit
      exact List.mem_map.mpr ⟨q-184549376,hit,by omega⟩
    · intro hit
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp hit
      have same : q-184549376=i := by omega
      exact same.symm ▸ hi
  rw [terminal,expand_union,Nat.testBit_lor,Bool.or_eq_true, ← low_at q lower upper,high]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked : FourthWinFast.pop 8388608 (slice terminal.bits terminal.offset 184549376 8388608)=8323385 :=
  by decide +kernel

theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2
  have count := page_tally (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 464).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈((((List.range 209).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x3b2207740d99120040081103b82dcb04df0074304bb8429910970054c04bb87f6922bf43841089ec0ccd01b7c28c91ef54421e1895414660d89c749c165fc8580265d82f4845f9827fb11330f78f0fa98137b06c0442f10af085cbd0d89c245706afc97e30a704e6191b60958c7061703074016ccce1b0eff47c331a6182c881a754863b165141b0130350a933399c43627043f007840319423a506c044eac0ce081b01541bc12ee08ce412ee399c4b6cc0bbb585081030c3ea605bd00081216e8488a042ec2bba00ec812f07aebc12ee1e49c300a265d82f48208d429480ce0860e20d89d06340eed4362719c2136350b9f014eb09fed3c5b030e0531743f6823e706afc062625c2578100333482350eff48b2306c06ab8483c64141f14884e67116c308aad0d89d8fa44d468d9ff22c9497091133040c315668df80674f42f482adf4338203a700c6508e9467080d89d6b704f16cd8e42591412ee47260488a25c2406260fa98531743f687a4f5915904427e81d939e23bd8c4a5087321cfa9d3b5351a16a5a1d6c0ce081b017d06171960d89c60e211330f78f338f0e5b96865c12ee16a51a7bd86f98a8d80d89d9d3d64e79c1ee5e0409d2f8c085351ab1a15cb629d885c5cba1d4012ee0c77afae5e02bc91ad >>> (18*i)) &&& 262143); (v,v::z.2)) (184549376,[])).2) : List ℕ)) terminal 184549376 8388608 8323385
    (fun q h => at_point (184549376+q) (by omega) (by omega)) (by decide) checked
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [mem_filter] <;> rfl

end R149Relation

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := R149Relation.result
