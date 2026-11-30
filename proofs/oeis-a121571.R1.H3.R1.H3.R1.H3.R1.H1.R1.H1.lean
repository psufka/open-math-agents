import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq


namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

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
open Finset

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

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

def ExactRows (w : ℕ → ℕ) (P : Finset ℕ) (C H : ℕ) (old : List ℕ) : Prop :=
  ∀ k q, k ≤ C → q ≤ H → ((lookup old k).testBit q = true ↔ Reach w P k q)

theorem start_exact (w : ℕ → ℕ) (C H : ℕ) : ExactRows w ∅ C H [1] := by
  intro k q _ _
  cases k with
  | zero => simp [lookup,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k =>
    simp only [lookup, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨s,sub,sz,_⟩
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz

theorem advance_exact {w : ℕ → ℕ} {P : Finset ℕ} {C H p : ℕ} {old : List ℕ}
    (prev : ExactRows w P C H old) (fresh : p ∉ P) :
    ExactRows w (insert p P) C H (advance C H (w p) old) := by
  intro k q cardBound qBound
  have idx : k < C+1 := by omega
  have get : lookup (advance C H (w p) old) k = newCell H (w p) old k := by
    simp [advance, lookup, List.getElem?_range idx]
  rw [get]
  cases k with
  | zero =>
    change ((lookup old 0).testBit q = true ↔ _)
    rw [prev 0 q (Nat.zero_le _) qBound,empty_card,empty_card]
  | succ k =>
    rw [reach_step fresh]
    by_cases fits : w p ≤ H
    · simp only [newCell, if_pos fits, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      rw [prev (k+1) q cardBound qBound]
      by_cases reached : w p ≤ q
      · have smaller : q-w p ≤ H-w p := by omega
        rw [trim_bit _ _ _ smaller,prev k (q-w p) (by omega) (by omega)]
      · simp [reached]
    · have under : ¬ w p ≤ q := by omega
      simp [newCell, fits, under, prev (k+1) q cardBound qBound]

/-- Force each quotient bitmap to a numeral before reusing it in several rows. -/
def strictRows {α : Type} : List ℕ → (List ℕ → α) → α
  | [], done => done []
  | v::tail, done => match v with
    | 0 => strictRows tail (fun rest => done (0::rest))
    | pred+1 => strictRows tail (fun rest => done ((pred+1)::rest))

theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount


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

def sumN (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

def countBits (n x : Nat) : Nat :=
  let m := ((1 <<< (32*n))-1)/4294967295
  sumN 32 (fun i => ((x >>> i) &&& m) % 4294967295)

def missing (v l : Nat) := (v % (1 <<< l)) ^^^ ((1 <<< l)-1)


theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem bits_eq (n x : ℕ) : countBits n x=FourthPop.fastCount n x := by
  simp [countBits,FourthPop.fastCount,FourthPop.fastMask,sumN_eq]


end FourthNative
namespace FourthPaged

universe u

def forceNat {β : Type u} (x : Nat) (cont : Nat → β) : β :=
  match x with | 0 => cont 0 | n+1 => cont (n+1)


def strictSum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x::xs, acc => forceNat (acc+f x) (fun value => strictSum f xs value)


@[simp] theorem forceNat_eq {β : Type u} (x : ℕ) (cont : ℕ → β) : forceNat x cont = cont x := by
  cases x <;> rfl



theorem strictSum_eq (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
    strictSum f xs acc = acc+(xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp [strictSum]
  | cons x xs ih => simp [strictSum,ih,Nat.add_assoc]




def denseCell (w : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => FourthQuotientCount.lookup old 0
  | k+1 => FourthQuotientCount.lookup old (k+1) ||| (FourthQuotientCount.lookup old k <<< w)

def denseUp (C w : ℕ) (old : List ℕ) := (List.range (C+1)).map (denseCell w old)

def dense (C : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => denseUp C w (dense C ws)


def limited (C H : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => FourthQuotientCount.advance C H w (limited C H ws)

theorem dense_limited (C H : ℕ) (ws : List ℕ) (k q : ℕ) (hk:k ≤ C) (hq:q ≤ H) :
    (FourthQuotientCount.lookup (dense C ws) k).testBit q =
    (FourthQuotientCount.lookup (limited C H ws) k).testBit q := by
  induction ws generalizing k q with
  | nil => rfl
  | cons w ws ih =>
    have index : k < C+1 := by omega
    have pgVal : FourthQuotientCount.lookup (dense C (w::ws)) k = denseCell w (dense C ws) k := by
      simp [dense,denseUp,FourthQuotientCount.lookup,List.getElem?_range index]
    have dVal : FourthQuotientCount.lookup (limited C H (w::ws)) k = FourthQuotientCount.newCell H w (limited C H ws) k := by
      simp [limited,FourthQuotientCount.advance,FourthQuotientCount.lookup,List.getElem?_range index]
    rw [pgVal,dVal]
    cases k with
    | zero => exact ih 0 q (by omega) hq
    | succ k =>
      change (FourthQuotientCount.lookup (dense C ws) (k+1) ||| (FourthQuotientCount.lookup (dense C ws) k <<< w)).testBit q = _
      have same := ih (k+1) q hk hq
      by_cases good : w ≤ H
      · simp only [FourthQuotientCount.newCell,if_pos good,Nat.testBit_lor,Nat.testBit_shiftLeft,same]
        by_cases le : w ≤ q
        · have below : q-w  ≤  H-w := by omega
          rw [FourthQuotientCount.trim_bit _ _ _ below,ih k (q-w) (by omega) (by omega)]
        · simp [le]
      · have below : ¬ w ≤ q := by omega
        simp [FourthQuotientCount.newCell,good,Nat.testBit_shiftLeft,below,same]


end FourthPaged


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

def before (C w : Nat) (after : List Nat) :=
  (List.range (C+1)).map fun k => max (limit after k) (limit after (k+1)-w)

def next (w : Nat) (old : List Window) (after : List Nat) : Nat → Window
  | 0 => crop (row old 0) (limit after 0)
  | k+1 =>
    let hi := limit after (k+1)
    union (crop (row old (k+1)) hi) (crop (shift (row old k) w) hi)

def run (C : Nat) : List Nat → List Nat → List Window
  | [], _ => [⟨0,1⟩]
  | w::ws, after =>
    let old := run C ws (before C w after)
    (List.range (C+1)).map (next w old after)

def need (n k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,z)::xs => if j=k then max (n-z) (need n k xs) else need n k xs

def needs (n C : Nat) (opts : List (Nat × Nat)) := (List.range (C+1)).map fun k => need n k opts

def merged (pg : List Window) : List (Nat × Nat) → Window
  | [] => empty
  | (k,z)::xs => union (shift (row pg k) z) (merged pg xs)

def missingCount (w : Window) (n : Nat) :=
  let l := n-w.offset
  min n w.offset + FourthNative.countBits ((l+31)/32) (FourthNative.missing w.bits l)

def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  let pg := run C ws (needs n C opts)
  missingCount (merged pg opts) n

def forceNats {β : Type} : List Nat → List Nat → (List Nat → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x (fun v => forceNats xs (v::acc) cont)

def forceWindows {β : Type} : List Window → List Window → (List Window → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x.offset (fun lo => FourthPaged.forceNat x.bits
      (fun bits => forceWindows xs (⟨lo,bits⟩::acc) cont))

def strictRun {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, cont => cont [⟨0,1⟩]
  | w::ws, after, cont =>
    forceNats (before C w after) [] (fun prev => strictRun C ws prev (fun old =>
      forceWindows ((List.range (C+1)).map (next w old after)) [] cont))

def strictCount (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => strictRun C ws after
    (fun pg => forceWindows [merged pg opts] [] (fun xs => missingCount (row xs 0) n)))

def picks (r : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,e)::xs =>
    if (k+e)%240 = r then (k,(k+e)/240)::picks r xs else picks r xs

def lower (infty : Nat) (xs : List Nat) (k : Nat) := xs[k]?.getD infty

def lowerNext (infty C w : Nat) (xs : List Nat) := (List.range (C+1)).map fun k =>
  match k with
  | 0 => lower infty xs 0
  | i+1 => min (lower infty xs (i+1)) (lower infty xs i + w)

def lowers (infty C : Nat) : List Nat → List Nat
  | [] => [0]
  | w::ws => lowerNext infty C w (lowers infty C ws)

end FourthWindow


namespace FourthWindow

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

theorem crop_bit (x : Window) (n q : ℕ) (h : q < n) : (expanded (crop x n)).testBit q = (expanded x).testBit q := by
  simp only [expanded,crop,Nat.testBit_shiftLeft]
  by_cases b : x.offset ≤ q
  · simp [b, trim_bit x.bits (n-x.offset) (q-x.offset) (by omega)]
  · simp [b]

theorem before_get (c w : ℕ) (after : List ℕ) (k : ℕ) (hk : k ≤ c) :
    limit (before c w after) k = max (limit after k) (limit after (k+1)-w) := by
  have h : k < c+1 := by omega
  simp [limit,before,List.getElem?_range h]

theorem run_correct (c d : ℕ) (ws : List ℕ) (after : List ℕ) (k q : ℕ)
    (cd : c ≤ d) (hk : k ≤ c) (hq : q < limit after k) :
    (expanded (row (run c ws after) k)).testBit q = (FourthQuotientCount.lookup (FourthPaged.dense d ws) k).testBit q := by
  induction ws generalizing after k q with
  | nil => cases k <;> simp [run, FourthPaged.dense, row, FourthQuotientCount.lookup,expanded,empty]
  | cons w ws ih =>
    have h1 : k < c+1 := by omega
    have h2 : k < d+1 := by omega
    have old := ih (before c w after) k q hk (by rw [before_get _ _ _ _ hk]; omega)
    simp only [run,row,List.getElem?_map,List.getElem?_range h1,Option.map_some,Option.getD_some,
      FourthPaged.dense,FourthPaged.denseUp,FourthQuotientCount.lookup,List.getElem?_range h2]
    cases k with
    | zero =>
      change (expanded (crop _ _)).testBit q = _
      rw [crop_bit _ _ _ hq]
      exact old
    | succ k =>
      rw [next,expand_union, Nat.testBit_lor, crop_bit _ _ _ hq, crop_bit _ _ _ hq, expand_shift]
      change _ = (FourthQuotientCount.lookup (FourthPaged.dense d ws) (k+1) ||| FourthQuotientCount.lookup (FourthPaged.dense d ws) k <<< w).testBit q
      rw [Nat.testBit_lor,old,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
      by_cases bound : w ≤ q
      · have hk' : k ≤ c := by omega
        have hq' : q-w < limit (before c w after) k := by rw [before_get _ _ _ _ hk'];omega
        simp [bound,ih _ k (q-w) hk' hq']
      · simp [bound]

end FourthWindow


namespace FourthWindow

theorem forceNats_eq {β : Type} (xs acc : List ℕ) (cont : List ℕ → β) :
    forceNats xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceNats]
  | cons x xs ih => simp [forceNats,ih,List.append_assoc]

theorem forceWindows_eq {β : Type} (xs acc : List Window) (cont : List Window → β) :
    forceWindows xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceWindows]
  | cons x xs ih => simp [forceWindows,ih,List.append_assoc]

theorem strictRun_eq {β : Type} (C : ℕ) (ws : List ℕ) (after : List ℕ) (cont : List Window → β) :
    strictRun C ws after cont = cont (run C ws after) := by
  induction ws generalizing after cont with
  | nil => rfl
  | cons w ws ih => simp [strictRun,run,forceNats_eq,forceWindows_eq,ih]

theorem strictCount_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) :
    strictCount n c ws opts = count n c ws opts := by
  simp [strictCount,count,forceNats_eq,strictRun_eq,forceWindows_eq,row]

end FourthWindow


namespace FourthWinFast
open FourthWindow

def crop {β : Type} (w : Window) (n : Nat) (ret : Window → β) : β :=
  match w with
  | ⟨lo,x⟩ =>
    if n ≤ lo then ret ⟨lo,0⟩ else
    let width := n-lo
    if x >>> width = 0 then ret ⟨lo,x⟩ else
    FourthPaged.forceNat (x &&& ((1 <<< width)-1)) (fun v => ret ⟨lo,v⟩)

def unite {β : Type} (a b : Window) (ret : Window → β) : β :=
  match a,b with
  | ⟨s,x⟩,⟨t,y⟩ =>
    if x=0 then ret ⟨t,y⟩ else if y=0 then ret ⟨s,x⟩ else
    if s ≤ t then FourthPaged.forceNat (x ||| (y <<< (t-s))) (fun z => ret ⟨s,z⟩)
    else FourthPaged.forceNat ((x <<< (s-t)) ||| y) (fun z => ret ⟨t,z⟩)

def cell {β : Type} (w : Nat) (old : List Window) (after : List Nat) : Nat → (Window → β) → β
  | 0, ret => crop (row old 0) (limit after 0) ret
  | k+1, ret =>
    let hi := limit after (k+1)
    crop (row old (k+1)) hi (fun x => crop (shift (row old k) w) hi (fun y => unite x y ret))

def build {β : Type} (w : Nat) (old : List Window) (after : List Nat) : List Nat → List Window → (List Window → β) → β
  | [], acc, ret => ret acc.reverse
  | i::is, acc, ret => cell w old after i (fun a => build w old after is (a::acc) ret)

def table {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret [⟨0,1⟩]
  | w::ws, after, ret => forceNats (before C w after) [] (fun prev => table C ws prev (fun old => build w old after (List.range (C+1)) [] ret))

def pop (len x : Nat) :=
  FourthPaged.forceNat (FourthNative.missing x len) (fun holes =>
    FourthPaged.forceNat (((1 <<< (32*((len+31)/32)))-1)/4294967295) (fun mask =>
      FourthPaged.strictSum (fun i => ((holes >>> i) &&& mask) % 4294967295) (List.range 32) 0))

def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => table C ws after (fun pg =>
    forceWindows [merged pg opts] [] (fun xs =>
      let a := row xs 0
      min n a.offset + pop (n-a.offset) a.bits)))

end FourthWinFast


namespace FourthWinFast
open FourthWindow

theorem trim_zero (x : ℕ) : trim x 0 = 0 := by
  by_cases h : x=0 <;> simp [trim,h,Nat.mod_one]

@[simp] theorem crop_eq {β : Type} (a : Window) (n : ℕ) (ret : Window → β) : crop a n ret = ret (FourthWindow.crop a n) := by
  obtain ⟨lo,x⟩ := a
  by_cases h : n ≤ lo
  · simp [crop,FourthWindow.crop,h,Nat.sub_eq_zero_of_le h,trim_zero]
  · by_cases t : x >>> (n-lo) = 0
    · simp [crop,FourthWindow.crop,trim,h,t]
    · simp [crop,FourthWindow.crop,trim,h,t,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

@[simp] theorem unite_eq {β : Type} (a b : Window) (ret : Window → β) : unite a b ret = ret (union a b) := by
  obtain ⟨s,x⟩ := a; obtain ⟨t,y⟩ := b
  by_cases l : x=0
  · simp [unite,union,l]
  by_cases r : y=0
  · simp [unite,union,l,r]
  by_cases eq : s ≤ t
  · simp [unite,union,l,r,eq,min_eq_left eq]
  · simp [unite,union,l,r,eq,min_eq_right (by omega : t ≤ s)]

@[simp] theorem cell_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (k : ℕ) (ret : Window → β) :
    cell w old after k ret = ret (next w old after k) := by
  cases k <;> simp [cell,next]

theorem build_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (inds : List ℕ) (acc : List Window) (ret : List Window → β) :
    build w old after inds acc ret = ret (acc.reverse ++ inds.map (next w old after)) := by
  induction inds generalizing acc with
  | nil => simp [build]
  | cons i is ih => simp [build,ih,List.append_assoc]

theorem table_eq {β : Type} (c : ℕ) (ws after : List ℕ) (ret : List Window → β) :
    table c ws after ret = ret (run c ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [table,run,forceNats_eq,ih,build_eq]

theorem pop_eq (l x : ℕ) : pop l x = FourthNative.countBits ((l+31)/32) (FourthNative.missing x l) := by
  simp [pop,FourthNative.countBits,FourthNative.sumN,FourthPaged.strictSum_eq]

theorem count_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) : count n c ws opts = FourthWindow.strictCount n c ws opts := by
  simp [count,FourthWindow.strictCount_eq,FourthWindow.count,forceNats_eq,table_eq,forceWindows_eq,row,pop_eq,missingCount]

end FourthWinFast

namespace FourthWindow
open Finset

def rawMerge (v : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,z)::xs => (v k <<< z) ||| rawMerge v xs

theorem need_member (n k z : ℕ) (opts : List (ℕ × ℕ)) (mem : (k,z) ∈ opts) : n-z ≤ need n k opts := by
  induction opts with
  | nil => simp at mem
  | cons o os ih =>
    obtain ⟨j,e⟩ := o
    simp only [List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | mem
    · simp [need]
    · by_cases h : j=k <;> simp [need,h,ih mem]

theorem need_get (n c k : ℕ) (opts : List (ℕ × ℕ)) (hc : k ≤ c) : limit (needs n c opts) k = need n k opts := by
  have h : k < c+1 := by omega
  simp [limit,needs,List.getElem?_range h]

theorem merged_bit (pg : List Window) (v : ℕ → ℕ) (opts : List (ℕ × ℕ)) (n q : ℕ) (bound : q < n)
    (ok : ∀ k z, (k,z) ∈ opts → ∀ t, t < n-z → (expanded (row pg k)).testBit t = (v k).testBit t) :
    (expanded (merged pg opts)).testBit q = (rawMerge v opts).testBit q := by
  induction opts with
  | nil => simp [merged,rawMerge]
  | cons o os ih =>
    obtain ⟨k,z⟩ := o
    have tail := ih (fun a b hab => ok a b (List.mem_cons_of_mem _ hab))
    simp only [merged,rawMerge,expand_union,expand_shift,Nat.testBit_lor,Nat.testBit_shiftLeft,tail]
    by_cases inside : z ≤ q
    · have lt : q-z < n-z := by omega
      simp [inside,ok k z (by simp) (q-z) lt]
    · simp [inside]

theorem run_merged (c d n q : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (bound : q < n) (cd : c ≤ d)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) :
    (expanded (merged (run c ws (needs n c opts)) opts)).testBit q =
      (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense d ws)) opts).testBit q := by
  apply merged_bit _ _ _ n q bound
  intro k z mem t ht
  have hk := ks k z mem
  apply run_correct _ _ _ _ _ _ cd hk
  rw [need_get _ _ _ _ hk]
  exact lt_of_lt_of_le ht (need_member n k z opts mem)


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



namespace FourthRep
open Finset
open Finset

abbrev B : ℕ := 340250525752

def primes (n : ℕ) : Finset ℕ := (range n).filter (fun p => 7 ≤ p ∧ p.Prime)
def offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
def weight (p : ℕ) : ℕ := p^4/240

def BRep (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4

def Reach (k q : ℕ) : Prop :=
  ∃ s ⊆ primes 764, s.card=k ∧ (∑ p ∈ s, weight p) = q

theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
    (left : ∀ a ∈ A, w a ≤ cap) (right : ∀ t ∈ T \ A, cap ≤ w t)
    (card : A.card ≤ T.card) : (∑ a ∈ A, w a) ≤ ∑ t ∈ T, w t := by
  have ac := card_sdiff_add_card_inter A T
  have tc := card_sdiff_add_card_inter T A
  rw [inter_comm T A] at tc
  have diff : (A\T).card ≤ (T\A).card := by omega
  have l : (∑ a ∈ A\T, w a) ≤ (A\T).card * cap := by
    calc
      _ ≤ ∑ _a ∈ A\T, cap := sum_le_sum (fun a ha => left a (mem_sdiff.mp ha).1)
      _ = _ := by simp
  have r : (T\A).card * cap ≤ ∑ t ∈ T\A, w t := by
    calc
      _ = ∑ _t ∈ T\A, cap := by simp
      _ ≤ _ := sum_le_sum right
  have a := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=T))
  have t := sum_sdiff (f:=w) (inter_subset_left (s₁:=T) (s₂:=A))
  rw [sdiff_inter_self_left] at a t
  rw [inter_comm T A] at t
  have dc := Nat.mul_le_mul_right cap diff
  omega

def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide


end FourthRep

namespace FourthRep
open Finset
theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
  have div (d : ℕ) (n1 : 1<d) (n2 : d<7) : p%d ≠ 0 := by
    intro h
    have h' := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 := div 2 (by decide) (by decide)
  have h3 := div 3 (by decide) (by decide)
  have h5 := div 5 (by decide) (by decide)
  have tbl : ∀ u ∈ range 240, u%2≠0 → u%3≠0 → u%5≠0 → u^4%240=1 := by decide +kernel
  have t := tbl (p%240) (mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega) (by omega)
  rw [← Nat.pow_mod] at t
  unfold weight
  omega


end FourthRep

namespace FourthRep
open Finset
theorem count_as_sum (n : ℕ) : (primes n).card = ∑ p ∈ range n, countVal p := by
  simp [countVal,primes]

theorem powers_as_sum (n : ℕ) : (∑ p ∈ primes n, p^4) = ∑ p ∈ range n, powVal p := by
  simp [powVal,primes,sum_filter]

theorem prime_weight_at (n p : ℕ) (h : p ∈ primes n) : p^4=240*weight p+1 := by
  have hp : 7 ≤ p ∧ p.Prime := (mem_filter.mp h).2
  exact large_weight hp.2 hp.1

theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  exact ⟨(count_as_sum 402).trans front402.1,(powers_as_sum 402).trans front402.2,
    prime_weight_at 764,by decide +kernel⟩

end FourthRep

namespace FourthRep
open Finset
theorem bounded_card {s : Finset ℕ} (hp : s ⊆ primes 764) (bound : (∑ p ∈ s,p^4) ≤ B) :
    s.card ≤ 75 := by
  have bval : B=340250525752 := rfl
  by_contra bad
  have card : (primes 402).card ≤ s.card := by rw [facts.1]; omega
  have small : ∀ p ∈ primes 402, p^4 ≤ 401^4 := by
    intro p h
    have lt := mem_range.mp (mem_filter.mp h).1
    exact Nat.pow_le_pow_left (by omega) 4
  have big : ∀ p ∈ s\primes 402, 401^4 ≤ p^4 := by
    intro p h
    have hm := mem_sdiff.mp h
    have hbig := (mem_filter.mp (hp hm.1)).2
    have lim : ¬ p < 402 := fun lt => hm.2 (mem_filter.mpr ⟨mem_range.mpr lt,hbig⟩)
    exact Nat.pow_le_pow_left (by omega) 4
  have low := minimum_sum (primes 402) s (fun p => p^4) (401^4) small big card
  rw [facts.2.1] at low
  omega


end FourthRep

namespace FourthRep
open Finset
theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


end FourthRep

namespace FourthRep
open Finset
theorem rep_iff {m : ℕ} (leB : m ≤ B) : BRep m ↔
    ∃ e ∈ offsets, ∃ k ≤ 75, ∃ q ≤ B/240, 240*q+k+e=m ∧ Reach k q := by
  have bval : B=340250525752 := rfl
  constructor
  · rintro ⟨s,hprime,htotal⟩
    let t := s.filter (fun p => 7 ≤ p)
    have ts : t ⊆ s := filter_subset _ _
    have valid : t ⊆ primes 764 := by
      intro p hp
      have h := mem_filter.mp hp
      have powBound : p^4 ≤ ∑ j ∈ s,j^4 := single_le_sum (f:=fun j : ℕ => j^4) (fun j _ => Nat.zero_le _) h.1
      have pBound : p < 764 := by
        by_contra bad
        have high := Nat.pow_le_pow_left (show 764 ≤ p by omega) 4
        omega
      exact mem_filter.mpr ⟨mem_range.mpr pBound,h.2,hprime p h.1⟩
    have minor : s\t ⊆ ({2,3,5}:Finset ℕ) := by
      intro p hp
      have h := mem_sdiff.mp hp
      have hpr := hprime p h.1
      have low : p < 7 := by
        by_contra notLow
        exact h.2 (mem_filter.mpr ⟨h.1,by omega⟩)
      have check : ∀ p ∈ range 7, p.Prime → p ∈ ({2,3,5}:Finset ℕ) := by decide
      exact check p (mem_range.mpr low) hpr
    let e := ∑ p ∈s\t,p^4
    have he : e ∈ offsets := by
      rw [← facts.2.2.2]
      exact mem_image.mpr ⟨s\t,mem_powerset.mpr minor,rfl⟩
    have sep := sum_sdiff (f:=fun p : ℕ => p^4) ts
    have low : (∑ p ∈t,p^4) ≤B := by omega
    have w := sum_weights valid
    refine ⟨e,he,t.card,bounded_card valid low,∑ p ∈ t,weight p,?_,?_,t,valid,rfl,rfl⟩
    · omega
    · dsimp [e]; omega
  · rintro ⟨e,he,k,hk,q,hq,hm,t,sub,n,sw⟩
    rw [← facts.2.2.2] at he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    have minor := mem_powerset.mp hs
    have dis : Disjoint t s := by
      rw [Finset.disjoint_left]
      intro p ht hs
      have high := (mem_filter.mp (sub ht)).2.1
      have low := minor hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at low
      omega
    have issmall : ∀ p ∈ ({2,3,5}:Finset ℕ), p.Prime := by decide
    refine ⟨t∪s, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp (sub h)).2.2
      · exact issmall p (minor h)
    · rw [sum_union dis, sum_weights sub,sw,n]; exact hm.symm


end FourthRep


namespace FourthQuotientCount.DAG.Audit.Data
def primes : Array ℕ := #[7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data




namespace FourthWindowCheckpoint
open FourthWindow

abbrev Saved := List (Nat × Nat)
def pack (rows : List Window) : Saved := rows.map fun a => (a.offset,a.bits)
def unpack (rows : Saved) : List Window := rows.map fun a => ⟨a.1,a.2⟩
def seed : Saved := [(0,1)]

def fronts (c : Nat) : List Nat → List Nat → List Nat
  | [], after => after
  | w::ws, after => fronts c ws (before c w after)

def runFrom (c : Nat) (old : List Window) : List Nat → List Nat → List Window
  | [], _ => old
  | w::ws, after => (List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)

def strictFrom {β : Type} (c : Nat) (old : List Window) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret old
  | w::ws, after, ret => forceNats (before c w after) [] (fun pre => strictFrom c old ws pre (fun tbl =>
      FourthWinFast.build w tbl after (List.range (c+1)) [] ret))

def advance (c : Nat) (old : Saved) (ws after : List Nat) : Saved :=
  strictFrom c (unpack old) ws after pack

def finish (n : Nat) (s : Saved) (opts : List (Nat × Nat)) : Nat :=
  FourthWindow.forceWindows [merged (unpack s) opts] [] (fun out =>
    let a := row out 0
    min n a.offset + FourthWinFast.pop (n-a.offset) a.bits)

end FourthWindowCheckpoint


namespace FourthWindowCheckpoint
open FourthWindow

@[simp] theorem unpack_pack (xs : List Window) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp only [pack,unpack,List.map_cons,List.cons.injEq,true_and] at ih ⊢; exact ih

theorem strictFrom_eq {β : Type} (c : ℕ) (old : List Window) (ws after : List ℕ) (ret : List Window → β) :
    strictFrom c old ws after ret = ret (runFrom c old ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [strictFrom,runFrom,forceNats_eq,ih,FourthWinFast.build_eq]

theorem append_run (c : ℕ) (more prev after : List ℕ) :
    run c (more ++ prev) after = runFrom c (run c prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w more ih => simp only [List.cons_append,run,runFrom,fronts,ih]

theorem join (c : ℕ) (prev more before after : List ℕ) (old : Saved)
    (prior : old = pack (run c prev before)) (bounds : fronts c more after = before) :
    advance c old more after = pack (run c (more ++ prev) after) := by
  rw [advance,strictFrom_eq,prior,unpack_pack,append_run,bounds]

theorem complete (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (s : Saved)
    (last : s = pack (run c ws (needs n c opts))) :
    FourthWindow.strictCount n c ws opts = finish n s opts := by
  rw [last,strictCount_eq]
  simp [finish,unpack_pack,forceWindows_eq,FourthWinFast.pop_eq,count,row,missingCount]

end FourthWindowCheckpoint


namespace FourthExchange
open Finset FourthQuotientCount

private theorem exchange_cost {w : ℕ → ℕ} {v : ℕ} {a b : Finset ℕ}
    (size : a.card = b.card) (low : ∀ p ∈ a, w p ≤ v) (high : ∀ p ∈ b, v ≤ w p) :
    (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) + (∑ p ∈ b, (w p-v)) = ∑ p ∈ b, w p := by
  have left : (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) = a.card*v := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _p ∈ a, v := sum_congr rfl (fun p hp => by have := low p hp; omega)
      _ = _ := by simp
  rw [left,size]
  calc
    b.card*v + (∑ p ∈ b, (w p-v)) = (∑ _p ∈ b, v)+(∑ p ∈ b,(w p-v)) := by simp
    _ = ∑ p ∈ b, (v+(w p-v)) := sum_add_distrib.symm
    _ = _ := sum_congr rfl (fun p hp => by have := high p hp; omega)

private theorem parts {w : ℕ → ℕ} {L H a b : Finset ℕ} (sep : Disjoint L H)
    (left : a ⊆ L) (right : b ⊆ H) :
    ((L\a)∪b).card+a.card=L.card+b.card ∧
    (∑ p ∈ (L\a)∪b, w p) + (∑ p ∈ a, w p) = (∑ p ∈ L, w p) + (∑ p ∈ b, w p) := by
  have dis : Disjoint (L\a) b := sep.mono sdiff_subset right
  have ca := card_sdiff_add_card_eq_card left
  have wt := sum_sdiff (f:=w) left
  rw [card_union_of_disjoint dis, sum_union dis]
  omega

/-- Starting with the whole lower prime set, a set of the same size removes
and adds equal numbers of primes. All costs relative to the pivot are nonnegative. -/
theorem reach_iff_swaps (w : ℕ → ℕ) (v : ℕ) (L H : Finset ℕ) (sep : Disjoint L H)
    (low : ∀ p ∈ L, w p ≤ v) (high : ∀ p ∈ H, v ≤ w p) (q : ℕ) :
    Reach w (L∪H) L.card q ↔
      ∃ a ⊆ L, ∃ b ⊆ H, a.card=b.card ∧
        q = (∑ p ∈ L,w p) + (∑ p ∈ a,(v-w p)) + (∑ p ∈ b,(w p-v)) := by
  constructor
  · rintro ⟨s,sub,card,total⟩
    let a := L\s
    let b := s\L
    have la : a ⊆ L := sdiff_subset
    have hb : b ⊆ H := by
      intro p hp
      exact (mem_union.mp (sub (mem_sdiff.mp hp).1)).resolve_left (mem_sdiff.mp hp).2
    have rebuild : (L\a)∪b=s := by
      ext p
      by_cases pl : p∈L <;> simp [a,b,pl]
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    rw [rebuild,card] at cs
    rw [rebuild,total] at ts
    have eq_count : a.card=b.card := by omega
    have cost := exchange_cost eq_count (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    exact ⟨a,la,b,hb,eq_count,by omega⟩
  · rintro ⟨a,la,b,hb,size,hq⟩
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    have cost := exchange_cost size (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    refine ⟨(L\a)∪b,?_,by omega,by omega⟩
    exact union_subset_union sdiff_subset hb

end FourthExchange


namespace FourthExchange.Limits
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

def low (k : ℕ) := range k
def high (k : ℕ) := range 132 \ low k
def pivot (k : ℕ) := weight (k-1)
def down (k i : ℕ) := pivot k-weight i
def up (k i : ℕ) := weight i-pivot k
def initial (k : ℕ) := ∑ i ∈ low k, weight i

/-- The cheapest `c+1` omissions and additions bound the price of any larger exchange. -/
def cheapLow (k c : ℕ) := low k \ range (k-(c+1))
def cheapHigh (k c : ℕ) := range (k+(c+1)) \ low k

def checkBounds (k c cap : ℕ) : Bool :=
  let l := cheapLow k c
  let h := cheapHigh k c
  let lc := down k (k-(c+1))
  let hc := up k (k+c)
  decide (k ≤ 132 ∧ (∀ i ∈ low k, weight i ≤ pivot k) ∧
    (∀ i ∈ high k, pivot k ≤ weight i) ∧ l.card = c+1 ∧ h.card = c+1 ∧
    (∀ i ∈ l, down k i ≤ lc) ∧ (∀ i ∈ low k \ l, lc ≤ down k i) ∧
    (∀ i ∈ h, up k i ≤ hc) ∧ (∀ i ∈ high k \ h, hc ≤ up k i) ∧
    cap < initial k + (∑ i ∈ l, down k i) + (∑ i ∈ h, up k i))

theorem bounded (k c cap q : ℕ) (checked : checkBounds k c cap=true) (bound : q ≤ cap) :
    Reach weight (range 132) k q ↔
      ∃ a ⊆ low k, ∃ b ⊆ high k, a.card=b.card ∧ b.card ≤ c ∧
        q = initial k + (∑ i ∈ a, down k i) + (∑ i ∈ b, up k i) := by
  unfold checkBounds at checked
  obtain ⟨kr,small,large,cl,ch,ll,lr,hl,hr,limit⟩ := of_decide_eq_true checked
  have whole : low k ∪ high k=range 132 := Finset.union_sdiff_of_subset (range_mono kr)
  have sep : Disjoint (low k) (high k) := by
    exact disjoint_left.mpr fun _ h hm => (mem_sdiff.mp hm).2 h
  have eq := FourthExchange.reach_iff_swaps weight (pivot k) (low k) (high k) sep small large q
  rw [whole,show (low k).card=k by simp [low]] at eq
  constructor
  · intro hit
    obtain ⟨a,al,b,bh,same,tot⟩ := eq.mp hit
    refine ⟨a,al,b,bh,same,?_,tot⟩
    by_contra! tooMany
    have alen : (cheapLow k c).card ≤ a.card := by omega
    have blen : (cheapHigh k c).card ≤ b.card := by omega
    have costA := FourthRep.minimum_sum (cheapLow k c) a (down k) _ ll
      (fun i hi => lr i (mem_sdiff.mpr ⟨al (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) alen
    have costB := FourthRep.minimum_sum (cheapHigh k c) b (up k) _ hl
      (fun i hi => hr i (mem_sdiff.mpr ⟨bh (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) blen
    change q=initial k+(∑ i ∈ a,down k i)+(∑ i ∈ b,up k i) at tot
    omega
  · rintro ⟨a,al,b,bh,same,_,tot⟩
    exact eq.mpr ⟨a,al,b,bh,same,tot⟩

end FourthExchange.Limits


namespace FourthExchange.Balanced
open Finset FourthQuotientCount

/-- An omitted low prime advances an index which initially equals the cap
minus the number of selected high primes. Equal counts end at the cap. -/
def Mix (down up : ℕ → ℕ) (P H : Finset ℕ) (c j q : ℕ) : Prop :=
  ∃ a ⊆ P, ∃ b ⊆ H, b.card ≤ c ∧ c+a.card=j+b.card ∧
    (∑ i ∈ a, down i)+(∑ i ∈ b, up i)=q

theorem initial {down up : ℕ → ℕ} {H : Finset ℕ} {c j q : ℕ} (le : j ≤ c) :
    Mix down up ∅ H c j q ↔ Reach up H (c-j) q := by
  constructor
  · rintro ⟨a,sub,b,bh,_,balance,wt⟩
    have ha : a=∅ := subset_empty.mp sub
    subst a
    simp only [card_empty,add_zero,sum_empty,zero_add] at balance wt
    exact ⟨b,bh,by omega,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,by simp,b,bh,by omega,by simp;omega,by simpa using wt⟩

theorem zero {down up : ℕ → ℕ} {P H : Finset ℕ} {c q : ℕ} :
    Mix down up P H c 0 q ↔ Reach up H c q := by
  constructor
  · rintro ⟨a,_,b,bh,le,balance,wt⟩
    have ha : a=∅ := card_eq_zero.mp (by omega)
    subst a
    simp only [card_empty,add_zero,zero_add,sum_empty] at balance wt
    exact ⟨b,bh,balance.symm,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,empty_subset _,b,bh,by omega,by simpa using size.symm,by simpa using wt⟩

theorem step {down up : ℕ → ℕ} {P H : Finset ℕ} {p c j q : ℕ} (fresh : p ∉ P) :
    Mix down up (insert p P) H c (j+1) q ↔
       Mix down up P H c (j+1) q ∨ (down p ≤ q ∧ Mix down up P H c j (q-down p)) := by
  constructor
  · rintro ⟨a,sub,b,bh,cap,size,wt⟩
    by_cases used : p ∈ a
    · have cost := add_sum_erase a down used
      have card := card_erase_of_mem used
      have positive : 0 < a.card := card_pos.mpr ⟨p,used⟩
      right
      refine ⟨by omega,a.erase p,?_,b,bh,cap,by omega,by omega⟩
      intro i hi
      obtain ⟨different,member⟩ := mem_erase.mp hi
      exact (mem_insert.mp (sub member)).resolve_left different
    · left
      refine ⟨a,?_,b,bh,cap,size,wt⟩
      intro i hi
      exact (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi))
  · rintro (⟨a,sub,b,bh,le,card,wt⟩ | ⟨cost,a,sub,b,bh,le,card,wt⟩)
    · exact ⟨a,sub.trans (subset_insert _ _),b,bh,le,card,wt⟩
    · have absent : p ∉ a := fun h => fresh (sub h)
      refine ⟨insert p a,insert_subset_insert p sub,b,bh,le,?_,?_⟩
      · rw [card_insert_of_notMem absent];omega
      · rw [sum_insert absent];omega

def Exact (down up : ℕ → ℕ) (P H : Finset ℕ) (c d : ℕ) (rows : List ℕ) : Prop :=
  ∀ j q, j ≤ c → q ≤ d → ((lookup rows j).testBit q=true ↔ Mix down up P H c j q)

def reverseRows (c : ℕ) (rows : List ℕ) := (List.range (c+1)).map (fun j => lookup rows (c-j))

theorem start {down up : ℕ → ℕ} {H : Finset ℕ} {c d : ℕ} {hi : List ℕ}
    (prev : ExactRows up H c d hi) : Exact down up ∅ H c d (reverseRows c hi) := by
  intro j q jBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (reverseRows c hi) j=lookup hi (c-j) := by
    simp [reverseRows,lookup,List.getElem?_range idx]
  rw [get,prev _ q (by omega) qBound,initial jBound]

theorem one_step {down up : ℕ → ℕ} {P H : Finset ℕ} {c d p : ℕ} {old : List ℕ}
    (prev : Exact down up P H c d old) (fresh : p ∉ P) :
    Exact down up (insert p P) H c d (advance c d (down p) old) := by
  intro j q cardBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (advance c d (down p) old) j=newCell d (down p) old j := by
    simp [advance,lookup,List.getElem?_range idx]
  rw [get]
  cases j with
  | zero =>
    change ((lookup old 0).testBit q=true ↔ _)
    rw [prev 0 q (Nat.zero_le _) qBound,zero,zero]
  | succ j =>
    rw [step fresh]
    by_cases fits : down p ≤ d
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq]
      rw [prev (j+1) q cardBound qBound]
      by_cases reached : down p ≤ q
      · rw [trim_bit _ _ _ (show q-down p ≤ d-down p by omega),prev j (q-down p) (by omega) (by omega)]
      · simp [reached]
    · have under : ¬ down p ≤ q := by omega
      simp [newCell,fits,under,prev (j+1) q cardBound qBound]

def runRows (w : ℕ → ℕ) (c d : ℕ) (startRows : List ℕ) : List ℕ → List ℕ
  | [] => startRows
  | p::ps => strictRows (runRows w c d startRows ps) (advance c d (w p))

theorem high_exact (w : ℕ → ℕ) (c d : ℕ) (ps : List ℕ) (nd : ps.Nodup) :
    ExactRows w ps.toFinset c d (runRows w c d [1] ps) := by
  induction ps with
  | nil => simpa [runRows] using start_exact w c d
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply advance_exact (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

theorem low_exact (down up : ℕ → ℕ) (H : Finset ℕ) (c d : ℕ) (hi ps : List ℕ)
    (nd : ps.Nodup) (good : ExactRows up H c d hi) :
    Exact down up ps.toFinset H c d (runRows down c d (reverseRows c hi) ps) := by
  induction ps with
  | nil => simpa [runRows] using (start (down:=down) good)
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply one_step (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

def highList (k : ℕ) := (List.range 132).filter (fun j => decide (k ≤ j))

theorem high_set (k : ℕ) : (highList k).toFinset=Limits.high k := by
  ext i
  simp [highList,Limits.high,Limits.low]

def bitmap (k c cap : ℕ) : ℕ :=
  let d := cap-Limits.initial k
  let highs := runRows (Limits.up k) c d [1] (highList k)
  lookup (runRows (Limits.down k) c d (reverseRows c highs) (List.range k)) c

theorem evaluated (k c cap q : ℕ) (checked : Limits.checkBounds k c cap=true) (bound : q ≤ cap) :
    FourthQuotientCount.Reach FourthQuotientCount.DAG.Audit.Data.weight (range 132) k q ↔
    Limits.initial k ≤ q ∧ (bitmap k c cap).testBit (q-Limits.initial k)=true := by
  let d := cap-Limits.initial k
  let hi := runRows (Limits.up k) c d [1] (highList k)
  have hgood : ExactRows (Limits.up k) (Limits.high k) c d hi := by
    rw [← high_set]
    exact high_exact _ _ _ _ (List.nodup_range.filter _)
  have good := low_exact (Limits.down k) (Limits.up k) (Limits.high k) c d hi (List.range k) List.nodup_range hgood
  have b := good c (q-Limits.initial k) (le_refl _) (Nat.sub_le_sub_right bound _)
  change ((bitmap k c cap).testBit (q-Limits.initial k)=true ↔ _) at b
  simp only [List.toFinset_range] at b
  rw [Limits.bounded k c cap q checked bound,b]
  constructor
  · rintro ⟨a,al,s,sh,same,C,sum⟩
    exact ⟨by omega,a,al,s,sh,C,by omega,by omega⟩
  · rintro ⟨lower,a,al,s,sh,C,same,sum⟩
    exact ⟨a,al,s,sh,by omega,C,by omega⟩

end FourthExchange.Balanced


namespace FourthExchange.BalancedWindows
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint

def Corr (c d : ℕ) (table : List Window) (dense bounds : List ℕ) :=
  ∀ j q, j ≤ c → q ≤ d → q < limit bounds j →
     (expanded (row table j)).testBit q=(lookup dense j).testBit q

theorem step (c d w : ℕ) (tab : List Window) (dense after : List ℕ)
    (prior : Corr c d tab dense (before c w after)) :
    Corr c d ((List.range (c+1)).map (next w tab after)) (FourthQuotientCount.advance c d w dense) after := by
  intro j q cj dq need
  have ix : j < c+1 := by omega
  have old := prior j q cj dq (by rw [before_get _ _ _ _ cj];omega)
  simp only [row,FourthQuotientCount.advance,lookup,List.getElem?_map,List.getElem?_range ix,Option.map_some,
    Option.getD_some]
  cases j with
  | zero =>
    rw [next,crop_bit _ _ _ need]
    exact old
  | succ j =>
    rw [next,expand_union,Nat.testBit_lor,crop_bit _ _ _ need,crop_bit _ _ _ need,expand_shift]
    by_cases fits : w ≤ d
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Nat.testBit_shiftLeft,old]
      by_cases reaches : w ≤ q
      · have jr : j ≤ c := by omega
        have clip : q-w ≤ d-w := by omega
        have smaller := prior j (q-w) jr (by omega) (by rw [before_get _ _ _ _ jr];omega)
        rw [FourthQuotientCount.trim_bit _ _ _ clip,smaller]
      · simp [reaches]
    · simp [newCell,fits,Nat.testBit_shiftLeft,show ¬w ≤ q by omega,old]

theorem propagate (cost : ℕ → ℕ) (c d : ℕ) (start : List Window) (base : List ℕ) (items after : List ℕ)
    (prior : Corr c d start base (fronts c (items.map cost) after)) :
    Corr c d (runFrom c start (items.map cost) after) (Balanced.runRows cost c d base items) after := by
  induction items generalizing after with
  | nil => exact prior
  | cons i rest ih =>
    rw [List.map_cons,runFrom,Balanced.runRows,strictRows_eq]
    exact step c d (cost i) _ _ after (ih _ prior)

def reverseTable (c : ℕ) (tab : List Window) := (List.range (c+1)).map (fun i => row tab (c-i))
def reverseLimits (c : ℕ) (bounds : List ℕ) := (List.range (c+1)).map (fun i => limit bounds (c-i))

theorem reverse (c d : ℕ) (tab : List Window) (dense bounds : List ℕ)
    (checked : Corr c d tab dense (reverseLimits c bounds)) :
    Corr c d (reverseTable c tab) (Balanced.reverseRows c dense) bounds := by
  intro i q lim bound need
  have ix : i < c+1 := by omega
  have j : c-i < c+1 := by omega
  have again : c-(c-i)=i := by omega
  have same : limit (reverseLimits c bounds) (c-i)=limit bounds i := by
    simp [limit,reverseLimits,List.getElem?_range j,again]
  have w := checked (c-i) q (by omega) bound (by rwa [same])
  simpa [reverseTable,Balanced.reverseRows,row,lookup,List.getElem?_range ix] using w

def lowWeights (k : ℕ) := (List.range k).map (Limits.down k)
def highWeights (k : ℕ) := (Balanced.highList k).map (Limits.up k)
def demand (k c cap : ℕ) := needs (cap-Limits.initial k+1) c [(c,0)]
def highDemand (k c cap : ℕ) := reverseLimits c (fronts c (lowWeights k) (demand k c cap))

def highTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (highWeights k) (highDemand k c cap)
def table (k c cap : ℕ) := runFrom c (reverseTable c (highTable k c cap)) (lowWeights k) (demand k c cap)

theorem correlate (k c cap : ℕ) : Corr c (cap-Limits.initial k) (table k c cap)
    (Balanced.runRows (Limits.down k) c (cap-Limits.initial k)
      (Balanced.reverseRows c (Balanced.runRows (Limits.up k) c (cap-Limits.initial k) [1] (Balanced.highList k)))
      (List.range k)) (demand k c cap) := by
  apply propagate
  apply reverse
  apply propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

theorem captures (k c cap q : ℕ) (bound : q ≤ cap-Limits.initial k) :
    (expanded (row (table k c cap) c)).testBit q=(Balanced.bitmap k c cap).testBit q := by
  apply correlate k c cap c q (le_refl _) bound
  have ix : c < c+1 := by omega
  simp [demand,needs,limit,List.getElem?_range ix,need]
  omega

end FourthExchange.BalancedWindows

namespace FourthWindow
open Finset
def missingSum (x n : ℕ) := ∑ q ∈ range n, (if x.testBit q=false then 1 else 0 : ℕ)
end FourthWindow

namespace SevenCount.Tally
open Finset FourthWindow

def slice (v start len : ℕ) := (v >>> start) &&& ((1 <<< len)-1)

theorem slice_bit (v start len i : ℕ) (hi : i<len) :
    (slice v start len).testBit i = v.testBit (start+i) := by
  simp [slice,Nat.one_shiftLeft,Nat.testBit_shiftRight,hi]

theorem add_slice (v start len : ℕ) :
    missingSum v (start+len) = missingSum v start + missingSum (slice v start len) len := by
  unfold missingSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [slice_bit _ _ _ _ (mem_range.mp hj)]

theorem pop_eq_sum (v len : ℕ) (small : (len+31)/32 < 4294967295) :
    FourthWinFast.pop len v = missingSum v len := by
  calc
    _ = missingCount (⟨0,v⟩ : Window) len := by
      rw [FourthWinFast.pop_eq]
      simp [missingCount]
    _ = missingSum (expanded (⟨0,v⟩ : Window)) len := FourthWindow.missing_eq _ _ small
    _ = _ := by simp [expanded]

theorem extend {v start len a b : ℕ} (prev : missingSum v start=a)
    (ok : FourthWinFast.pop len (slice v start len)=b) (small : (len+31)/32<4294967295) :
    missingSum v (start+len)=a+b := by
  rw [add_slice,prev,←pop_eq_sum _ _ small,ok]
end SevenCount.Tally


namespace MixedRowPackage

open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint
open FourthQuotientCount.DAG.Audit.Data
open FourthExchange
open SevenCount.Tally (slice add_slice pop_eq_sum)
open scoped Classical

namespace PrimeImageBlocks
def valid (b len : ℕ) (options : List ℕ) := (List.range len).all (fun x =>
  let p := b+x
  options.any (fun j => decide (j < 132 ∧ atPrime j=p)) || decide (p < 7 ∨ ¬p.Prime))

theorem covers {b len p : ℕ} (options : List ℕ) (checked : valid b len options=true)
    (lo : b ≤ p) (hi : p < b+len) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, atPrime j=p := by
  have flag := List.all_eq_true.mp checked (p-b) (List.mem_range.mpr (by omega))
  rw [show b+(p-b)=p by omega] at flag
  rw [Bool.or_eq_true] at flag
  rcases flag with yes | impossible
  · obtain ⟨j,_,h⟩ := List.any_eq_true.mp yes
    obtain ⟨small,right⟩ := of_decide_eq_true h
    exact ⟨j,small,right⟩
  · rcases of_decide_eq_true impossible with less | composite
    · omega
    · exact (composite prime).elim

theorem b0 {p : ℕ} (lo : 0 ≤ p) (hi : p < 32) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=0) (len:=32) [0,1,2,3,4,5,6,7] (by decide +kernel) lo hi large prime

theorem b32 {p : ℕ} (lo : 32 ≤ p) (hi : p < 64) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=32) (len:=32) [8,9,10,11,12,13,14] (by decide +kernel) lo hi large prime

theorem b64 {p : ℕ} (lo : 64 ≤ p) (hi : p < 96) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=64) (len:=32) [15,16,17,18,19,20] (by decide +kernel) lo hi large prime

theorem b96 {p : ℕ} (lo : 96 ≤ p) (hi : p < 128) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=96) (len:=32) [21,22,23,24,25,26,27] (by decide +kernel) lo hi large prime

theorem b128 {p : ℕ} (lo : 128 ≤ p) (hi : p < 160) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=128) (len:=32) [28,29,30,31,32,33] (by decide +kernel) lo hi large prime

theorem b160 {p : ℕ} (lo : 160 ≤ p) (hi : p < 192) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=160) (len:=32) [34,35,36,37,38,39] (by decide +kernel) lo hi large prime

theorem b192 {p : ℕ} (lo : 192 ≤ p) (hi : p < 224) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=192) (len:=32) [40,41,42,43,44] (by decide +kernel) lo hi large prime

theorem b224 {p : ℕ} (lo : 224 ≤ p) (hi : p < 256) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=224) (len:=32) [45,46,47,48,49,50] (by decide +kernel) lo hi large prime

theorem b256 {p : ℕ} (lo : 256 ≤ p) (hi : p < 288) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=256) (len:=32) [51,52,53,54,55,56,57] (by decide +kernel) lo hi large prime

theorem b288 {p : ℕ} (lo : 288 ≤ p) (hi : p < 320) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=288) (len:=32) [58,59,60,61,62] (by decide +kernel) lo hi large prime

theorem b320 {p : ℕ} (lo : 320 ≤ p) (hi : p < 352) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=320) (len:=32) [63,64,65,66] (by decide +kernel) lo hi large prime

theorem b352 {p : ℕ} (lo : 352 ≤ p) (hi : p < 384) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=352) (len:=32) [67,68,69,70,71,72] (by decide +kernel) lo hi large prime

theorem b384 {p : ℕ} (lo : 384 ≤ p) (hi : p < 416) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=384) (len:=32) [73,74,75,76] (by decide +kernel) lo hi large prime

theorem b416 {p : ℕ} (lo : 416 ≤ p) (hi : p < 448) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=416) (len:=32) [77,78,79,80,81,82] (by decide +kernel) lo hi large prime

theorem b448 {p : ℕ} (lo : 448 ≤ p) (hi : p < 480) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=448) (len:=32) [83,84,85,86,87,88] (by decide +kernel) lo hi large prime

theorem b480 {p : ℕ} (lo : 480 ≤ p) (hi : p < 512) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=480) (len:=32) [89,90,91,92,93] (by decide +kernel) lo hi large prime

theorem b512 {p : ℕ} (lo : 512 ≤ p) (hi : p < 544) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=512) (len:=32) [94,95,96] (by decide +kernel) lo hi large prime

theorem b544 {p : ℕ} (lo : 544 ≤ p) (hi : p < 576) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=544) (len:=32) [97,98,99,100,101] (by decide +kernel) lo hi large prime

theorem b576 {p : ℕ} (lo : 576 ≤ p) (hi : p < 608) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=576) (len:=32) [102,103,104,105,106,107] (by decide +kernel) lo hi large prime

theorem b608 {p : ℕ} (lo : 608 ≤ p) (hi : p < 640) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=608) (len:=32) [108,109,110,111] (by decide +kernel) lo hi large prime

theorem b640 {p : ℕ} (lo : 640 ≤ p) (hi : p < 672) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=640) (len:=32) [112,113,114,115,116,117] (by decide +kernel) lo hi large prime

theorem b672 {p : ℕ} (lo : 672 ≤ p) (hi : p < 704) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=672) (len:=32) [118,119,120,121,122] (by decide +kernel) lo hi large prime

theorem b704 {p : ℕ} (lo : 704 ≤ p) (hi : p < 736) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=704) (len:=32) [123,124,125,126] (by decide +kernel) lo hi large prime

theorem b736 {p : ℕ} (lo : 736 ≤ p) (hi : p < 764) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=736) (len:=28) [127,128,129,130,131] (by decide +kernel) lo hi large prime

private theorem cover : FourthRep.primes 764 ⊆ (range 132).image atPrime := by
  intro p hp
  obtain ⟨bound,large,prime⟩ := mem_filter.mp hp
  have lim := mem_range.mp bound
  suffices existsHere : ∃ j < 132, atPrime j=p by
    obtain ⟨j,hi,eq⟩ := existsHere
    exact mem_image.mpr ⟨j,mem_range.mpr hi,eq⟩
  by_cases h0 : p < 32
  · exact PrimeImageBlocks.b0 (by omega) h0 large prime
  by_cases h32 : p < 64
  · exact PrimeImageBlocks.b32 (by omega) h32 large prime
  by_cases h64 : p < 96
  · exact PrimeImageBlocks.b64 (by omega) h64 large prime
  by_cases h96 : p < 128
  · exact PrimeImageBlocks.b96 (by omega) h96 large prime
  by_cases h128 : p < 160
  · exact PrimeImageBlocks.b128 (by omega) h128 large prime
  by_cases h160 : p < 192
  · exact PrimeImageBlocks.b160 (by omega) h160 large prime
  by_cases h192 : p < 224
  · exact PrimeImageBlocks.b192 (by omega) h192 large prime
  by_cases h224 : p < 256
  · exact PrimeImageBlocks.b224 (by omega) h224 large prime
  by_cases h256 : p < 288
  · exact PrimeImageBlocks.b256 (by omega) h256 large prime
  by_cases h288 : p < 320
  · exact PrimeImageBlocks.b288 (by omega) h288 large prime
  by_cases h320 : p < 352
  · exact PrimeImageBlocks.b320 (by omega) h320 large prime
  by_cases h352 : p < 384
  · exact PrimeImageBlocks.b352 (by omega) h352 large prime
  by_cases h384 : p < 416
  · exact PrimeImageBlocks.b384 (by omega) h384 large prime
  by_cases h416 : p < 448
  · exact PrimeImageBlocks.b416 (by omega) h416 large prime
  by_cases h448 : p < 480
  · exact PrimeImageBlocks.b448 (by omega) h448 large prime
  by_cases h480 : p < 512
  · exact PrimeImageBlocks.b480 (by omega) h480 large prime
  by_cases h512 : p < 544
  · exact PrimeImageBlocks.b512 (by omega) h512 large prime
  by_cases h544 : p < 576
  · exact PrimeImageBlocks.b544 (by omega) h544 large prime
  by_cases h576 : p < 608
  · exact PrimeImageBlocks.b576 (by omega) h576 large prime
  by_cases h608 : p < 640
  · exact PrimeImageBlocks.b608 (by omega) h608 large prime
  by_cases h640 : p < 672
  · exact PrimeImageBlocks.b640 (by omega) h640 large prime
  by_cases h672 : p < 704
  · exact PrimeImageBlocks.b672 (by omega) h672 large prime
  by_cases h704 : p < 736
  · exact PrimeImageBlocks.b704 (by omega) h704 large prime
  exact PrimeImageBlocks.b736 (by omega) lim large prime

end PrimeImageBlocks

private theorem primeImageGood0 :
    ∀ i ∈ range 12,
      atPrime (0+i) < 764 ∧ 7 ≤ atPrime (0+i) ∧ (atPrime (0+i)).Prime := by
  decide +kernel

private theorem primeImageGood12 :
    ∀ i ∈ range 12,
      atPrime (12+i) < 764 ∧ 7 ≤ atPrime (12+i) ∧ (atPrime (12+i)).Prime := by
  decide +kernel

private theorem primeImageGood24 :
    ∀ i ∈ range 12,
      atPrime (24+i) < 764 ∧ 7 ≤ atPrime (24+i) ∧ (atPrime (24+i)).Prime := by
  decide +kernel

private theorem primeImageGood36 :
    ∀ i ∈ range 12,
      atPrime (36+i) < 764 ∧ 7 ≤ atPrime (36+i) ∧ (atPrime (36+i)).Prime := by
  decide +kernel

private theorem primeImageGood48 :
    ∀ i ∈ range 12,
      atPrime (48+i) < 764 ∧ 7 ≤ atPrime (48+i) ∧ (atPrime (48+i)).Prime := by
  decide +kernel

private theorem primeImageGood60 :
    ∀ i ∈ range 12,
      atPrime (60+i) < 764 ∧ 7 ≤ atPrime (60+i) ∧ (atPrime (60+i)).Prime := by
  decide +kernel

private theorem primeImageGood72 :
    ∀ i ∈ range 12,
      atPrime (72+i) < 764 ∧ 7 ≤ atPrime (72+i) ∧ (atPrime (72+i)).Prime := by
  decide +kernel

private theorem primeImageGood84 :
    ∀ i ∈ range 12,
      atPrime (84+i) < 764 ∧ 7 ≤ atPrime (84+i) ∧ (atPrime (84+i)).Prime := by
  decide +kernel

private theorem primeImageGood96 :
    ∀ i ∈ range 12,
      atPrime (96+i) < 764 ∧ 7 ≤ atPrime (96+i) ∧ (atPrime (96+i)).Prime := by
  decide +kernel

private theorem primeImageGood108 :
    ∀ i ∈ range 12,
      atPrime (108+i) < 764 ∧ 7 ≤ atPrime (108+i) ∧ (atPrime (108+i)).Prime := by
  decide +kernel

private theorem primeImageGood120 :
    ∀ i ∈ range 12,
      atPrime (120+i) < 764 ∧ 7 ≤ atPrime (120+i) ∧ (atPrime (120+i)).Prime := by
  decide +kernel

private theorem primeImageGood (i : ℕ) (hi : i < 132) :
    atPrime i < 764 ∧ 7 ≤ atPrime i ∧ (atPrime i).Prime := by
  by_cases next0 : i < 12
  · have h := primeImageGood0 (i-0) (mem_range.mpr (by omega))
    rwa [show 0+(i-0)=i by omega] at h
  by_cases next12 : i < 24
  · have h := primeImageGood12 (i-12) (mem_range.mpr (by omega))
    rwa [show 12+(i-12)=i by omega] at h
  by_cases next24 : i < 36
  · have h := primeImageGood24 (i-24) (mem_range.mpr (by omega))
    rwa [show 24+(i-24)=i by omega] at h
  by_cases next36 : i < 48
  · have h := primeImageGood36 (i-36) (mem_range.mpr (by omega))
    rwa [show 36+(i-36)=i by omega] at h
  by_cases next48 : i < 60
  · have h := primeImageGood48 (i-48) (mem_range.mpr (by omega))
    rwa [show 48+(i-48)=i by omega] at h
  by_cases next60 : i < 72
  · have h := primeImageGood60 (i-60) (mem_range.mpr (by omega))
    rwa [show 60+(i-60)=i by omega] at h
  by_cases next72 : i < 84
  · have h := primeImageGood72 (i-72) (mem_range.mpr (by omega))
    rwa [show 72+(i-72)=i by omega] at h
  by_cases next84 : i < 96
  · have h := primeImageGood84 (i-84) (mem_range.mpr (by omega))
    rwa [show 84+(i-84)=i by omega] at h
  by_cases next96 : i < 108
  · have h := primeImageGood96 (i-96) (mem_range.mpr (by omega))
    rwa [show 96+(i-96)=i by omega] at h
  by_cases next108 : i < 120
  · have h := primeImageGood108 (i-108) (mem_range.mpr (by omega))
    rwa [show 108+(i-108)=i by omega] at h
  have h := primeImageGood120 (i-120) (mem_range.mpr (by omega))
  rwa [show 120+(i-120)=i by omega] at h

private theorem prime_image :
    (range 132).image atPrime = FourthRep.primes 764 := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨bound, large, prime⟩ := primeImageGood i (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr bound, large, prime⟩
  · intro hp
    exact PrimeImageBlocks.cover hp

private theorem prime_index_injective : Set.InjOn atPrime (↑(range 132) : Set ℕ) := by
  have checked : (List.range 131).all (fun j => decide (atPrime j < atPrime (j+1))) = true := by
    decide +kernel
  have increasing : StrictMono (fun j : Fin 132 => atPrime j.val) :=
    Fin.strictMono_iff_lt_succ.mpr fun j =>
      of_decide_eq_true (List.all_eq_true.mp checked j.val (List.mem_range.mpr j.isLt))
  intro i hi j hj same
  have eq : (⟨i,mem_range.mp hi⟩ : Fin 132) = ⟨j,mem_range.mp hj⟩ := increasing.injective same
  exact congrArg Fin.val eq

set_option maxRecDepth 20000 in
private theorem index_iff (k q : ℕ) :
    FourthRep.Reach k q ↔ Reach weight (range 132) k q := by
  constructor
  · rintro ⟨s,sub,count,total⟩
    let t := (range 132).filter (fun i => atPrime i ∈ s)
    have within : t ⊆ range 132 := filter_subset _ _
    have image : t.image atPrime = s := by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        have inImage : p ∈ (range 132).image atPrime := by rw [prime_image]; exact sub hp
        obtain ⟨idx, idxRange, idxEq⟩ := Finset.mem_image.mp inImage
        have inS : atPrime idx ∈ s := idxEq.symm ▸ hp
        have idxT : idx ∈ t := Finset.mem_filter.mpr
          (show idx ∈ range 132 ∧ atPrime idx ∈ s from ⟨idxRange,inS⟩)
        exact Finset.mem_image.mpr ⟨idx,idxT,idxEq⟩
    have inj : Set.InjOn atPrime ↑t :=
      fun _ hi _ hj eq => prime_index_injective (within hi) (within hj) eq
    rw [← image,card_image_of_injOn inj] at count
    rw [← image,sum_image (by intro i hi j hj eq; exact inj hi hj eq)] at total
    exact ⟨t,within,count,total⟩
  · rintro ⟨s,sub,count,total⟩
    have inj : Set.InjOn atPrime ↑s :=
      fun _ hi _ hj eq => prime_index_injective (sub hi) (sub hj) eq
    refine ⟨s.image atPrime, ?_, ?_, ?_⟩
    · rw [← prime_image]
      exact image_subset_image sub
    · rwa [card_image_of_injOn inj]
    · rw [sum_image (by intro i hi j hj eq; exact inj hi hj eq)]
      exact total

private def items : List ℕ := (List.range 132).reverse

def smallFast (k cap : ℕ) : ℕ :=
  strictFrom k [⟨0,1⟩] (items.map weight) (needs (cap+1) k [(k,0)])
    (fun out => expanded (row out k))

private theorem small_sound (k cap q : ℕ) (bound : q ≤ cap) :
    (smallFast k cap).testBit q = true ↔ FourthRep.Reach k q := by
  let after := needs (cap+1) k [(k,0)]
  have nd : items.Nodup := List.nodup_reverse.mpr List.nodup_range
  have sup : items.toFinset = range 132 := by ext; simp [items]
  have exp := Balanced.high_exact weight k cap items nd k q (le_refl _) bound
  rw [sup] at exp
  have seed : BalancedWindows.Corr k cap [⟨0,1⟩] [1] (fronts k (items.map weight) after) := by
    intro j q _ _ _
    cases j <;> simp [row,lookup,expanded,empty]
  have needed : q < limit after k := by
    change q < limit (needs (cap+1) k [(k,0)]) k
    rw [need_get _ _ _ _ (le_refl _)]
    simp [need] <;> omega
  have hit := BalancedWindows.propagate weight k cap [⟨0,1⟩] [1] items after seed
    k q (le_refl _) bound needed
  rw [smallFast, strictFrom_eq, hit, exp, index_iff]

def highFast (k c cap : ℕ) : ℕ :=
  strictFrom c [⟨0,1⟩] (BalancedWindows.highWeights k) (BalancedWindows.highDemand k c cap)
    (fun high => forceWindows (BalancedWindows.reverseTable c high) [] (fun start =>
      strictFrom c start (BalancedWindows.lowWeights k) (BalancedWindows.demand k c cap)
        (fun out => expanded (row out c) <<< Limits.initial k)))

private theorem high_sound (k c cap q : ℕ) (bound : q ≤ cap)
    (checked : Limits.checkBounds k c cap = true) :
    (highFast k c cap).testBit q = true ↔ FourthRep.Reach k q := by
  rw [highFast,strictFrom_eq,forceWindows_eq,strictFrom_eq]
  change ((expanded (row (BalancedWindows.table k c cap) c) <<< Limits.initial k).testBit q = true) ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      BalancedWindows.captures k c cap (q-Limits.initial k) (Nat.sub_le_sub_right bound _)]
  exact ((index_iff k q).trans (Balanced.evaluated k c cap q checked bound)).symm

def tallyPieces (v start : ℕ) : List ℕ → ℕ
  | [] => 0
  | len::rest => FourthPaged.forceNat (FourthWinFast.pop len (slice v start len)) fun a =>
      FourthPaged.forceNat (tallyPieces v (start+len) rest) fun b => a+b

private theorem tallyPieces_eq (v start : ℕ) (parts : List ℕ)
    (small : ∀ n ∈ parts, (n+31)/32 < 4294967295) :
    missingSum v (start+parts.sum) = missingSum v start + tallyPieces v start parts := by
  induction parts generalizing start with
  | nil => simp [tallyPieces]
  | cons len rest ih =>
      have checkTail : ∀ n ∈ rest, (n+31)/32 < 4294967295 :=
        fun n hn => small n (List.mem_cons_of_mem _ hn)
      have checkHead := small len List.mem_cons_self
      calc
        _ = missingSum v ((start+len)+rest.sum) := by simp [Nat.add_assoc]
        _ = missingSum v (start+len) + tallyPieces v (start+len) rest := ih _ checkTail
        _ = _ := by rw [add_slice, ← pop_eq_sum _ _ checkHead]; simp [tallyPieces,Nat.add_assoc]

end MixedRowPackage



namespace FourthWindowWitness
open FourthWindowCheckpoint

abbrev Segment := List Nat × List Nat

inductive Chain (c : Nat) : Saved → List Segment → Saved → Prop
  | nil (s) : Chain c s [] s
  | step {a b z : Saved} {w h : List Nat} {tail : List Segment} :
    advance c a w h = b → Chain c b tail z → Chain c a ((w,h)::tail) z

abbrev Accepted (n c : Nat) (opts : List (Nat × Nat)) (blocks : List Segment) (ans : Nat) : Prop :=
  ∃ s, Chain c seed blocks s ∧ finish n s opts = ans

theorem extend {c : Nat} {a x y : Saved} {ss : List Segment} {w h : List Nat}
    (path : Chain c a ss x) (edge : advance c x w h=y) : Chain c a (ss++[(w,h)]) y := by
  induction path with
  | nil s => exact Chain.step edge (Chain.nil _)
  | step first rest ih => exact Chain.step first (ih edge)

end FourthWindowWitness


namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

abbrev reverseSaved (c : Nat) (s : Saved) : Saved :=
  (List.range (c+1)).map (fun j => s[c-j]?.getD (0,0))

abbrev finishMixed (small bigSwaps baseline n : Nat) (lo hi : Saved) :=
  let final := union (row (unpack lo) small) (shift (row (unpack hi) bigSwaps) baseline)
  let width := n-final.offset
  min n final.offset + FourthWinFast.pop width final.bits

abbrev Accepted (small bigSwaps baseline n ans : Nat)
    (addHigh omitLow normal : List Segment) : Prop :=
  ∃ hi down lo, Chain bigSwaps seed addHigh hi ∧
    Chain bigSwaps (reverseSaved bigSwaps hi) omitLow down ∧
    Chain small seed normal lo ∧ finishMixed small bigSwaps baseline n lo down=ans

end FourthExchange.Numeric

namespace FourthWindowWitness
open FourthWindowCheckpoint FourthWindow
def weights : List Segment → List ℕ
  | [] => []
  | (w,_)::rest => weights rest ++ w

def compatible (c : ℕ) : List ℕ → List Segment → List ℕ → Bool
  | now, [], final => decide (now=final)
  | now,(w,nxt)::rest,final => decide (fronts c w nxt=now) && compatible c nxt rest final

end FourthWindowWitness

namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

theorem append_from (c : ℕ) (base : List Window) (more prev after : List ℕ) :
    runFrom c base (more ++ prev) after=runFrom c (runFrom c base prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,runFrom,fronts,ih]

theorem checked_from {c : ℕ} {a z : Saved} {ss : List Segment} (chain : Chain c a ss z)
    (base : List Window) (prev before final : List ℕ) (prior : a=pack (runFrom c base prev before))
    (ok : compatible c before ss final=true) :
    z=pack (runFrom c base (FourthWindowWitness.weights ss ++ prev) final) := by
  induction chain generalizing prev before with
  | nil s =>
    simp only [compatible,decide_eq_true_eq] at ok
    simpa [FourthWindowWitness.weights,← ok] using prior
  | @step a b z w h tail edge rest ih =>
    have guard := Bool.and_eq_true_iff.mp ok
    have rangeEq : fronts c w h=before := of_decide_eq_true guard.1
    have bv : b=pack (runFrom c base (w++prev) h) := by
      rw [← edge,FourthWindowCheckpoint.advance,strictFrom_eq,prior,unpack_pack,append_from,rangeEq]
    simpa [FourthWindowWitness.weights,List.append_assoc] using ih (w++prev) h bv guard.2

theorem reverse_pack (c : ℕ) (xs : List Window) : reverseSaved c (pack xs)=pack (BalancedWindows.reverseTable c xs) := by
  unfold reverseSaved pack BalancedWindows.reverseTable
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [List.getElem?_map,Function.comp_apply,row]
  cases xs[c-i]? with
  | none => rfl
  | some w => cases w; rfl

end FourthExchange.Numeric

namespace FourthExchange.PureReverse
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint FourthWindowWitness
open FourthExchange.Numeric

def lowIds (k : ℕ) := (List.range k).reverse
def highIds (k : ℕ) := (Balanced.highList k).reverse
def lowWs (k : ℕ) := (lowIds k).map (Limits.down k)
def highWs (k : ℕ) := (highIds k).map (Limits.up k)
def lastNeed (k c cap : ℕ) := BalancedWindows.demand k c cap
def firstNeed (k c cap : ℕ) := BalancedWindows.reverseLimits c (fronts c (highWs k) (lastNeed k c cap))
def firstTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (lowWs k) (firstNeed k c cap)
def finalTable (k c cap : ℕ) := runFrom c (BalancedWindows.reverseTable c (firstTable k c cap)) (highWs k) (lastNeed k c cap)

def denseRows (k c cap : ℕ) :=
  let d := cap-Limits.initial k
  let lows := Balanced.runRows (Limits.down k) c d [1] (lowIds k)
  Balanced.runRows (Limits.up k) c d (Balanced.reverseRows c lows) (highIds k)

theorem dense_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
    FourthRep.Reach k q ↔ Limits.initial k≤q ∧ (lookup (denseRows k c cap) c).testBit (q-Limits.initial k)=true := by
  let d := cap-Limits.initial k
  let lows := Balanced.runRows (Limits.down k) c d [1] (lowIds k)
  have ok : ExactRows (Limits.down k) (Limits.low k) c d lows := by
    have good := Balanced.high_exact (Limits.down k) c d (lowIds k) (List.nodup_reverse.mpr List.nodup_range)
    simpa only [lowIds,List.toFinset_reverse,List.toFinset_range,Limits.low,lows] using good
  have good := Balanced.low_exact (Limits.up k) (Limits.down k) (Limits.low k) c d lows (highIds k)
    (List.nodup_reverse.mpr (List.nodup_range.filter _)) ok
  have row := good c (q-Limits.initial k) (le_refl c) (Nat.sub_le_sub_right bound _)
  change ((lookup (denseRows k c cap) c).testBit (q-Limits.initial k)=true ↔ _) at row
  rw [highIds,List.toFinset_reverse,Balanced.high_set] at row
  rw [MixedRowPackage.index_iff,Limits.bounded k c cap q check bound,row]
  constructor
  · rintro ⟨a,al,b,bh,card,small,wt⟩
    exact ⟨by omega,b,bh,a,al,by omega,by omega,by omega⟩
  · rintro ⟨lo,b,bh,a,al,small,card,wt⟩
    exact ⟨a,al,b,bh,by omega,by omega,by omega⟩

theorem corresponds (k c cap : ℕ) :
    BalancedWindows.Corr c (cap-Limits.initial k) (finalTable k c cap) (denseRows k c cap) (lastNeed k c cap) := by
  apply BalancedWindows.propagate
  apply BalancedWindows.reverse
  apply BalancedWindows.propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

def upper (k c cap : ℕ) := shift (row (finalTable k c cap) c) (Limits.initial k)

theorem upper_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
    (expanded (upper k c cap)).testBit q=true ↔ FourthRep.Reach k q := by
  have need : q-Limits.initial k < limit (lastNeed k c cap) c := by
    simp [lastNeed,BalancedWindows.demand,needs,limit,need]
    omega
  have same := corresponds k c cap c (q-Limits.initial k) (le_refl _) (Nat.sub_le_sub_right bound _) need
  rw [upper,expand_shift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,same,dense_bit k c cap q check bound]

end FourthExchange.PureReverse

namespace FourthExchange.PureReverse
open Finset FourthWindow FourthWindowCheckpoint FourthWindowWitness FourthExchange.Numeric

/-- A suffix of outside primes whose costs exceed the whole requested width
cannot alter a bit in the final row. -/
theorem heavy_rows (c width j q : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
    (large : ∀ w∈ws, width≤w) (card_ok : j≤c) (in_request : q<width) (need : q<limit after j) :
    (expanded (row (runFrom c old ws after) j)).testBit q=(expanded (row old j)).testBit q := by
  induction ws generalizing j after with
  | nil => rfl
  | cons w ws ih =>
    have wq : ¬w≤q := by have := large w (by simp);omega
    have rest : ∀ v∈ws, width≤v := fun v hv => large v (List.mem_cons_of_mem _ hv)
    have prev : q<limit (before c w after) j := by rw [before_get _ _ _ _ card_ok];omega
    have eq := ih j (before c w after) rest card_ok prev
    have index : j<c+1 := by omega
    change (expanded (row ((List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)) j)).testBit q=_
    simp only [row,List.getElem?_map,List.getElem?_range index,Option.map_some,Option.getD_some]
    cases j with
    | zero => rw [next,crop_bit _ _ _ need];exact eq
    | succ j =>
      rw [next,expand_union,Nat.testBit_lor,crop_bit _ _ _ need,crop_bit _ _ _ need,expand_shift,Nat.testBit_shiftLeft]
      simp only [decide_eq_false wq,Bool.false_and,Bool.or_false]
      exact eq

theorem heavy_missing (n c j width base : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
    (large : ∀ w∈ws, width≤w) (card_ok : j≤c) (covers : n≤base+width) (need : width≤limit after j)
    (small : (n+31)/32<4294967295) :
    missingCount (shift (row (runFrom c old ws after) j) base) n=missingCount (shift (row old j) base) n := by
  rw [missing_eq _ _ small,missing_eq _ _ small]
  apply sum_congr rfl
  intro q hq
  have under := mem_range.mp hq
  simp only [expand_shift,Nat.testBit_shiftLeft]
  by_cases active : base≤q
  · rw [heavy_rows c width j (q-base) ws old after large card_ok (by omega) (by omega)]
  · simp [active]

theorem table_with_heavy (k c cap : ℕ) (ls hs : List Segment) (heavy lstart hstart : List ℕ)
    (lowShape : FourthWindowWitness.weights ls=lowWs k)
    (highShape : highWs k=heavy++FourthWindowWitness.weights hs)
    (lowGood : compatible c lstart ls (firstNeed k c cap)=true)
    (highGood : compatible c hstart hs (fronts c heavy (lastNeed k c cap))=true)
    (lo hi : Saved) (ltrace : Chain c seed ls lo) (htrace : Chain c (reverseSaved c lo) hs hi) :
    finalTable k c cap=runFrom c (unpack hi) heavy (lastNeed k c cap) := by
  have l := checked_from ltrace [⟨0,1⟩] [] lstart _ (by rfl) lowGood
  rw [List.append_nil,lowShape] at l
  have h := checked_from htrace (BalancedWindows.reverseTable c (firstTable k c cap))
    [] hstart _ (by rw [l,reverse_pack];rfl) highGood
  rw [List.append_nil] at h
  rw [finalTable,highShape,Numeric.append_from,h,unpack_pack]

end FourthExchange.PureReverse



namespace FourthExchange.GlobalLow
def slice (v offset start width : Nat) : Nat :=
  if offset ≤ start then (v >>> (start-offset)) &&& ((1 <<< width)-1)
  else if start+width ≤ offset then 0
  else (v &&& ((1 <<< (start+width-offset))-1)) <<< (offset-start)


theorem bit_slice (v offset start width j : Nat) (hj : j < width) :
    (slice v offset start width).testBit j=(v <<< offset).testBit (start+j) := by
  by_cases left : offset ≤ start
  · have reached : offset ≤ start+j := by omega
    have idx : start-offset+j=start+j-offset := by omega
    simp [slice,left,Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      hj,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,reached,idx]
  · by_cases far : start+width ≤ offset
    · have unreached : ¬offset ≤ start+j := by omega
      simp [slice,left,far,Nat.testBit_shiftLeft,unreached]
    · by_cases reached : offset ≤ start+j
      · have after : offset-start ≤ j := by omega
        have idx : j-(offset-start)=start+j-offset := by omega
        have inside : start+j-offset < start+width-offset := by omega
        simp [slice,left,far,Nat.testBit_shiftLeft,after,reached,idx,Nat.testBit_land,
          Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,inside]
      · have before : ¬offset-start ≤ j := by omega
        simp [slice,left,far,Nat.testBit_shiftLeft,reached,before]


end FourthExchange.GlobalLow


namespace Row84Proof
open Finset OMA.S_oeis_a121571

open FourthQuotientCount FourthWindow FourthWindowCheckpoint FourthWindowWitness

open FourthExchange FourthExchange.Numeric FourthQuotientCount.DAG.Audit.Data
open scoped Classical

open Finset FourthWindow

private theorem missing_card_of_slice (P : ℕ → Prop) (v start width : ℕ)
    (sound : ∀ i < width, v.testBit i = true ↔ P (start+i))
    (safe : (width+31)/32 < 4294967295) :
    ((range width).filter (fun i => ¬ P (start+i))).card = FourthWinFast.pop width v := by
  rw [SevenCount.Tally.pop_eq_sum _ _ safe, Finset.card_filter]
  unfold missingSum
  apply sum_congr rfl
  intro i hi
  have eq := sound i (mem_range.mp hi)
  by_cases hit : v.testBit i = true
  · have present := eq.mp hit
    simp [hit,present]
  · have missing := mt eq.mpr hit
    have flag := Bool.eq_false_iff.mpr hit
    simp [flag,missing]

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total

private theorem public_rep (q : ℕ) (bound : q < 1417710524) :
    (FourthRep.Reach 4 q ∨ FourthRep.Reach 69 q) ↔ FourthRep.BRep (240*q+85) := by
  have within : 240*q+85 ≤ FourthRep.B := by omega
  constructor
  · rintro (lo|hi)
    · exact (FourthRep.rep_iff within).mpr ⟨81,by decide,4,by decide,q,by omega,by omega,lo⟩
    · exact (FourthRep.rep_iff within).mpr ⟨16,by decide,69,by decide,q,by omega,by omega,hi⟩
  · intro represented
    obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff within).mp represented
    simp only [FourthRep.offsets, mem_insert, mem_singleton] at he
    have choices : (k=4 ∧ t=q) ∨ (k=69 ∧ t=q) := by
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl found
    · exact Or.inr found


private def heavyLow : List ℕ := [1397421386,1368271485,1325404700,1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801]

private def lowStart : List ℕ := [864026086,864026434,864026553,864026614,864026624]

private def lowStep01 : Segment := ([5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10],[837176686,845435517,851969847,858245424,864026624])

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def lowState01 : Saved := eval% (FourthWindowCheckpoint.advance 4 seed lowStep01.1 lowStep01.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def lowEdge01 : FourthWindowCheckpoint.advance 4 seed lowStep01.1 lowStep01.2 = lowState01 := by decide +kernel

private def lowStep02 : Segment := ([143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200],[232984365,402330045,562803670,717559436,864026624])

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def lowState02 : Saved := eval% (FourthWindowCheckpoint.advance 4 lowState01 lowStep02.1 lowStep02.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def lowEdge02 : FourthWindowCheckpoint.advance 4 lowState01 lowStep02.1 lowStep02.2 = lowState02 := by decide +kernel

private def lowStep03 : Segment := ([854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188],[0,0,0,0,864026624])

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def lowState03 : Saved := eval% (FourthWindowCheckpoint.advance 4 lowState02 lowStep03.1 lowStep03.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def lowEdge03 : FourthWindowCheckpoint.advance 4 lowState02 lowStep03.1 lowStep03.2 = lowState03 := by decide +kernel

private def lowSteps : List Segment := [lowStep01,lowStep02,lowStep03]

private theorem lowPath : Chain 4 seed lowSteps lowState03 := Chain.step lowEdge01 (Chain.step lowEdge02 (Chain.step lowEdge03 (Chain.nil _)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem low_exact (q : ℕ) (bounded : q < 864026624) :
    (expanded (row (unpack lowState03) 4)).testBit q=true ↔ FourthRep.Reach 4 q := by
  let after := needs 864026624 4 [(4,0)]
  have lowShape' : MixedRowPackage.items.map weight = heavyLow ++ weights lowSteps := by
    decide +kernel
  have compatibleLow : compatible 4 lowStart lowSteps (fronts 4 heavyLow after) = true := by
    decide +kernel
  have last := checked_from lowPath [⟨0,1⟩] [] lowStart _ (by rfl) compatibleLow
  rw [List.append_nil] at last
  have table : runFrom 4 [⟨0,1⟩] (MixedRowPackage.items.map weight) after =
      runFrom 4 (unpack lowState03) heavyLow after := by
    rw [lowShape', Numeric.append_from, last, unpack_pack]
  have big : ∀ w ∈ heavyLow, 864026624 ≤ w := by decide +kernel
  have needed : q < limit after 4 := by
    change q < limit (needs 864026624 4 [(4,0)]) 4
    rw [need_get _ _ _ _ (by decide : 4 ≤ 4)]
    simpa [FourthWindow.need] using bounded
  have exactSuffix := PureReverse.heavy_rows 4 864026624 4 q heavyLow (unpack lowState03) after
    big (by decide) bounded needed
  have sound := MixedRowPackage.small_sound 4 (864026624-1) q (by omega)
  rw [MixedRowPackage.smallFast, strictFrom_eq] at sound
  change (expanded (row (runFrom 4 [⟨0,1⟩] (MixedRowPackage.items.map weight) after) 4)).testBit q = true ↔ _ at sound
  rw [table,exactSuffix] at sound
  exact sound


private def lowRow := row (unpack lowState03) 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem no_high (q : ℕ) (small : q < 864026624) : ¬ FourthRep.Reach 69 q := by
  intro reached
  have cap : Limits.checkBounds 69 0 864026623=true := by decide +kernel
  have base : Limits.initial 69=864950318 := by decide +kernel
  have asIndices := (MixedRowPackage.index_iff 69 q).mp reached
  obtain ⟨a,_,b,_,same,size,total⟩ := (Limits.bounded 69 0 864026623 q cap (by omega)).mp asIndices
  omega


private def overlay (start len : ℕ) : ℕ := GlobalLow.slice lowRow.bits lowRow.offset start len

set_option maxRecDepth 20000 in
private theorem overlay_sound (start len i : ℕ) (inSlice : i < len)
    (bounded : start+i < 864026624) :
    (overlay start len).testBit i = true ↔ Rep (240*(start+i)+85) := by
  have lo := low_exact (start+i) bounded
  have finish := public_rep (start+i) (by omega)
  unfold overlay
  rw [GlobalLow.bit_slice _ _ _ _ _ inSlice]
  change (expanded lowRow).testBit (start+i) = true ↔ _
  constructor
  · intro hit
    exact finish.mp (Or.inl (lo.mp hit))
  · intro rep
    rcases finish.mpr rep with x | x
    · exact lo.mpr x
    · exact (no_high (start+i) bounded x).elim


private def P (q : ℕ) : Prop := Rep (240*q+85)

private theorem tally00 : ((range 0).filter (fun i => ¬ P (0+i))).card = 0 := by simp


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop01 : FourthWinFast.pop 4194304 (overlay 0 4194304) = 4144017 := by decide +kernel

private theorem tally01 :
    ((range 4194304).filter (fun i => ¬ P (0+i))).card = 4144017 :=
  tally_join P 0 0 4194304 0 4194304 0 4144017 4144017
    (by decide) (by decide) (by decide) tally00
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop01)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop02 : FourthWinFast.pop 4194304 (overlay 4194304 4194304) = 4147294 := by decide +kernel

private theorem tally02 :
    ((range 8388608).filter (fun i => ¬ P (0+i))).card = 8291311 :=
  tally_join P 0 4194304 4194304 4194304 8388608 4144017 4147294 8291311
    (by decide) (by decide) (by decide) tally01
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop02)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop03 : FourthWinFast.pop 4194304 (overlay 8388608 4194304) = 4155519 := by decide +kernel

private theorem tally03 :
    ((range 12582912).filter (fun i => ¬ P (0+i))).card = 12446830 :=
  tally_join P 0 8388608 4194304 8388608 12582912 8291311 4155519 12446830
    (by decide) (by decide) (by decide) tally02
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop03)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop04 : FourthWinFast.pop 4194304 (overlay 12582912 4194304) = 4153254 := by decide +kernel

private theorem tally04 :
    ((range 16777216).filter (fun i => ¬ P (0+i))).card = 16600084 :=
  tally_join P 0 12582912 4194304 12582912 16777216 12446830 4153254 16600084
    (by decide) (by decide) (by decide) tally03
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop04)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop05 : FourthWinFast.pop 4194304 (overlay 16777216 4194304) = 4154987 := by decide +kernel

private theorem tally05 :
    ((range 20971520).filter (fun i => ¬ P (0+i))).card = 20755071 :=
  tally_join P 0 16777216 4194304 16777216 20971520 16600084 4154987 20755071
    (by decide) (by decide) (by decide) tally04
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop05)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop06 : FourthWinFast.pop 4194304 (overlay 20971520 4194304) = 4153777 := by decide +kernel

private theorem tally06 :
    ((range 25165824).filter (fun i => ¬ P (0+i))).card = 24908848 :=
  tally_join P 0 20971520 4194304 20971520 25165824 20755071 4153777 24908848
    (by decide) (by decide) (by decide) tally05
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop06)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop07 : FourthWinFast.pop 4194304 (overlay 25165824 4194304) = 4150542 := by decide +kernel

private theorem tally07 :
    ((range 29360128).filter (fun i => ¬ P (0+i))).card = 29059390 :=
  tally_join P 0 25165824 4194304 25165824 29360128 24908848 4150542 29059390
    (by decide) (by decide) (by decide) tally06
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop07)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop08 : FourthWinFast.pop 4194304 (overlay 29360128 4194304) = 4157219 := by decide +kernel

private theorem tally08 :
    ((range 33554432).filter (fun i => ¬ P (0+i))).card = 33216609 :=
  tally_join P 0 29360128 4194304 29360128 33554432 29059390 4157219 33216609
    (by decide) (by decide) (by decide) tally07
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop08)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop09 : FourthWinFast.pop 4194304 (overlay 33554432 4194304) = 4163695 := by decide +kernel

private theorem tally09 :
    ((range 37748736).filter (fun i => ¬ P (0+i))).card = 37380304 :=
  tally_join P 0 33554432 4194304 33554432 37748736 33216609 4163695 37380304
    (by decide) (by decide) (by decide) tally08
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop09)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop10 : FourthWinFast.pop 4194304 (overlay 37748736 4194304) = 4157330 := by decide +kernel

private theorem tally10 :
    ((range 41943040).filter (fun i => ¬ P (0+i))).card = 41537634 :=
  tally_join P 0 37748736 4194304 37748736 41943040 37380304 4157330 41537634
    (by decide) (by decide) (by decide) tally09
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop10)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop11 : FourthWinFast.pop 4194304 (overlay 41943040 4194304) = 4156502 := by decide +kernel

private theorem tally11 :
    ((range 46137344).filter (fun i => ¬ P (0+i))).card = 45694136 :=
  tally_join P 0 41943040 4194304 41943040 46137344 41537634 4156502 45694136
    (by decide) (by decide) (by decide) tally10
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop11)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop12 : FourthWinFast.pop 4194304 (overlay 46137344 4194304) = 4165705 := by decide +kernel

private theorem tally12 :
    ((range 50331648).filter (fun i => ¬ P (0+i))).card = 49859841 :=
  tally_join P 0 46137344 4194304 46137344 50331648 45694136 4165705 49859841
    (by decide) (by decide) (by decide) tally11
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop12)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop13 : FourthWinFast.pop 4194304 (overlay 50331648 4194304) = 4161713 := by decide +kernel

private theorem tally13 :
    ((range 54525952).filter (fun i => ¬ P (0+i))).card = 54021554 :=
  tally_join P 0 50331648 4194304 50331648 54525952 49859841 4161713 54021554
    (by decide) (by decide) (by decide) tally12
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop13)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop14 : FourthWinFast.pop 4194304 (overlay 54525952 4194304) = 4166264 := by decide +kernel

private theorem tally14 :
    ((range 58720256).filter (fun i => ¬ P (0+i))).card = 58187818 :=
  tally_join P 0 54525952 4194304 54525952 58720256 54021554 4166264 58187818
    (by decide) (by decide) (by decide) tally13
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop14)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop15 : FourthWinFast.pop 4194304 (overlay 58720256 4194304) = 4163665 := by decide +kernel

private theorem tally15 :
    ((range 62914560).filter (fun i => ¬ P (0+i))).card = 62351483 :=
  tally_join P 0 58720256 4194304 58720256 62914560 58187818 4163665 62351483
    (by decide) (by decide) (by decide) tally14
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop15)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop16 : FourthWinFast.pop 4194304 (overlay 62914560 4194304) = 4158613 := by decide +kernel

private theorem tally16 :
    ((range 67108864).filter (fun i => ¬ P (0+i))).card = 66510096 :=
  tally_join P 0 62914560 4194304 62914560 67108864 62351483 4158613 66510096
    (by decide) (by decide) (by decide) tally15
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop16)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop17 : FourthWinFast.pop 4194304 (overlay 67108864 4194304) = 4161063 := by decide +kernel

private theorem tally17 :
    ((range 71303168).filter (fun i => ¬ P (0+i))).card = 70671159 :=
  tally_join P 0 67108864 4194304 67108864 71303168 66510096 4161063 70671159
    (by decide) (by decide) (by decide) tally16
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop17)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop18 : FourthWinFast.pop 4194304 (overlay 71303168 4194304) = 4166308 := by decide +kernel

private theorem tally18 :
    ((range 75497472).filter (fun i => ¬ P (0+i))).card = 74837467 :=
  tally_join P 0 71303168 4194304 71303168 75497472 70671159 4166308 74837467
    (by decide) (by decide) (by decide) tally17
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop18)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop19 : FourthWinFast.pop 4194304 (overlay 75497472 4194304) = 4162226 := by decide +kernel

private theorem tally19 :
    ((range 79691776).filter (fun i => ¬ P (0+i))).card = 78999693 :=
  tally_join P 0 75497472 4194304 75497472 79691776 74837467 4162226 78999693
    (by decide) (by decide) (by decide) tally18
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop19)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop20 : FourthWinFast.pop 4194304 (overlay 79691776 4194304) = 4161828 := by decide +kernel

private theorem tally20 :
    ((range 83886080).filter (fun i => ¬ P (0+i))).card = 83161521 :=
  tally_join P 0 79691776 4194304 79691776 83886080 78999693 4161828 83161521
    (by decide) (by decide) (by decide) tally19
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop20)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop21 : FourthWinFast.pop 4194304 (overlay 83886080 4194304) = 4162846 := by decide +kernel

private theorem tally21 :
    ((range 88080384).filter (fun i => ¬ P (0+i))).card = 87324367 :=
  tally_join P 0 83886080 4194304 83886080 88080384 83161521 4162846 87324367
    (by decide) (by decide) (by decide) tally20
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop21)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop22 : FourthWinFast.pop 4194304 (overlay 88080384 4194304) = 4160778 := by decide +kernel

private theorem tally22 :
    ((range 92274688).filter (fun i => ¬ P (0+i))).card = 91485145 :=
  tally_join P 0 88080384 4194304 88080384 92274688 87324367 4160778 91485145
    (by decide) (by decide) (by decide) tally21
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop22)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop23 : FourthWinFast.pop 4194304 (overlay 92274688 4194304) = 4161670 := by decide +kernel

private theorem tally23 :
    ((range 96468992).filter (fun i => ¬ P (0+i))).card = 95646815 :=
  tally_join P 0 92274688 4194304 92274688 96468992 91485145 4161670 95646815
    (by decide) (by decide) (by decide) tally22
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop23)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop24 : FourthWinFast.pop 4194304 (overlay 96468992 4194304) = 4164635 := by decide +kernel

private theorem tally24 :
    ((range 100663296).filter (fun i => ¬ P (0+i))).card = 99811450 :=
  tally_join P 0 96468992 4194304 96468992 100663296 95646815 4164635 99811450
    (by decide) (by decide) (by decide) tally23
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop24)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop25 : FourthWinFast.pop 4194304 (overlay 100663296 4194304) = 4162603 := by decide +kernel

private theorem tally25 :
    ((range 104857600).filter (fun i => ¬ P (0+i))).card = 103974053 :=
  tally_join P 0 100663296 4194304 100663296 104857600 99811450 4162603 103974053
    (by decide) (by decide) (by decide) tally24
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop25)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop26 : FourthWinFast.pop 4194304 (overlay 104857600 4194304) = 4161838 := by decide +kernel

private theorem tally26 :
    ((range 109051904).filter (fun i => ¬ P (0+i))).card = 108135891 :=
  tally_join P 0 104857600 4194304 104857600 109051904 103974053 4161838 108135891
    (by decide) (by decide) (by decide) tally25
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop26)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop27 : FourthWinFast.pop 4194304 (overlay 109051904 4194304) = 4163700 := by decide +kernel

private theorem tally27 :
    ((range 113246208).filter (fun i => ¬ P (0+i))).card = 112299591 :=
  tally_join P 0 109051904 4194304 109051904 113246208 108135891 4163700 112299591
    (by decide) (by decide) (by decide) tally26
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop27)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop28 : FourthWinFast.pop 4194304 (overlay 113246208 4194304) = 4164632 := by decide +kernel

private theorem tally28 :
    ((range 117440512).filter (fun i => ¬ P (0+i))).card = 116464223 :=
  tally_join P 0 113246208 4194304 113246208 117440512 112299591 4164632 116464223
    (by decide) (by decide) (by decide) tally27
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop28)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop29 : FourthWinFast.pop 4194304 (overlay 117440512 4194304) = 4164291 := by decide +kernel

private theorem tally29 :
    ((range 121634816).filter (fun i => ¬ P (0+i))).card = 120628514 :=
  tally_join P 0 117440512 4194304 117440512 121634816 116464223 4164291 120628514
    (by decide) (by decide) (by decide) tally28
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop29)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop30 : FourthWinFast.pop 4194304 (overlay 121634816 4194304) = 4168670 := by decide +kernel

private theorem tally30 :
    ((range 125829120).filter (fun i => ¬ P (0+i))).card = 124797184 :=
  tally_join P 0 121634816 4194304 121634816 125829120 120628514 4168670 124797184
    (by decide) (by decide) (by decide) tally29
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop30)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop31 : FourthWinFast.pop 4194304 (overlay 125829120 4194304) = 4166001 := by decide +kernel

private theorem tally31 :
    ((range 130023424).filter (fun i => ¬ P (0+i))).card = 128963185 :=
  tally_join P 0 125829120 4194304 125829120 130023424 124797184 4166001 128963185
    (by decide) (by decide) (by decide) tally30
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop31)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop32 : FourthWinFast.pop 4194304 (overlay 130023424 4194304) = 4161307 := by decide +kernel

private theorem tally32 :
    ((range 134217728).filter (fun i => ¬ P (0+i))).card = 133124492 :=
  tally_join P 0 130023424 4194304 130023424 134217728 128963185 4161307 133124492
    (by decide) (by decide) (by decide) tally31
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop32)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop33 : FourthWinFast.pop 4194304 (overlay 134217728 4194304) = 4165919 := by decide +kernel

private theorem tally33 :
    ((range 138412032).filter (fun i => ¬ P (0+i))).card = 137290411 :=
  tally_join P 0 134217728 4194304 134217728 138412032 133124492 4165919 137290411
    (by decide) (by decide) (by decide) tally32
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop33)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop34 : FourthWinFast.pop 4194304 (overlay 138412032 4194304) = 4169176 := by decide +kernel

private theorem tally34 :
    ((range 142606336).filter (fun i => ¬ P (0+i))).card = 141459587 :=
  tally_join P 0 138412032 4194304 138412032 142606336 137290411 4169176 141459587
    (by decide) (by decide) (by decide) tally33
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop34)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop35 : FourthWinFast.pop 4194304 (overlay 142606336 4194304) = 4163407 := by decide +kernel

private theorem tally35 :
    ((range 146800640).filter (fun i => ¬ P (0+i))).card = 145622994 :=
  tally_join P 0 142606336 4194304 142606336 146800640 141459587 4163407 145622994
    (by decide) (by decide) (by decide) tally34
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop35)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop36 : FourthWinFast.pop 4194304 (overlay 146800640 4194304) = 4161561 := by decide +kernel

private theorem tally36 :
    ((range 150994944).filter (fun i => ¬ P (0+i))).card = 149784555 :=
  tally_join P 0 146800640 4194304 146800640 150994944 145622994 4161561 149784555
    (by decide) (by decide) (by decide) tally35
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop36)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop37 : FourthWinFast.pop 4194304 (overlay 150994944 4194304) = 4165997 := by decide +kernel

private theorem tally37 :
    ((range 155189248).filter (fun i => ¬ P (0+i))).card = 153950552 :=
  tally_join P 0 150994944 4194304 150994944 155189248 149784555 4165997 153950552
    (by decide) (by decide) (by decide) tally36
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop37)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop38 : FourthWinFast.pop 4194304 (overlay 155189248 4194304) = 4160559 := by decide +kernel

private theorem tally38 :
    ((range 159383552).filter (fun i => ¬ P (0+i))).card = 158111111 :=
  tally_join P 0 155189248 4194304 155189248 159383552 153950552 4160559 158111111
    (by decide) (by decide) (by decide) tally37
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop38)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop39 : FourthWinFast.pop 4194304 (overlay 159383552 4194304) = 4162258 := by decide +kernel

private theorem tally39 :
    ((range 163577856).filter (fun i => ¬ P (0+i))).card = 162273369 :=
  tally_join P 0 159383552 4194304 159383552 163577856 158111111 4162258 162273369
    (by decide) (by decide) (by decide) tally38
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop39)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop40 : FourthWinFast.pop 4194304 (overlay 163577856 4194304) = 4165498 := by decide +kernel

private theorem tally40 :
    ((range 167772160).filter (fun i => ¬ P (0+i))).card = 166438867 :=
  tally_join P 0 163577856 4194304 163577856 167772160 162273369 4165498 166438867
    (by decide) (by decide) (by decide) tally39
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop40)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop41 : FourthWinFast.pop 4194304 (overlay 167772160 4194304) = 4159930 := by decide +kernel

private theorem tally41 :
    ((range 171966464).filter (fun i => ¬ P (0+i))).card = 170598797 :=
  tally_join P 0 167772160 4194304 167772160 171966464 166438867 4159930 170598797
    (by decide) (by decide) (by decide) tally40
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop41)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop42 : FourthWinFast.pop 4194304 (overlay 171966464 4194304) = 4163910 := by decide +kernel

private theorem tally42 :
    ((range 176160768).filter (fun i => ¬ P (0+i))).card = 174762707 :=
  tally_join P 0 171966464 4194304 171966464 176160768 170598797 4163910 174762707
    (by decide) (by decide) (by decide) tally41
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop42)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop43 : FourthWinFast.pop 4194304 (overlay 176160768 4194304) = 4168563 := by decide +kernel

private theorem tally43 :
    ((range 180355072).filter (fun i => ¬ P (0+i))).card = 178931270 :=
  tally_join P 0 176160768 4194304 176160768 180355072 174762707 4168563 178931270
    (by decide) (by decide) (by decide) tally42
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop43)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop44 : FourthWinFast.pop 4194304 (overlay 180355072 4194304) = 4162621 := by decide +kernel

private theorem tally44 :
    ((range 184549376).filter (fun i => ¬ P (0+i))).card = 183093891 :=
  tally_join P 0 180355072 4194304 180355072 184549376 178931270 4162621 183093891
    (by decide) (by decide) (by decide) tally43
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop44)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop45 : FourthWinFast.pop 4194304 (overlay 184549376 4194304) = 4163110 := by decide +kernel

private theorem tally45 :
    ((range 188743680).filter (fun i => ¬ P (0+i))).card = 187257001 :=
  tally_join P 0 184549376 4194304 184549376 188743680 183093891 4163110 187257001
    (by decide) (by decide) (by decide) tally44
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop45)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop46 : FourthWinFast.pop 4194304 (overlay 188743680 4194304) = 4160481 := by decide +kernel

private theorem tally46 :
    ((range 192937984).filter (fun i => ¬ P (0+i))).card = 191417482 :=
  tally_join P 0 188743680 4194304 188743680 192937984 187257001 4160481 191417482
    (by decide) (by decide) (by decide) tally45
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop46)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop47 : FourthWinFast.pop 4194304 (overlay 192937984 4194304) = 4159787 := by decide +kernel

private theorem tally47 :
    ((range 197132288).filter (fun i => ¬ P (0+i))).card = 195577269 :=
  tally_join P 0 192937984 4194304 192937984 197132288 191417482 4159787 195577269
    (by decide) (by decide) (by decide) tally46
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop47)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop48 : FourthWinFast.pop 4194304 (overlay 197132288 4194304) = 4158158 := by decide +kernel

private theorem tally48 :
    ((range 201326592).filter (fun i => ¬ P (0+i))).card = 199735427 :=
  tally_join P 0 197132288 4194304 197132288 201326592 195577269 4158158 199735427
    (by decide) (by decide) (by decide) tally47
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop48)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop49 : FourthWinFast.pop 4194304 (overlay 201326592 4194304) = 4162681 := by decide +kernel

private theorem tally49 :
    ((range 205520896).filter (fun i => ¬ P (0+i))).card = 203898108 :=
  tally_join P 0 201326592 4194304 201326592 205520896 199735427 4162681 203898108
    (by decide) (by decide) (by decide) tally48
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop49)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop50 : FourthWinFast.pop 4194304 (overlay 205520896 4194304) = 4164030 := by decide +kernel

private theorem tally50 :
    ((range 209715200).filter (fun i => ¬ P (0+i))).card = 208062138 :=
  tally_join P 0 205520896 4194304 205520896 209715200 203898108 4164030 208062138
    (by decide) (by decide) (by decide) tally49
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop50)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop51 : FourthWinFast.pop 4194304 (overlay 209715200 4194304) = 4165298 := by decide +kernel

private theorem tally51 :
    ((range 213909504).filter (fun i => ¬ P (0+i))).card = 212227436 :=
  tally_join P 0 209715200 4194304 209715200 213909504 208062138 4165298 212227436
    (by decide) (by decide) (by decide) tally50
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop51)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop52 : FourthWinFast.pop 4194304 (overlay 213909504 4194304) = 4168065 := by decide +kernel

private theorem tally52 :
    ((range 218103808).filter (fun i => ¬ P (0+i))).card = 216395501 :=
  tally_join P 0 213909504 4194304 213909504 218103808 212227436 4168065 216395501
    (by decide) (by decide) (by decide) tally51
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop52)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop53 : FourthWinFast.pop 4194304 (overlay 218103808 4194304) = 4163078 := by decide +kernel

private theorem tally53 :
    ((range 222298112).filter (fun i => ¬ P (0+i))).card = 220558579 :=
  tally_join P 0 218103808 4194304 218103808 222298112 216395501 4163078 220558579
    (by decide) (by decide) (by decide) tally52
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop53)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop54 : FourthWinFast.pop 4194304 (overlay 222298112 4194304) = 4164054 := by decide +kernel

private theorem tally54 :
    ((range 226492416).filter (fun i => ¬ P (0+i))).card = 224722633 :=
  tally_join P 0 222298112 4194304 222298112 226492416 220558579 4164054 224722633
    (by decide) (by decide) (by decide) tally53
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop54)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop55 : FourthWinFast.pop 4194304 (overlay 226492416 4194304) = 4169521 := by decide +kernel

private theorem tally55 :
    ((range 230686720).filter (fun i => ¬ P (0+i))).card = 228892154 :=
  tally_join P 0 226492416 4194304 226492416 230686720 224722633 4169521 228892154
    (by decide) (by decide) (by decide) tally54
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop55)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop56 : FourthWinFast.pop 4194304 (overlay 230686720 4194304) = 4166913 := by decide +kernel

private theorem tally56 :
    ((range 234881024).filter (fun i => ¬ P (0+i))).card = 233059067 :=
  tally_join P 0 230686720 4194304 230686720 234881024 228892154 4166913 233059067
    (by decide) (by decide) (by decide) tally55
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop56)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop57 : FourthWinFast.pop 4194304 (overlay 234881024 4194304) = 4164124 := by decide +kernel

private theorem tally57 :
    ((range 239075328).filter (fun i => ¬ P (0+i))).card = 237223191 :=
  tally_join P 0 234881024 4194304 234881024 239075328 233059067 4164124 237223191
    (by decide) (by decide) (by decide) tally56
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop57)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop58 : FourthWinFast.pop 4194304 (overlay 239075328 4194304) = 4164667 := by decide +kernel

private theorem tally58 :
    ((range 243269632).filter (fun i => ¬ P (0+i))).card = 241387858 :=
  tally_join P 0 239075328 4194304 239075328 243269632 237223191 4164667 241387858
    (by decide) (by decide) (by decide) tally57
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop58)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop59 : FourthWinFast.pop 4194304 (overlay 243269632 4194304) = 4164018 := by decide +kernel

private theorem tally59 :
    ((range 247463936).filter (fun i => ¬ P (0+i))).card = 245551876 :=
  tally_join P 0 243269632 4194304 243269632 247463936 241387858 4164018 245551876
    (by decide) (by decide) (by decide) tally58
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop59)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop60 : FourthWinFast.pop 4194304 (overlay 247463936 4194304) = 4165619 := by decide +kernel

private theorem tally60 :
    ((range 251658240).filter (fun i => ¬ P (0+i))).card = 249717495 :=
  tally_join P 0 247463936 4194304 247463936 251658240 245551876 4165619 249717495
    (by decide) (by decide) (by decide) tally59
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop60)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop61 : FourthWinFast.pop 4194304 (overlay 251658240 4194304) = 4168983 := by decide +kernel

private theorem tally61 :
    ((range 255852544).filter (fun i => ¬ P (0+i))).card = 253886478 :=
  tally_join P 0 251658240 4194304 251658240 255852544 249717495 4168983 253886478
    (by decide) (by decide) (by decide) tally60
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop61)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop62 : FourthWinFast.pop 4194304 (overlay 255852544 4194304) = 4164311 := by decide +kernel

private theorem tally62 :
    ((range 260046848).filter (fun i => ¬ P (0+i))).card = 258050789 :=
  tally_join P 0 255852544 4194304 255852544 260046848 253886478 4164311 258050789
    (by decide) (by decide) (by decide) tally61
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop62)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop63 : FourthWinFast.pop 4194304 (overlay 260046848 4194304) = 4163635 := by decide +kernel

private theorem tally63 :
    ((range 264241152).filter (fun i => ¬ P (0+i))).card = 262214424 :=
  tally_join P 0 260046848 4194304 260046848 264241152 258050789 4163635 262214424
    (by decide) (by decide) (by decide) tally62
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop63)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop64 : FourthWinFast.pop 4194304 (overlay 264241152 4194304) = 4164648 := by decide +kernel

private theorem tally64 :
    ((range 268435456).filter (fun i => ¬ P (0+i))).card = 266379072 :=
  tally_join P 0 264241152 4194304 264241152 268435456 262214424 4164648 266379072
    (by decide) (by decide) (by decide) tally63
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop64)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop65 : FourthWinFast.pop 4194304 (overlay 268435456 4194304) = 4164793 := by decide +kernel

private theorem tally65 :
    ((range 272629760).filter (fun i => ¬ P (0+i))).card = 270543865 :=
  tally_join P 0 268435456 4194304 268435456 272629760 266379072 4164793 270543865
    (by decide) (by decide) (by decide) tally64
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop65)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop66 : FourthWinFast.pop 4194304 (overlay 272629760 4194304) = 4166096 := by decide +kernel

private theorem tally66 :
    ((range 276824064).filter (fun i => ¬ P (0+i))).card = 274709961 :=
  tally_join P 0 272629760 4194304 272629760 276824064 270543865 4166096 274709961
    (by decide) (by decide) (by decide) tally65
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop66)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop67 : FourthWinFast.pop 4194304 (overlay 276824064 4194304) = 4163715 := by decide +kernel

private theorem tally67 :
    ((range 281018368).filter (fun i => ¬ P (0+i))).card = 278873676 :=
  tally_join P 0 276824064 4194304 276824064 281018368 274709961 4163715 278873676
    (by decide) (by decide) (by decide) tally66
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop67)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop68 : FourthWinFast.pop 4194304 (overlay 281018368 4194304) = 4163654 := by decide +kernel

private theorem tally68 :
    ((range 285212672).filter (fun i => ¬ P (0+i))).card = 283037330 :=
  tally_join P 0 281018368 4194304 281018368 285212672 278873676 4163654 283037330
    (by decide) (by decide) (by decide) tally67
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop68)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop69 : FourthWinFast.pop 4194304 (overlay 285212672 4194304) = 4165644 := by decide +kernel

private theorem tally69 :
    ((range 289406976).filter (fun i => ¬ P (0+i))).card = 287202974 :=
  tally_join P 0 285212672 4194304 285212672 289406976 283037330 4165644 287202974
    (by decide) (by decide) (by decide) tally68
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop69)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop70 : FourthWinFast.pop 4194304 (overlay 289406976 4194304) = 4168470 := by decide +kernel

private theorem tally70 :
    ((range 293601280).filter (fun i => ¬ P (0+i))).card = 291371444 :=
  tally_join P 0 289406976 4194304 289406976 293601280 287202974 4168470 291371444
    (by decide) (by decide) (by decide) tally69
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop70)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop71 : FourthWinFast.pop 4194304 (overlay 293601280 4194304) = 4169370 := by decide +kernel

private theorem tally71 :
    ((range 297795584).filter (fun i => ¬ P (0+i))).card = 295540814 :=
  tally_join P 0 293601280 4194304 293601280 297795584 291371444 4169370 295540814
    (by decide) (by decide) (by decide) tally70
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop71)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop72 : FourthWinFast.pop 4194304 (overlay 297795584 4194304) = 4168808 := by decide +kernel

private theorem tally72 :
    ((range 301989888).filter (fun i => ¬ P (0+i))).card = 299709622 :=
  tally_join P 0 297795584 4194304 297795584 301989888 295540814 4168808 299709622
    (by decide) (by decide) (by decide) tally71
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop72)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop73 : FourthWinFast.pop 4194304 (overlay 301989888 4194304) = 4170510 := by decide +kernel

private theorem tally73 :
    ((range 306184192).filter (fun i => ¬ P (0+i))).card = 303880132 :=
  tally_join P 0 301989888 4194304 301989888 306184192 299709622 4170510 303880132
    (by decide) (by decide) (by decide) tally72
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop73)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop74 : FourthWinFast.pop 4194304 (overlay 306184192 4194304) = 4165379 := by decide +kernel

private theorem tally74 :
    ((range 310378496).filter (fun i => ¬ P (0+i))).card = 308045511 :=
  tally_join P 0 306184192 4194304 306184192 310378496 303880132 4165379 308045511
    (by decide) (by decide) (by decide) tally73
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop74)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop75 : FourthWinFast.pop 4194304 (overlay 310378496 4194304) = 4163960 := by decide +kernel

private theorem tally75 :
    ((range 314572800).filter (fun i => ¬ P (0+i))).card = 312209471 :=
  tally_join P 0 310378496 4194304 310378496 314572800 308045511 4163960 312209471
    (by decide) (by decide) (by decide) tally74
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop75)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop76 : FourthWinFast.pop 4194304 (overlay 314572800 4194304) = 4165684 := by decide +kernel

private theorem tally76 :
    ((range 318767104).filter (fun i => ¬ P (0+i))).card = 316375155 :=
  tally_join P 0 314572800 4194304 314572800 318767104 312209471 4165684 316375155
    (by decide) (by decide) (by decide) tally75
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop76)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop77 : FourthWinFast.pop 4194304 (overlay 318767104 4194304) = 4167195 := by decide +kernel

private theorem tally77 :
    ((range 322961408).filter (fun i => ¬ P (0+i))).card = 320542350 :=
  tally_join P 0 318767104 4194304 318767104 322961408 316375155 4167195 320542350
    (by decide) (by decide) (by decide) tally76
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop77)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop78 : FourthWinFast.pop 4194304 (overlay 322961408 4194304) = 4168328 := by decide +kernel

private theorem tally78 :
    ((range 327155712).filter (fun i => ¬ P (0+i))).card = 324710678 :=
  tally_join P 0 322961408 4194304 322961408 327155712 320542350 4168328 324710678
    (by decide) (by decide) (by decide) tally77
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop78)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop79 : FourthWinFast.pop 4194304 (overlay 327155712 4194304) = 4168865 := by decide +kernel

private theorem tally79 :
    ((range 331350016).filter (fun i => ¬ P (0+i))).card = 328879543 :=
  tally_join P 0 327155712 4194304 327155712 331350016 324710678 4168865 328879543
    (by decide) (by decide) (by decide) tally78
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop79)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop80 : FourthWinFast.pop 4194304 (overlay 331350016 4194304) = 4169636 := by decide +kernel

private theorem tally80 :
    ((range 335544320).filter (fun i => ¬ P (0+i))).card = 333049179 :=
  tally_join P 0 331350016 4194304 331350016 335544320 328879543 4169636 333049179
    (by decide) (by decide) (by decide) tally79
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop80)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop81 : FourthWinFast.pop 4194304 (overlay 335544320 4194304) = 4170361 := by decide +kernel

private theorem tally81 :
    ((range 339738624).filter (fun i => ¬ P (0+i))).card = 337219540 :=
  tally_join P 0 335544320 4194304 335544320 339738624 333049179 4170361 337219540
    (by decide) (by decide) (by decide) tally80
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop81)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop82 : FourthWinFast.pop 4194304 (overlay 339738624 4194304) = 4172588 := by decide +kernel

private theorem tally82 :
    ((range 343932928).filter (fun i => ¬ P (0+i))).card = 341392128 :=
  tally_join P 0 339738624 4194304 339738624 343932928 337219540 4172588 341392128
    (by decide) (by decide) (by decide) tally81
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop82)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop83 : FourthWinFast.pop 4194304 (overlay 343932928 4194304) = 4172326 := by decide +kernel

private theorem tally83 :
    ((range 348127232).filter (fun i => ¬ P (0+i))).card = 345564454 :=
  tally_join P 0 343932928 4194304 343932928 348127232 341392128 4172326 345564454
    (by decide) (by decide) (by decide) tally82
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop83)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop84 : FourthWinFast.pop 4194304 (overlay 348127232 4194304) = 4171598 := by decide +kernel

private theorem tally84 :
    ((range 352321536).filter (fun i => ¬ P (0+i))).card = 349736052 :=
  tally_join P 0 348127232 4194304 348127232 352321536 345564454 4171598 349736052
    (by decide) (by decide) (by decide) tally83
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop84)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop85 : FourthWinFast.pop 4194304 (overlay 352321536 4194304) = 4173580 := by decide +kernel

private theorem tally85 :
    ((range 356515840).filter (fun i => ¬ P (0+i))).card = 353909632 :=
  tally_join P 0 352321536 4194304 352321536 356515840 349736052 4173580 353909632
    (by decide) (by decide) (by decide) tally84
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop85)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop86 : FourthWinFast.pop 4194304 (overlay 356515840 4194304) = 4169290 := by decide +kernel

private theorem tally86 :
    ((range 360710144).filter (fun i => ¬ P (0+i))).card = 358078922 :=
  tally_join P 0 356515840 4194304 356515840 360710144 353909632 4169290 358078922
    (by decide) (by decide) (by decide) tally85
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop86)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop87 : FourthWinFast.pop 4194304 (overlay 360710144 4194304) = 4170940 := by decide +kernel

private theorem tally87 :
    ((range 364904448).filter (fun i => ¬ P (0+i))).card = 362249862 :=
  tally_join P 0 360710144 4194304 360710144 364904448 358078922 4170940 362249862
    (by decide) (by decide) (by decide) tally86
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop87)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop88 : FourthWinFast.pop 4194304 (overlay 364904448 4194304) = 4172264 := by decide +kernel

private theorem tally88 :
    ((range 369098752).filter (fun i => ¬ P (0+i))).card = 366422126 :=
  tally_join P 0 364904448 4194304 364904448 369098752 362249862 4172264 366422126
    (by decide) (by decide) (by decide) tally87
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop88)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop89 : FourthWinFast.pop 4194304 (overlay 369098752 4194304) = 4171899 := by decide +kernel

private theorem tally89 :
    ((range 373293056).filter (fun i => ¬ P (0+i))).card = 370594025 :=
  tally_join P 0 369098752 4194304 369098752 373293056 366422126 4171899 370594025
    (by decide) (by decide) (by decide) tally88
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop89)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop90 : FourthWinFast.pop 4194304 (overlay 373293056 4194304) = 4166366 := by decide +kernel

private theorem tally90 :
    ((range 377487360).filter (fun i => ¬ P (0+i))).card = 374760391 :=
  tally_join P 0 373293056 4194304 373293056 377487360 370594025 4166366 374760391
    (by decide) (by decide) (by decide) tally89
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop90)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop91 : FourthWinFast.pop 4194304 (overlay 377487360 4194304) = 4170053 := by decide +kernel

private theorem tally91 :
    ((range 381681664).filter (fun i => ¬ P (0+i))).card = 378930444 :=
  tally_join P 0 377487360 4194304 377487360 381681664 374760391 4170053 378930444
    (by decide) (by decide) (by decide) tally90
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop91)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop92 : FourthWinFast.pop 4194304 (overlay 381681664 4194304) = 4172138 := by decide +kernel

private theorem tally92 :
    ((range 385875968).filter (fun i => ¬ P (0+i))).card = 383102582 :=
  tally_join P 0 381681664 4194304 381681664 385875968 378930444 4172138 383102582
    (by decide) (by decide) (by decide) tally91
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop92)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop93 : FourthWinFast.pop 4194304 (overlay 385875968 4194304) = 4170871 := by decide +kernel

private theorem tally93 :
    ((range 390070272).filter (fun i => ¬ P (0+i))).card = 387273453 :=
  tally_join P 0 385875968 4194304 385875968 390070272 383102582 4170871 387273453
    (by decide) (by decide) (by decide) tally92
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop93)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop94 : FourthWinFast.pop 4194304 (overlay 390070272 4194304) = 4174028 := by decide +kernel

private theorem tally94 :
    ((range 394264576).filter (fun i => ¬ P (0+i))).card = 391447481 :=
  tally_join P 0 390070272 4194304 390070272 394264576 387273453 4174028 391447481
    (by decide) (by decide) (by decide) tally93
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop94)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop95 : FourthWinFast.pop 4194304 (overlay 394264576 4194304) = 4173103 := by decide +kernel

private theorem tally95 :
    ((range 398458880).filter (fun i => ¬ P (0+i))).card = 395620584 :=
  tally_join P 0 394264576 4194304 394264576 398458880 391447481 4173103 395620584
    (by decide) (by decide) (by decide) tally94
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop95)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop96 : FourthWinFast.pop 4194304 (overlay 398458880 4194304) = 4170819 := by decide +kernel

private theorem tally96 :
    ((range 402653184).filter (fun i => ¬ P (0+i))).card = 399791403 :=
  tally_join P 0 398458880 4194304 398458880 402653184 395620584 4170819 399791403
    (by decide) (by decide) (by decide) tally95
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop96)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop97 : FourthWinFast.pop 4194304 (overlay 402653184 4194304) = 4171262 := by decide +kernel

private theorem tally97 :
    ((range 406847488).filter (fun i => ¬ P (0+i))).card = 403962665 :=
  tally_join P 0 402653184 4194304 402653184 406847488 399791403 4171262 403962665
    (by decide) (by decide) (by decide) tally96
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop97)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop98 : FourthWinFast.pop 4194304 (overlay 406847488 4194304) = 4172411 := by decide +kernel

private theorem tally98 :
    ((range 411041792).filter (fun i => ¬ P (0+i))).card = 408135076 :=
  tally_join P 0 406847488 4194304 406847488 411041792 403962665 4172411 408135076
    (by decide) (by decide) (by decide) tally97
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop98)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop99 : FourthWinFast.pop 4194304 (overlay 411041792 4194304) = 4171589 := by decide +kernel

private theorem tally99 :
    ((range 415236096).filter (fun i => ¬ P (0+i))).card = 412306665 :=
  tally_join P 0 411041792 4194304 411041792 415236096 408135076 4171589 412306665
    (by decide) (by decide) (by decide) tally98
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop99)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop100 : FourthWinFast.pop 4194304 (overlay 415236096 4194304) = 4171074 := by decide +kernel

private theorem tally100 :
    ((range 419430400).filter (fun i => ¬ P (0+i))).card = 416477739 :=
  tally_join P 0 415236096 4194304 415236096 419430400 412306665 4171074 416477739
    (by decide) (by decide) (by decide) tally99
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop100)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop101 : FourthWinFast.pop 4194304 (overlay 419430400 4194304) = 4169403 := by decide +kernel

private theorem tally101 :
    ((range 423624704).filter (fun i => ¬ P (0+i))).card = 420647142 :=
  tally_join P 0 419430400 4194304 419430400 423624704 416477739 4169403 420647142
    (by decide) (by decide) (by decide) tally100
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop101)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop102 : FourthWinFast.pop 4194304 (overlay 423624704 4194304) = 4169582 := by decide +kernel

private theorem tally102 :
    ((range 427819008).filter (fun i => ¬ P (0+i))).card = 424816724 :=
  tally_join P 0 423624704 4194304 423624704 427819008 420647142 4169582 424816724
    (by decide) (by decide) (by decide) tally101
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop102)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop103 : FourthWinFast.pop 4194304 (overlay 427819008 4194304) = 4172752 := by decide +kernel

private theorem tally103 :
    ((range 432013312).filter (fun i => ¬ P (0+i))).card = 428989476 :=
  tally_join P 0 427819008 4194304 427819008 432013312 424816724 4172752 428989476
    (by decide) (by decide) (by decide) tally102
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop103)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop104 : FourthWinFast.pop 4194304 (overlay 432013312 4194304) = 4172883 := by decide +kernel

private theorem tally104 :
    ((range 436207616).filter (fun i => ¬ P (0+i))).card = 433162359 :=
  tally_join P 0 432013312 4194304 432013312 436207616 428989476 4172883 433162359
    (by decide) (by decide) (by decide) tally103
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop104)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop105 : FourthWinFast.pop 4194304 (overlay 436207616 4194304) = 4167147 := by decide +kernel

private theorem tally105 :
    ((range 440401920).filter (fun i => ¬ P (0+i))).card = 437329506 :=
  tally_join P 0 436207616 4194304 436207616 440401920 433162359 4167147 437329506
    (by decide) (by decide) (by decide) tally104
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop105)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop106 : FourthWinFast.pop 4194304 (overlay 440401920 4194304) = 4164795 := by decide +kernel

private theorem tally106 :
    ((range 444596224).filter (fun i => ¬ P (0+i))).card = 441494301 :=
  tally_join P 0 440401920 4194304 440401920 444596224 437329506 4164795 441494301
    (by decide) (by decide) (by decide) tally105
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop106)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop107 : FourthWinFast.pop 4194304 (overlay 444596224 4194304) = 4167909 := by decide +kernel

private theorem tally107 :
    ((range 448790528).filter (fun i => ¬ P (0+i))).card = 445662210 :=
  tally_join P 0 444596224 4194304 444596224 448790528 441494301 4167909 445662210
    (by decide) (by decide) (by decide) tally106
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop107)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop108 : FourthWinFast.pop 4194304 (overlay 448790528 4194304) = 4168920 := by decide +kernel

private theorem tally108 :
    ((range 452984832).filter (fun i => ¬ P (0+i))).card = 449831130 :=
  tally_join P 0 448790528 4194304 448790528 452984832 445662210 4168920 449831130
    (by decide) (by decide) (by decide) tally107
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop108)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop109 : FourthWinFast.pop 4194304 (overlay 452984832 4194304) = 4169399 := by decide +kernel

private theorem tally109 :
    ((range 457179136).filter (fun i => ¬ P (0+i))).card = 454000529 :=
  tally_join P 0 452984832 4194304 452984832 457179136 449831130 4169399 454000529
    (by decide) (by decide) (by decide) tally108
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop109)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop110 : FourthWinFast.pop 4194304 (overlay 457179136 4194304) = 4170638 := by decide +kernel

private theorem tally110 :
    ((range 461373440).filter (fun i => ¬ P (0+i))).card = 458171167 :=
  tally_join P 0 457179136 4194304 457179136 461373440 454000529 4170638 458171167
    (by decide) (by decide) (by decide) tally109
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop110)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop111 : FourthWinFast.pop 4194304 (overlay 461373440 4194304) = 4163421 := by decide +kernel

private theorem tally111 :
    ((range 465567744).filter (fun i => ¬ P (0+i))).card = 462334588 :=
  tally_join P 0 461373440 4194304 461373440 465567744 458171167 4163421 462334588
    (by decide) (by decide) (by decide) tally110
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop111)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop112 : FourthWinFast.pop 4194304 (overlay 465567744 4194304) = 4166952 := by decide +kernel

private theorem tally112 :
    ((range 469762048).filter (fun i => ¬ P (0+i))).card = 466501540 :=
  tally_join P 0 465567744 4194304 465567744 469762048 462334588 4166952 466501540
    (by decide) (by decide) (by decide) tally111
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop112)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop113 : FourthWinFast.pop 4194304 (overlay 469762048 4194304) = 4170867 := by decide +kernel

private theorem tally113 :
    ((range 473956352).filter (fun i => ¬ P (0+i))).card = 470672407 :=
  tally_join P 0 469762048 4194304 469762048 473956352 466501540 4170867 470672407
    (by decide) (by decide) (by decide) tally112
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop113)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop114 : FourthWinFast.pop 4194304 (overlay 473956352 4194304) = 4170881 := by decide +kernel

private theorem tally114 :
    ((range 478150656).filter (fun i => ¬ P (0+i))).card = 474843288 :=
  tally_join P 0 473956352 4194304 473956352 478150656 470672407 4170881 474843288
    (by decide) (by decide) (by decide) tally113
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop114)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop115 : FourthWinFast.pop 4194304 (overlay 478150656 4194304) = 4171028 := by decide +kernel

private theorem tally115 :
    ((range 482344960).filter (fun i => ¬ P (0+i))).card = 479014316 :=
  tally_join P 0 478150656 4194304 478150656 482344960 474843288 4171028 479014316
    (by decide) (by decide) (by decide) tally114
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop115)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop116 : FourthWinFast.pop 4194304 (overlay 482344960 4194304) = 4173002 := by decide +kernel

private theorem tally116 :
    ((range 486539264).filter (fun i => ¬ P (0+i))).card = 483187318 :=
  tally_join P 0 482344960 4194304 482344960 486539264 479014316 4173002 483187318
    (by decide) (by decide) (by decide) tally115
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop116)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop117 : FourthWinFast.pop 4194304 (overlay 486539264 4194304) = 4172585 := by decide +kernel

private theorem tally117 :
    ((range 490733568).filter (fun i => ¬ P (0+i))).card = 487359903 :=
  tally_join P 0 486539264 4194304 486539264 490733568 483187318 4172585 487359903
    (by decide) (by decide) (by decide) tally116
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop117)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop118 : FourthWinFast.pop 4194304 (overlay 490733568 4194304) = 4173537 := by decide +kernel

private theorem tally118 :
    ((range 494927872).filter (fun i => ¬ P (0+i))).card = 491533440 :=
  tally_join P 0 490733568 4194304 490733568 494927872 487359903 4173537 491533440
    (by decide) (by decide) (by decide) tally117
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop118)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop119 : FourthWinFast.pop 4194304 (overlay 494927872 4194304) = 4169550 := by decide +kernel

private theorem tally119 :
    ((range 499122176).filter (fun i => ¬ P (0+i))).card = 495702990 :=
  tally_join P 0 494927872 4194304 494927872 499122176 491533440 4169550 495702990
    (by decide) (by decide) (by decide) tally118
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop119)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop120 : FourthWinFast.pop 4194304 (overlay 499122176 4194304) = 4169090 := by decide +kernel

private theorem tally120 :
    ((range 503316480).filter (fun i => ¬ P (0+i))).card = 499872080 :=
  tally_join P 0 499122176 4194304 499122176 503316480 495702990 4169090 499872080
    (by decide) (by decide) (by decide) tally119
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop120)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop121 : FourthWinFast.pop 4194304 (overlay 503316480 4194304) = 4169326 := by decide +kernel

private theorem tally121 :
    ((range 507510784).filter (fun i => ¬ P (0+i))).card = 504041406 :=
  tally_join P 0 503316480 4194304 503316480 507510784 499872080 4169326 504041406
    (by decide) (by decide) (by decide) tally120
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop121)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop122 : FourthWinFast.pop 4194304 (overlay 507510784 4194304) = 4172606 := by decide +kernel

private theorem tally122 :
    ((range 511705088).filter (fun i => ¬ P (0+i))).card = 508214012 :=
  tally_join P 0 507510784 4194304 507510784 511705088 504041406 4172606 508214012
    (by decide) (by decide) (by decide) tally121
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop122)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop123 : FourthWinFast.pop 4194304 (overlay 511705088 4194304) = 4170942 := by decide +kernel

private theorem tally123 :
    ((range 515899392).filter (fun i => ¬ P (0+i))).card = 512384954 :=
  tally_join P 0 511705088 4194304 511705088 515899392 508214012 4170942 512384954
    (by decide) (by decide) (by decide) tally122
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop123)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop124 : FourthWinFast.pop 4194304 (overlay 515899392 4194304) = 4167749 := by decide +kernel

private theorem tally124 :
    ((range 520093696).filter (fun i => ¬ P (0+i))).card = 516552703 :=
  tally_join P 0 515899392 4194304 515899392 520093696 512384954 4167749 516552703
    (by decide) (by decide) (by decide) tally123
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop124)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop125 : FourthWinFast.pop 4194304 (overlay 520093696 4194304) = 4170328 := by decide +kernel

private theorem tally125 :
    ((range 524288000).filter (fun i => ¬ P (0+i))).card = 520723031 :=
  tally_join P 0 520093696 4194304 520093696 524288000 516552703 4170328 520723031
    (by decide) (by decide) (by decide) tally124
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop125)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop126 : FourthWinFast.pop 4194304 (overlay 524288000 4194304) = 4170910 := by decide +kernel

private theorem tally126 :
    ((range 528482304).filter (fun i => ¬ P (0+i))).card = 524893941 :=
  tally_join P 0 524288000 4194304 524288000 528482304 520723031 4170910 524893941
    (by decide) (by decide) (by decide) tally125
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop126)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop127 : FourthWinFast.pop 4194304 (overlay 528482304 4194304) = 4171898 := by decide +kernel

private theorem tally127 :
    ((range 532676608).filter (fun i => ¬ P (0+i))).card = 529065839 :=
  tally_join P 0 528482304 4194304 528482304 532676608 524893941 4171898 529065839
    (by decide) (by decide) (by decide) tally126
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop127)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop128 : FourthWinFast.pop 4194304 (overlay 532676608 4194304) = 4172088 := by decide +kernel

private theorem tally128 :
    ((range 536870912).filter (fun i => ¬ P (0+i))).card = 533237927 :=
  tally_join P 0 532676608 4194304 532676608 536870912 529065839 4172088 533237927
    (by decide) (by decide) (by decide) tally127
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop128)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop129 : FourthWinFast.pop 4194304 (overlay 536870912 4194304) = 4167517 := by decide +kernel

private theorem tally129 :
    ((range 541065216).filter (fun i => ¬ P (0+i))).card = 537405444 :=
  tally_join P 0 536870912 4194304 536870912 541065216 533237927 4167517 537405444
    (by decide) (by decide) (by decide) tally128
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop129)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop130 : FourthWinFast.pop 4194304 (overlay 541065216 4194304) = 4166235 := by decide +kernel

private theorem tally130 :
    ((range 545259520).filter (fun i => ¬ P (0+i))).card = 541571679 :=
  tally_join P 0 541065216 4194304 541065216 545259520 537405444 4166235 541571679
    (by decide) (by decide) (by decide) tally129
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop130)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop131 : FourthWinFast.pop 4194304 (overlay 545259520 4194304) = 4165217 := by decide +kernel

private theorem tally131 :
    ((range 549453824).filter (fun i => ¬ P (0+i))).card = 545736896 :=
  tally_join P 0 545259520 4194304 545259520 549453824 541571679 4165217 545736896
    (by decide) (by decide) (by decide) tally130
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop131)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop132 : FourthWinFast.pop 4194304 (overlay 549453824 4194304) = 4168824 := by decide +kernel

private theorem tally132 :
    ((range 553648128).filter (fun i => ¬ P (0+i))).card = 549905720 :=
  tally_join P 0 549453824 4194304 549453824 553648128 545736896 4168824 549905720
    (by decide) (by decide) (by decide) tally131
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop132)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop133 : FourthWinFast.pop 4194304 (overlay 553648128 4194304) = 4167815 := by decide +kernel

private theorem tally133 :
    ((range 557842432).filter (fun i => ¬ P (0+i))).card = 554073535 :=
  tally_join P 0 553648128 4194304 553648128 557842432 549905720 4167815 554073535
    (by decide) (by decide) (by decide) tally132
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop133)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop134 : FourthWinFast.pop 4194304 (overlay 557842432 4194304) = 4170603 := by decide +kernel

private theorem tally134 :
    ((range 562036736).filter (fun i => ¬ P (0+i))).card = 558244138 :=
  tally_join P 0 557842432 4194304 557842432 562036736 554073535 4170603 558244138
    (by decide) (by decide) (by decide) tally133
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop134)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop135 : FourthWinFast.pop 4194304 (overlay 562036736 4194304) = 4168464 := by decide +kernel

private theorem tally135 :
    ((range 566231040).filter (fun i => ¬ P (0+i))).card = 562412602 :=
  tally_join P 0 562036736 4194304 562036736 566231040 558244138 4168464 562412602
    (by decide) (by decide) (by decide) tally134
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop135)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop136 : FourthWinFast.pop 4194304 (overlay 566231040 4194304) = 4165969 := by decide +kernel

private theorem tally136 :
    ((range 570425344).filter (fun i => ¬ P (0+i))).card = 566578571 :=
  tally_join P 0 566231040 4194304 566231040 570425344 562412602 4165969 566578571
    (by decide) (by decide) (by decide) tally135
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop136)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop137 : FourthWinFast.pop 4194304 (overlay 570425344 4194304) = 4167925 := by decide +kernel

private theorem tally137 :
    ((range 574619648).filter (fun i => ¬ P (0+i))).card = 570746496 :=
  tally_join P 0 570425344 4194304 570425344 574619648 566578571 4167925 570746496
    (by decide) (by decide) (by decide) tally136
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop137)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop138 : FourthWinFast.pop 4194304 (overlay 574619648 4194304) = 4169738 := by decide +kernel

private theorem tally138 :
    ((range 578813952).filter (fun i => ¬ P (0+i))).card = 574916234 :=
  tally_join P 0 574619648 4194304 574619648 578813952 570746496 4169738 574916234
    (by decide) (by decide) (by decide) tally137
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop138)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop139 : FourthWinFast.pop 4194304 (overlay 578813952 4194304) = 4170238 := by decide +kernel

private theorem tally139 :
    ((range 583008256).filter (fun i => ¬ P (0+i))).card = 579086472 :=
  tally_join P 0 578813952 4194304 578813952 583008256 574916234 4170238 579086472
    (by decide) (by decide) (by decide) tally138
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop139)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop140 : FourthWinFast.pop 4194304 (overlay 583008256 4194304) = 4170987 := by decide +kernel

private theorem tally140 :
    ((range 587202560).filter (fun i => ¬ P (0+i))).card = 583257459 :=
  tally_join P 0 583008256 4194304 583008256 587202560 579086472 4170987 583257459
    (by decide) (by decide) (by decide) tally139
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop140)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop141 : FourthWinFast.pop 4194304 (overlay 587202560 4194304) = 4165918 := by decide +kernel

private theorem tally141 :
    ((range 591396864).filter (fun i => ¬ P (0+i))).card = 587423377 :=
  tally_join P 0 587202560 4194304 587202560 591396864 583257459 4165918 587423377
    (by decide) (by decide) (by decide) tally140
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop141)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop142 : FourthWinFast.pop 4194304 (overlay 591396864 4194304) = 4166329 := by decide +kernel

private theorem tally142 :
    ((range 595591168).filter (fun i => ¬ P (0+i))).card = 591589706 :=
  tally_join P 0 591396864 4194304 591396864 595591168 587423377 4166329 591589706
    (by decide) (by decide) (by decide) tally141
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop142)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop143 : FourthWinFast.pop 4194304 (overlay 595591168 4194304) = 4169389 := by decide +kernel

private theorem tally143 :
    ((range 599785472).filter (fun i => ¬ P (0+i))).card = 595759095 :=
  tally_join P 0 595591168 4194304 595591168 599785472 591589706 4169389 595759095
    (by decide) (by decide) (by decide) tally142
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop143)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop144 : FourthWinFast.pop 4194304 (overlay 599785472 4194304) = 4169678 := by decide +kernel

private theorem tally144 :
    ((range 603979776).filter (fun i => ¬ P (0+i))).card = 599928773 :=
  tally_join P 0 599785472 4194304 599785472 603979776 595759095 4169678 599928773
    (by decide) (by decide) (by decide) tally143
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop144)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop145 : FourthWinFast.pop 4194304 (overlay 603979776 4194304) = 4163131 := by decide +kernel

private theorem tally145 :
    ((range 608174080).filter (fun i => ¬ P (0+i))).card = 604091904 :=
  tally_join P 0 603979776 4194304 603979776 608174080 599928773 4163131 604091904
    (by decide) (by decide) (by decide) tally144
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop145)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop146 : FourthWinFast.pop 4194304 (overlay 608174080 4194304) = 4164245 := by decide +kernel

private theorem tally146 :
    ((range 612368384).filter (fun i => ¬ P (0+i))).card = 608256149 :=
  tally_join P 0 608174080 4194304 608174080 612368384 604091904 4164245 608256149
    (by decide) (by decide) (by decide) tally145
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop146)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop147 : FourthWinFast.pop 4194304 (overlay 612368384 4194304) = 4163477 := by decide +kernel

private theorem tally147 :
    ((range 616562688).filter (fun i => ¬ P (0+i))).card = 612419626 :=
  tally_join P 0 612368384 4194304 612368384 616562688 608256149 4163477 612419626
    (by decide) (by decide) (by decide) tally146
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop147)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop148 : FourthWinFast.pop 4194304 (overlay 616562688 4194304) = 4164745 := by decide +kernel

private theorem tally148 :
    ((range 620756992).filter (fun i => ¬ P (0+i))).card = 616584371 :=
  tally_join P 0 616562688 4194304 616562688 620756992 612419626 4164745 616584371
    (by decide) (by decide) (by decide) tally147
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop148)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop149 : FourthWinFast.pop 4194304 (overlay 620756992 4194304) = 4167705 := by decide +kernel

private theorem tally149 :
    ((range 624951296).filter (fun i => ¬ P (0+i))).card = 620752076 :=
  tally_join P 0 620756992 4194304 620756992 624951296 616584371 4167705 620752076
    (by decide) (by decide) (by decide) tally148
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop149)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop150 : FourthWinFast.pop 4194304 (overlay 624951296 4194304) = 4166501 := by decide +kernel

private theorem tally150 :
    ((range 629145600).filter (fun i => ¬ P (0+i))).card = 624918577 :=
  tally_join P 0 624951296 4194304 624951296 629145600 620752076 4166501 624918577
    (by decide) (by decide) (by decide) tally149
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop150)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop151 : FourthWinFast.pop 4194304 (overlay 629145600 4194304) = 4166909 := by decide +kernel

private theorem tally151 :
    ((range 633339904).filter (fun i => ¬ P (0+i))).card = 629085486 :=
  tally_join P 0 629145600 4194304 629145600 633339904 624918577 4166909 629085486
    (by decide) (by decide) (by decide) tally150
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop151)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop152 : FourthWinFast.pop 4194304 (overlay 633339904 4194304) = 4169002 := by decide +kernel

private theorem tally152 :
    ((range 637534208).filter (fun i => ¬ P (0+i))).card = 633254488 :=
  tally_join P 0 633339904 4194304 633339904 637534208 629085486 4169002 633254488
    (by decide) (by decide) (by decide) tally151
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop152)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop153 : FourthWinFast.pop 4194304 (overlay 637534208 4194304) = 4169601 := by decide +kernel

private theorem tally153 :
    ((range 641728512).filter (fun i => ¬ P (0+i))).card = 637424089 :=
  tally_join P 0 637534208 4194304 637534208 641728512 633254488 4169601 637424089
    (by decide) (by decide) (by decide) tally152
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop153)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop154 : FourthWinFast.pop 4194304 (overlay 641728512 4194304) = 4169881 := by decide +kernel

private theorem tally154 :
    ((range 645922816).filter (fun i => ¬ P (0+i))).card = 641593970 :=
  tally_join P 0 641728512 4194304 641728512 645922816 637424089 4169881 641593970
    (by decide) (by decide) (by decide) tally153
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop154)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop155 : FourthWinFast.pop 4194304 (overlay 645922816 4194304) = 4171773 := by decide +kernel

private theorem tally155 :
    ((range 650117120).filter (fun i => ¬ P (0+i))).card = 645765743 :=
  tally_join P 0 645922816 4194304 645922816 650117120 641593970 4171773 645765743
    (by decide) (by decide) (by decide) tally154
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop155)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop156 : FourthWinFast.pop 4194304 (overlay 650117120 4194304) = 4170479 := by decide +kernel

private theorem tally156 :
    ((range 654311424).filter (fun i => ¬ P (0+i))).card = 649936222 :=
  tally_join P 0 650117120 4194304 650117120 654311424 645765743 4170479 649936222
    (by decide) (by decide) (by decide) tally155
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop156)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop157 : FourthWinFast.pop 4194304 (overlay 654311424 4194304) = 4171953 := by decide +kernel

private theorem tally157 :
    ((range 658505728).filter (fun i => ¬ P (0+i))).card = 654108175 :=
  tally_join P 0 654311424 4194304 654311424 658505728 649936222 4171953 654108175
    (by decide) (by decide) (by decide) tally156
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop157)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop158 : FourthWinFast.pop 4194304 (overlay 658505728 4194304) = 4168160 := by decide +kernel

private theorem tally158 :
    ((range 662700032).filter (fun i => ¬ P (0+i))).card = 658276335 :=
  tally_join P 0 658505728 4194304 658505728 662700032 654108175 4168160 658276335
    (by decide) (by decide) (by decide) tally157
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop158)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop159 : FourthWinFast.pop 4194304 (overlay 662700032 4194304) = 4167695 := by decide +kernel

private theorem tally159 :
    ((range 666894336).filter (fun i => ¬ P (0+i))).card = 662444030 :=
  tally_join P 0 662700032 4194304 662700032 666894336 658276335 4167695 662444030
    (by decide) (by decide) (by decide) tally158
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop159)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop160 : FourthWinFast.pop 4194304 (overlay 666894336 4194304) = 4169979 := by decide +kernel

private theorem tally160 :
    ((range 671088640).filter (fun i => ¬ P (0+i))).card = 666614009 :=
  tally_join P 0 666894336 4194304 666894336 671088640 662444030 4169979 666614009
    (by decide) (by decide) (by decide) tally159
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop160)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop161 : FourthWinFast.pop 4194304 (overlay 671088640 4194304) = 4169680 := by decide +kernel

private theorem tally161 :
    ((range 675282944).filter (fun i => ¬ P (0+i))).card = 670783689 :=
  tally_join P 0 671088640 4194304 671088640 675282944 666614009 4169680 670783689
    (by decide) (by decide) (by decide) tally160
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop161)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop162 : FourthWinFast.pop 4194304 (overlay 675282944 4194304) = 4170535 := by decide +kernel

private theorem tally162 :
    ((range 679477248).filter (fun i => ¬ P (0+i))).card = 674954224 :=
  tally_join P 0 675282944 4194304 675282944 679477248 670783689 4170535 674954224
    (by decide) (by decide) (by decide) tally161
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop162)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop163 : FourthWinFast.pop 4194304 (overlay 679477248 4194304) = 4169855 := by decide +kernel

private theorem tally163 :
    ((range 683671552).filter (fun i => ¬ P (0+i))).card = 679124079 :=
  tally_join P 0 679477248 4194304 679477248 683671552 674954224 4169855 679124079
    (by decide) (by decide) (by decide) tally162
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop163)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop164 : FourthWinFast.pop 4194304 (overlay 683671552 4194304) = 4169348 := by decide +kernel

private theorem tally164 :
    ((range 687865856).filter (fun i => ¬ P (0+i))).card = 683293427 :=
  tally_join P 0 683671552 4194304 683671552 687865856 679124079 4169348 683293427
    (by decide) (by decide) (by decide) tally163
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop164)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop165 : FourthWinFast.pop 4194304 (overlay 687865856 4194304) = 4172649 := by decide +kernel

private theorem tally165 :
    ((range 692060160).filter (fun i => ¬ P (0+i))).card = 687466076 :=
  tally_join P 0 687865856 4194304 687865856 692060160 683293427 4172649 687466076
    (by decide) (by decide) (by decide) tally164
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop165)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop166 : FourthWinFast.pop 4194304 (overlay 692060160 4194304) = 4172640 := by decide +kernel

private theorem tally166 :
    ((range 696254464).filter (fun i => ¬ P (0+i))).card = 691638716 :=
  tally_join P 0 692060160 4194304 692060160 696254464 687466076 4172640 691638716
    (by decide) (by decide) (by decide) tally165
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop166)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop167 : FourthWinFast.pop 4194304 (overlay 696254464 4194304) = 4171426 := by decide +kernel

private theorem tally167 :
    ((range 700448768).filter (fun i => ¬ P (0+i))).card = 695810142 :=
  tally_join P 0 696254464 4194304 696254464 700448768 691638716 4171426 695810142
    (by decide) (by decide) (by decide) tally166
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop167)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop168 : FourthWinFast.pop 4194304 (overlay 700448768 4194304) = 4169467 := by decide +kernel

private theorem tally168 :
    ((range 704643072).filter (fun i => ¬ P (0+i))).card = 699979609 :=
  tally_join P 0 700448768 4194304 700448768 704643072 695810142 4169467 699979609
    (by decide) (by decide) (by decide) tally167
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop168)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop169 : FourthWinFast.pop 4194304 (overlay 704643072 4194304) = 4168205 := by decide +kernel

private theorem tally169 :
    ((range 708837376).filter (fun i => ¬ P (0+i))).card = 704147814 :=
  tally_join P 0 704643072 4194304 704643072 708837376 699979609 4168205 704147814
    (by decide) (by decide) (by decide) tally168
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop169)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop170 : FourthWinFast.pop 4194304 (overlay 708837376 4194304) = 4168001 := by decide +kernel

private theorem tally170 :
    ((range 713031680).filter (fun i => ¬ P (0+i))).card = 708315815 :=
  tally_join P 0 708837376 4194304 708837376 713031680 704147814 4168001 708315815
    (by decide) (by decide) (by decide) tally169
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop170)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop171 : FourthWinFast.pop 4194304 (overlay 713031680 4194304) = 4165324 := by decide +kernel

private theorem tally171 :
    ((range 717225984).filter (fun i => ¬ P (0+i))).card = 712481139 :=
  tally_join P 0 713031680 4194304 713031680 717225984 708315815 4165324 712481139
    (by decide) (by decide) (by decide) tally170
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop171)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop172 : FourthWinFast.pop 4194304 (overlay 717225984 4194304) = 4167349 := by decide +kernel

private theorem tally172 :
    ((range 721420288).filter (fun i => ¬ P (0+i))).card = 716648488 :=
  tally_join P 0 717225984 4194304 717225984 721420288 712481139 4167349 716648488
    (by decide) (by decide) (by decide) tally171
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop172)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop173 : FourthWinFast.pop 4194304 (overlay 721420288 4194304) = 4169173 := by decide +kernel

private theorem tally173 :
    ((range 725614592).filter (fun i => ¬ P (0+i))).card = 720817661 :=
  tally_join P 0 721420288 4194304 721420288 725614592 716648488 4169173 720817661
    (by decide) (by decide) (by decide) tally172
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop173)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop174 : FourthWinFast.pop 4194304 (overlay 725614592 4194304) = 4168672 := by decide +kernel

private theorem tally174 :
    ((range 729808896).filter (fun i => ¬ P (0+i))).card = 724986333 :=
  tally_join P 0 725614592 4194304 725614592 729808896 720817661 4168672 724986333
    (by decide) (by decide) (by decide) tally173
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop174)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop175 : FourthWinFast.pop 4194304 (overlay 729808896 4194304) = 4163323 := by decide +kernel

private theorem tally175 :
    ((range 734003200).filter (fun i => ¬ P (0+i))).card = 729149656 :=
  tally_join P 0 729808896 4194304 729808896 734003200 724986333 4163323 729149656
    (by decide) (by decide) (by decide) tally174
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop175)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop176 : FourthWinFast.pop 4194304 (overlay 734003200 4194304) = 4164473 := by decide +kernel

private theorem tally176 :
    ((range 738197504).filter (fun i => ¬ P (0+i))).card = 733314129 :=
  tally_join P 0 734003200 4194304 734003200 738197504 729149656 4164473 733314129
    (by decide) (by decide) (by decide) tally175
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop176)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop177 : FourthWinFast.pop 4194304 (overlay 738197504 4194304) = 4168818 := by decide +kernel

private theorem tally177 :
    ((range 742391808).filter (fun i => ¬ P (0+i))).card = 737482947 :=
  tally_join P 0 738197504 4194304 738197504 742391808 733314129 4168818 737482947
    (by decide) (by decide) (by decide) tally176
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop177)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop178 : FourthWinFast.pop 4194304 (overlay 742391808 4194304) = 4168479 := by decide +kernel

private theorem tally178 :
    ((range 746586112).filter (fun i => ¬ P (0+i))).card = 741651426 :=
  tally_join P 0 742391808 4194304 742391808 746586112 737482947 4168479 741651426
    (by decide) (by decide) (by decide) tally177
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop178)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop179 : FourthWinFast.pop 4194304 (overlay 746586112 4194304) = 4169140 := by decide +kernel

private theorem tally179 :
    ((range 750780416).filter (fun i => ¬ P (0+i))).card = 745820566 :=
  tally_join P 0 746586112 4194304 746586112 750780416 741651426 4169140 745820566
    (by decide) (by decide) (by decide) tally178
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop179)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop180 : FourthWinFast.pop 4194304 (overlay 750780416 4194304) = 4169856 := by decide +kernel

private theorem tally180 :
    ((range 754974720).filter (fun i => ¬ P (0+i))).card = 749990422 :=
  tally_join P 0 750780416 4194304 750780416 754974720 745820566 4169856 749990422
    (by decide) (by decide) (by decide) tally179
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop180)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop181 : FourthWinFast.pop 4194304 (overlay 754974720 4194304) = 4165338 := by decide +kernel

private theorem tally181 :
    ((range 759169024).filter (fun i => ¬ P (0+i))).card = 754155760 :=
  tally_join P 0 754974720 4194304 754974720 759169024 749990422 4165338 754155760
    (by decide) (by decide) (by decide) tally180
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop181)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop182 : FourthWinFast.pop 4194304 (overlay 759169024 4194304) = 4166967 := by decide +kernel

private theorem tally182 :
    ((range 763363328).filter (fun i => ¬ P (0+i))).card = 758322727 :=
  tally_join P 0 759169024 4194304 759169024 763363328 754155760 4166967 758322727
    (by decide) (by decide) (by decide) tally181
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop182)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop183 : FourthWinFast.pop 4194304 (overlay 763363328 4194304) = 4168479 := by decide +kernel

private theorem tally183 :
    ((range 767557632).filter (fun i => ¬ P (0+i))).card = 762491206 :=
  tally_join P 0 763363328 4194304 763363328 767557632 758322727 4168479 762491206
    (by decide) (by decide) (by decide) tally182
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop183)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop184 : FourthWinFast.pop 4194304 (overlay 767557632 4194304) = 4168677 := by decide +kernel

private theorem tally184 :
    ((range 771751936).filter (fun i => ¬ P (0+i))).card = 766659883 :=
  tally_join P 0 767557632 4194304 767557632 771751936 762491206 4168677 766659883
    (by decide) (by decide) (by decide) tally183
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop184)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop185 : FourthWinFast.pop 4194304 (overlay 771751936 4194304) = 4167581 := by decide +kernel

private theorem tally185 :
    ((range 775946240).filter (fun i => ¬ P (0+i))).card = 770827464 :=
  tally_join P 0 771751936 4194304 771751936 775946240 766659883 4167581 770827464
    (by decide) (by decide) (by decide) tally184
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop185)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop186 : FourthWinFast.pop 4194304 (overlay 775946240 4194304) = 4169671 := by decide +kernel

private theorem tally186 :
    ((range 780140544).filter (fun i => ¬ P (0+i))).card = 774997135 :=
  tally_join P 0 775946240 4194304 775946240 780140544 770827464 4169671 774997135
    (by decide) (by decide) (by decide) tally185
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop186)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop187 : FourthWinFast.pop 4194304 (overlay 780140544 4194304) = 4170250 := by decide +kernel

private theorem tally187 :
    ((range 784334848).filter (fun i => ¬ P (0+i))).card = 779167385 :=
  tally_join P 0 780140544 4194304 780140544 784334848 774997135 4170250 779167385
    (by decide) (by decide) (by decide) tally186
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop187)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop188 : FourthWinFast.pop 4194304 (overlay 784334848 4194304) = 4166156 := by decide +kernel

private theorem tally188 :
    ((range 788529152).filter (fun i => ¬ P (0+i))).card = 783333541 :=
  tally_join P 0 784334848 4194304 784334848 788529152 779167385 4166156 783333541
    (by decide) (by decide) (by decide) tally187
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop188)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop189 : FourthWinFast.pop 4194304 (overlay 788529152 4194304) = 4167259 := by decide +kernel

private theorem tally189 :
    ((range 792723456).filter (fun i => ¬ P (0+i))).card = 787500800 :=
  tally_join P 0 788529152 4194304 788529152 792723456 783333541 4167259 787500800
    (by decide) (by decide) (by decide) tally188
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop189)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop190 : FourthWinFast.pop 4194304 (overlay 792723456 4194304) = 4164402 := by decide +kernel

private theorem tally190 :
    ((range 796917760).filter (fun i => ¬ P (0+i))).card = 791665202 :=
  tally_join P 0 792723456 4194304 792723456 796917760 787500800 4164402 791665202
    (by decide) (by decide) (by decide) tally189
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop190)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop191 : FourthWinFast.pop 4194304 (overlay 796917760 4194304) = 4163049 := by decide +kernel

private theorem tally191 :
    ((range 801112064).filter (fun i => ¬ P (0+i))).card = 795828251 :=
  tally_join P 0 796917760 4194304 796917760 801112064 791665202 4163049 795828251
    (by decide) (by decide) (by decide) tally190
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop191)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop192 : FourthWinFast.pop 4194304 (overlay 801112064 4194304) = 4166009 := by decide +kernel

private theorem tally192 :
    ((range 805306368).filter (fun i => ¬ P (0+i))).card = 799994260 :=
  tally_join P 0 801112064 4194304 801112064 805306368 795828251 4166009 799994260
    (by decide) (by decide) (by decide) tally191
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop192)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop193 : FourthWinFast.pop 4194304 (overlay 805306368 4194304) = 4165876 := by decide +kernel

private theorem tally193 :
    ((range 809500672).filter (fun i => ¬ P (0+i))).card = 804160136 :=
  tally_join P 0 805306368 4194304 805306368 809500672 799994260 4165876 804160136
    (by decide) (by decide) (by decide) tally192
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop193)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop194 : FourthWinFast.pop 4194304 (overlay 809500672 4194304) = 4166277 := by decide +kernel

private theorem tally194 :
    ((range 813694976).filter (fun i => ¬ P (0+i))).card = 808326413 :=
  tally_join P 0 809500672 4194304 809500672 813694976 804160136 4166277 808326413
    (by decide) (by decide) (by decide) tally193
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop194)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop195 : FourthWinFast.pop 4194304 (overlay 813694976 4194304) = 4169442 := by decide +kernel

private theorem tally195 :
    ((range 817889280).filter (fun i => ¬ P (0+i))).card = 812495855 :=
  tally_join P 0 813694976 4194304 813694976 817889280 808326413 4169442 812495855
    (by decide) (by decide) (by decide) tally194
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop195)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop196 : FourthWinFast.pop 4194304 (overlay 817889280 4194304) = 4168364 := by decide +kernel

private theorem tally196 :
    ((range 822083584).filter (fun i => ¬ P (0+i))).card = 816664219 :=
  tally_join P 0 817889280 4194304 817889280 822083584 812495855 4168364 816664219
    (by decide) (by decide) (by decide) tally195
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop196)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop197 : FourthWinFast.pop 4194304 (overlay 822083584 4194304) = 4167889 := by decide +kernel

private theorem tally197 :
    ((range 826277888).filter (fun i => ¬ P (0+i))).card = 820832108 :=
  tally_join P 0 822083584 4194304 822083584 826277888 816664219 4167889 820832108
    (by decide) (by decide) (by decide) tally196
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop197)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop198 : FourthWinFast.pop 4194304 (overlay 826277888 4194304) = 4170791 := by decide +kernel

private theorem tally198 :
    ((range 830472192).filter (fun i => ¬ P (0+i))).card = 825002899 :=
  tally_join P 0 826277888 4194304 826277888 830472192 820832108 4170791 825002899
    (by decide) (by decide) (by decide) tally197
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop198)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop199 : FourthWinFast.pop 4194304 (overlay 830472192 4194304) = 4170893 := by decide +kernel

private theorem tally199 :
    ((range 834666496).filter (fun i => ¬ P (0+i))).card = 829173792 :=
  tally_join P 0 830472192 4194304 830472192 834666496 825002899 4170893 829173792
    (by decide) (by decide) (by decide) tally198
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop199)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop200 : FourthWinFast.pop 4194304 (overlay 834666496 4194304) = 4171106 := by decide +kernel

private theorem tally200 :
    ((range 838860800).filter (fun i => ¬ P (0+i))).card = 833344898 :=
  tally_join P 0 834666496 4194304 834666496 838860800 829173792 4171106 833344898
    (by decide) (by decide) (by decide) tally199
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop200)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop201 : FourthWinFast.pop 4194304 (overlay 838860800 4194304) = 4173478 := by decide +kernel

private theorem tally201 :
    ((range 843055104).filter (fun i => ¬ P (0+i))).card = 837518376 :=
  tally_join P 0 838860800 4194304 838860800 843055104 833344898 4173478 837518376
    (by decide) (by decide) (by decide) tally200
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop201)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop202 : FourthWinFast.pop 4194304 (overlay 843055104 4194304) = 4171418 := by decide +kernel

private theorem tally202 :
    ((range 847249408).filter (fun i => ¬ P (0+i))).card = 841689794 :=
  tally_join P 0 843055104 4194304 843055104 847249408 837518376 4171418 841689794
    (by decide) (by decide) (by decide) tally201
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop202)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop203 : FourthWinFast.pop 4194304 (overlay 847249408 4194304) = 4170465 := by decide +kernel

private theorem tally203 :
    ((range 851443712).filter (fun i => ¬ P (0+i))).card = 845860259 :=
  tally_join P 0 847249408 4194304 847249408 851443712 841689794 4170465 845860259
    (by decide) (by decide) (by decide) tally202
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop203)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop204 : FourthWinFast.pop 4194304 (overlay 851443712 4194304) = 4169909 := by decide +kernel

private theorem tally204 :
    ((range 855638016).filter (fun i => ¬ P (0+i))).card = 850030168 :=
  tally_join P 0 851443712 4194304 851443712 855638016 845860259 4169909 850030168
    (by decide) (by decide) (by decide) tally203
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop204)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop205 : FourthWinFast.pop 4194304 (overlay 855638016 4194304) = 4166291 := by decide +kernel

private theorem tally205 :
    ((range 859832320).filter (fun i => ¬ P (0+i))).card = 854196459 :=
  tally_join P 0 855638016 4194304 855638016 859832320 850030168 4166291 854196459
    (by decide) (by decide) (by decide) tally204
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop205)


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def pop206 : FourthWinFast.pop 4194304 (overlay 859832320 4194304) = 4167642 := by decide +kernel

private theorem tally206 :
    ((range 864026624).filter (fun i => ¬ P (0+i))).card = 858364101 :=
  tally_join P 0 859832320 4194304 859832320 864026624 854196459 4167642 858364101
    (by decide) (by decide) (by decide) tally205
    ((missing_card_of_slice P _ _ _ (fun i h => overlay_sound _ _ i h (by omega)) (by decide)).trans pop206)


end Row84Proof

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 :=
  Row84Proof.tally206
