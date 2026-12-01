import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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

end MixedRowPackage

namespace WitnessLedger
open Finset FourthQuotientCount
open FourthExchange

private structure Row where
  offset : ℕ
  omitted : ℕ
  added : ℕ

private def cut (xs : List ℕ) (mask : ℕ) := xs.filter (fun i => mask.testBit i)

private def lowIds := List.range 69
private def highIds : List ℕ := (List.range 92).filter (fun i => decide (69 ≤ i))

private theorem lowNodup : lowIds.Nodup := List.nodup_range
private theorem highNodup : highIds.Nodup := List.nodup_range.filter _

private theorem low_subset (bits : ℕ) : (cut lowIds bits).toFinset ⊆ Limits.low 69 := by
  intro i hi
  have within := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  exact mem_range.mpr (List.mem_range.mp within)

private theorem high_subset (bits : ℕ) : (cut highIds bits).toFinset ⊆ Limits.high 69 := by
  intro i hi
  have within := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  have limits := List.mem_filter.mp within
  exact mem_sdiff.mpr ⟨mem_range.mpr ((List.mem_range.mp limits.1).trans_le (by decide)),
      fun h => (Nat.not_lt_of_ge (of_decide_eq_true limits.2)) (mem_range.mp h)⟩

private def valid (r : Row) : Bool :=
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  decide (1396703232+r.offset < 1400062574 ∧ a.length=b.length ∧ b.length≤10 ∧
    1396703232+r.offset = 864950318+(a.map (Limits.down 69)).sum+(b.map (Limits.up 69)).sum)

private theorem row_sound (r : Row) (check : valid r=true) :
    OMA.S_oeis_a121571.Rep (240*(1396703232+r.offset)+85) := by
  let q := 1396703232+r.offset
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  have fields : q < 1400062574 ∧ a.length=b.length ∧ b.length≤10 ∧
    q=864950318+(a.map (Limits.down 69)).sum+(b.map (Limits.up 69)).sum :=
    of_decide_eq_true check
  obtain ⟨before,eq,rank,cost⟩ := fields
  have chain : FourthRep.Reach 69 q := by
    apply (MixedRowPackage.index_iff 69 q).mpr
    have ok : Limits.checkBounds 69 10 1400062573 = true := by decide +kernel
    apply (Limits.bounded 69 10 1400062573 q ok (by omega)).mpr
    have nA : a.Nodup := lowNodup.filter _
    have nB : b.Nodup := highNodup.filter _
    have origin : Limits.initial 69=864950318 := by decide +kernel
    refine ⟨a.toFinset,low_subset r.omitted,b.toFinset,high_subset r.added,?_,?_,?_⟩
    · simpa only [List.toFinset_card_of_nodup nA,List.toFinset_card_of_nodup nB] using eq
    · simpa only [List.toFinset_card_of_nodup nB] using rank
    · rw [origin,List.sum_toFinset _ nA,List.sum_toFinset _ nB]
      exact cost
  change FourthRep.BRep (240*q+85)
  have within : 240*q+85≤FourthRep.B := by change 240*q+85≤340250525752; omega
  exact (FourthRep.rep_iff within).mpr ⟨16,by decide,69,by decide,q,
    by change q≤1417710523; omega,by omega,chain⟩

private theorem allAppendOK {α : Type} (check : α → Bool) (left right : List α)
    (l : left.all check=true) (r : right.all check=true) :
    (left ++ right).all check=true := by
  simp only [List.all_append,l,r,Bool.and_self]

private def mark : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mark xs

private theorem mark_mem (xs : List ℕ) (i : ℕ) :
    (mark xs).testBit i = true ↔ i∈xs := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,List.mem_cons]
    exact or_congr (by omega) Iff.rfl

private def chunk0 : List Row := [⟨0,332185508514847817728,388367419551199622374359040⟩,⟨1,147573952589677133824,22440685526596554055483392⟩,⟨2,144678139103019024,155271409956753934626324480⟩,⟨3,4756082681479954448,30298703354091643691073536⟩,⟨4,41541202962899009536,90064973561289873515610112⟩,⟨5,442757887115804016768,6875765599058203431141376⟩,⟨6,443874779307995824144,39818994183556848441884672⟩,⟨7,295165919577862344704,44881371053193108110966784⟩,⟨8,295149039875352690704,29920914035462072073977856⟩,⟨9,239807677356272779264,11938142468694463100223488⟩,⟨10,112986307451479392256,270874941457402849457602560⟩,⟨11,186917398934385590272,16093824973619750888275968⟩,⟨12,184476447936619741184,5969071234347231550111744⟩,⟨13,20824645226716987408,5704618711306531418144768⟩,⟨14,4620693217950564354,22440685526596554055483392⟩,⟨15,299768739134523310082,4155682504925287788052480⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all valid=true := by decide +kernel

private def chunk1 : List Row := [⟨16,184467458363641307136,7669123168180303827042304⟩,⟨17,549760008324,2191178048051515379154944⟩,⟨18,4629700416936869968,12844836833405434981253120⟩,⟨19,443298318538512662528,15036014881456950360408064⟩,⟨20,4503599627378820,5817955506895402903273472⟩,⟨21,447335795587270312448,40876804275719648969752576⟩,⟨22,156869522958057472004,39554541660516148309917696⟩,⟨23,73786976294838341664,80166893413195097147703296⟩,⟨24,18019071433900033,155233631024890977464614912⟩,⟨25,2269391999730696,7480228508865518018494464⟩,⟨26,83730928670118772736,79109083321032296619835392⟩,⟨27,297741978590488035328,4155682504925287788052480⟩,⟨28,168903000424903082048,13147068288309092274929664⟩,⟨29,23061244841904046112,39422315398995798243934208⟩,⟨30,304947737968580231168,10804774512805748248936448⟩,⟨31,157374066870991192064,12618163242227692010995712⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all valid=true := by decide +kernel

private def chunk2 : List Row := [⟨32,38190533636194832384,2342293775503344025993216⟩,⟨33,72075186358190112,12315931787324034717319168⟩,⟨34,4683813981209493520,82660302916150269820534784⟩,⟨35,244420484876558401536,84171460190668556288917504⟩,⟨36,295147906279132889344,43974676688482136229937152⟩,⟨37,4611967630847246336,156329220048916735154192384⟩,⟨38,9224497936761618945,79260199048484125266673664⟩,⟨39,9223407221226872834,15791593518716093594599424⟩,⟨40,1729382806666086400,157840377323435021622575104⟩,⟨41,479903576292600053764,17680540111863951680077824⟩,⟨42,308983244709615894528,11862584604968548776804352⟩,⟨43,295729995431190462480,3551219595117973200699392⟩,⟨44,147591966988186419201,312129535051752070044450816⟩,⟨45,296300826701139542018,315605196783144128921731072⟩,⟨46,83010489069181337856,67775403762145148106964992⟩,⟨47,36938524418570715136,175369801707847144655814656⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all valid=true := by decide +kernel

private def chunk3 : List Row := [⟨48,1170935905263812610,310013914867426468988715008⟩,⟨49,299759591198853955586,169325172609773998782283776⟩,⟨50,2305843284225818880,14884899154005121713569792⟩,⟨51,576461851815051267,7706902100043260988751872⟩,⟨52,461168672211483000832,13978204789294149832540160⟩,⟨53,73787257769814918208,16018267109893836564856832⟩,⟨54,369223111850342744080,2481622476213930038378102784⟩,⟨55,18446744348591656960,41481267185526963557105664⟩,⟨56,9223389629040828928,156329220048916735154192384⟩,⟨57,442793915431788740608,6875765599058203431141376⟩,⟨58,304371417953704345600,194939288412858954421370880⟩,⟨59,4683743613002186768,155800315002835334890258432⟩,⟨60,2306476327911292944,79033525457306382296416256⟩,⟨61,73014476808,2191178048051515379154944⟩,⟨62,443879282873263456264,44050234552208050553356288⟩,⟨63,74939897801592537152,53268293926769598010490880⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk3OK : chunk3.all valid=true := by decide +kernel

private def chunk4 : List Row := [⟨64,222549879186142527488,80318009140646925794541568⟩,⟨65,4620693217950564353,22440685526596554055483392⟩,⟨66,299768739134523310081,4155682504925287788052480⟩,⟨67,576460821032337408,20778412524626438940262400⟩,⟨68,18446744082316263936,21231759706981924880777216⟩,⟨69,92242727567802499074,1241113469561868676482727936⟩,⟨70,295152479147724439552,25991905121714527256182784⟩,⟨71,290482452990787584,13373741879486835245187072⟩,⟨72,295147905190090244097,80242451276921011471122432⟩,⟨73,1441156278805069952,43974676688482136229937152⟩,⟨74,18446744078541390080,14960457017731036036988928⟩,⟨75,549760008322,2191178048051515379154944⟩,⟨76,295165919577866503168,88327142695593844076969984⟩,⟨77,304398298831151693824,7026881326510032077979648⟩,⟨78,4611686018428436513,155271409956753934626324480⟩,⟨79,184467522100955971584,6573534144154546137464832⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk4OK : chunk4.all valid=true := by decide +kernel

private def chunk5 : List Row := [⟨80,36893488148492845104,80166893413195097147703296⟩,⟨81,42369865363021103104,157424809072942492843769856⟩,⟨82,147573952589680640001,82433629324972526850277376⟩,⟨83,4611686568183214080,39667878456105019795046400⟩,⟨84,27886289030117064704,4609029687280773728567296⟩,⟨85,35184439214112,3248988140214315907022848⟩,⟨86,222518356187772092416,40725688548267820322914304⟩,⟨87,461177609076353269760,26974157350151413460631552⟩,⟨88,74507552239512453376,5855734438758360064983040⟩,⟨89,338382461602109587456,118701403913411402091462656⟩,⟨90,9223407221226872833,15791593518716093594599424⟩,⟨91,74075206809502613760,1775609797558986600349696⟩,⟨92,221360931083537875072,233473798913075259365130240⟩,⟨93,223667334843715289088,12920394697131349304672256⟩,⟨94,295152408783275163648,938126436020952239571992576⟩,⟨95,378158253511045832704,12920394697131349304672256⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk5OK : chunk5.all valid=true := by decide +kernel

private def chunk6 : List Row := [⟨96,166597157485482606592,4609029687280773728567296⟩,⟨97,166597720640520716288,15036014881456950360408064⟩,⟨98,46117000922433323008,5704618711306531418144768⟩,⟨99,479903576292600053762,17680540111863951680077824⟩,⟨100,299759591198853955585,169325172609773998782283776⟩,⟨101,4503599627376672,5817955506895402903273472⟩,⟨102,461745062869920120832,26143020849166355903021056⟩,⟨103,288230376152252448,7631344236317346665332736⟩,⟨104,185043919082658725888,15036014881456950360408064⟩,⟨105,149953014277206966272,4457913959828945081729024⟩,⟨106,20753712982851059712,2077841252462643894026240⟩,⟨107,523426363091508527104,324672140430253847732027392⟩,⟨108,405900427215648325632,80846914186728326058475520⟩,⟨109,479651374713468354560,31658744901158101512617984⟩,⟨110,295751387529454026752,6573534144154546137464832⟩,⟨111,74939968168222785536,169325172609773998782283776⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk6OK : chunk6.all valid=true := by decide +kernel

private def chunk7 : List Row := [⟨112,36893523336086192128,9066943647109718810296320⟩,⟨113,295147940363758469152,79486872639661868236931072⟩,⟨114,73786976294840307776,40347899229638248705818624⟩,⟨115,35734132097026,19833939228052509897523200⟩,⟨116,314387282787479584768,158595955960694164856766464⟩,⟨117,76092819304051904516,97394086342703562887266304⟩,⟨118,1152921504883672064,10729216649079833925517312⟩,⟨119,157378570453438693376,21382875434433753527615488⟩,⟨120,154500488954011189248,11711468877516720129966080⟩,⟨121,156797324660890927616,92029478018163645924507648⟩,⟨122,481921189475417849856,51228231606169911278174208⟩,⟨123,202914255179549245952,9142501510835633133715456⟩,⟨124,295292020367462244352,620556734780934338241363968⟩,⟨125,332059689200258121736,24594084642785112272928768⟩,⟨126,549760008321,2191178048051515379154944⟩,⟨127,75084012987520942080,90064973561289873515610112⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk7OK : chunk7.all valid=true := by decide +kernel

private def chunk8 : List Row := [⟨128,160528697655328,10653658785353919602098176⟩,⟨129,78439194709911945216,5969071234347231550111744⟩,⟨130,69798461440,2191178048051515379154944⟩,⟨131,2305843009247314048,10729216649079833925517312⟩,⟨132,23058570829625295872,624032396512326397118644224⟩,⟨133,78398943788275859456,2477315677981552921943212032⟩,⟨134,18023194736721952,5893513370621317226692608⟩,⟨135,72339206453592080,7933575691221003959009280⟩,⟨136,864691678210949248,48734822103214738605342720⟩,⟨137,442721857769029763136,183832282445149548878757888⟩,⟨138,295147905179422032384,15262688472634693330665472⟩,⟨139,295147913979740815364,23120706300129782966255616⟩,⟨140,19023204826147192864,81300261369083811998990336⟩,⟨141,73797109943755603968,620027829734852937977430016⟩,⟨142,184765804212408811520,40876804275719648969752576⟩,⟨143,18453499473167384576,82962534371053927114211328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk8OK : chunk8.all valid=true := by decide +kernel

private def chunk9 : List Row := [⟨144,304390417514623930368,4457913959828945081729024⟩,⟨145,382770221004449906688,116888015183989458329403392⟩,⟨146,391993311566328496128,84095902326942641965498368⟩,⟨147,313594649253062443024,175445359571573058979233792⟩,⟨148,75517484468835188736,10804774512805748248936448⟩,⟨149,368943888677744934912,39705657387967976956755968⟩,⟨150,479903576292600053761,17680540111863951680077824⟩,⟨151,18446761665895597088,22214011935418811085225984⟩,⟨152,368936007374097875472,12504826446638820525867008⟩,⟨153,313594649802851745792,1239904543742254047308021760⟩,⟨154,301200743078538776576,156669230435683349609578496⟩,⟨155,576531121047609348,78202388956321324738805760⟩,⟨156,378176267910092161024,87571564058334700842778624⟩,⟨157,73806134185440575488,315605196783144128921731072⟩,⟨158,46121363783901249568,101700884575080679322157056⟩,⟨159,295147905179491238016,619687819348086323522043904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk9OK : chunk9.all valid=true := by decide +kernel

private def chunk10 : List Row := [⟨160,230660862115034693632,85002596691653613846528000⟩,⟨161,156797465656077320192,2342293775503344025993216⟩,⟨162,56493153725735763970,14922678085868078875279360⟩,⟨163,184467722212072226822,7669123168180303827042304⟩,⟨164,55367254368648691712,6875765599058203431141376⟩,⟨165,9224497936761618816,79260199048484125266673664⟩,⟨166,166453042244793401344,40423457093364163029237760⟩,⟨167,2306124484190437632,78957967593580467972997120⟩,⟨168,73786976299670061056,79033525457306382296416256⟩,⟨169,73786976312019648512,82433629324972526850277376⟩,⟨170,2306405961314861056,11635911013790805806546944⟩,⟨171,1152921504617334784,12467047514775863364157440⟩,⟨172,296877288535774855168,6573534144154546137464832⟩,⟨173,40424873205230993408,78504620411224982032482304⟩,⟨174,23058430092137992192,26898599486425499137212416⟩,⟨175,76092819304051904514,97394086342703562887266304⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk10OK : chunk10.all valid=true := by decide +kernel

private def chunk11 : List Row := [⟨176,368937133274004717888,20816191456489396101971968⟩,⟨177,221649159260735537152,4457913959828945081729024⟩,⟨178,299759591197914431528,5402387256402874124468224⟩,⟨179,442730873901815955456,12618163242227692010995712⟩,⟨180,295147905179353882632,155800315002835334890258432⟩,⟨181,306244843389059072,14960457017731036036988928⟩,⟨182,73787539313513201664,44805813189467193787547648⟩,⟨183,1152991873619460112,12542605378501777687576576⟩,⟨184,10953036868253384704,4155682504925287788052480⟩,⟨185,295147905196566249476,15413804200086521977503744⟩,⟨186,36591746972909632,20173949614819124352909312⟩,⟨187,55340232221139140608,194108151911873896863760384⟩,⟨188,92449893150661541896,12618163242227692010995712⟩,⟨189,83010497865811230720,3513440663255016038989824⟩,⟨190,297489776985585516544,176805401118639516800778240⟩,⟨191,332047025025329397760,21080643979530096233938944⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk11OK : chunk11.all valid=true := by decide +kernel

private def chunk12 : List Row := [⟨192,220676381875372032,9066943647109718810296320⟩,⟨193,36893496943512125476,157538145868531364328898560⟩,⟨194,184755671113784098848,10804774512805748248936448⟩,⟨195,2305843146652909696,11560353150064891483127808⟩,⟨196,83014851931320385536,638690622075153775861956608⟩,⟨197,295147913979740815362,23120706300129782966255616⟩,⟨198,4756082681479954440,30298703354091643691073536⟩,⟨199,177558918908709175296,97545202070155391534104576⟩,⟨200,147646010192308469760,26747483758973670490374144⟩,⟨201,443874779307995824136,39818994183556848441884672⟩,⟨202,184539498331133445124,6573534144154546137464832⟩,⟨203,295149039875352690696,29920914035462072073977856⟩,⟨204,633353057402880,10653658785353919602098176⟩,⟨205,442721857769033449728,2342293775503344025993216⟩,⟨206,578712586476847616,15187130608908779007246336⟩,⟨207,18446748677914492932,887804898779493300174848⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk12OK : chunk12.all valid=true := by decide +kernel

private def chunk13 : List Row := [⟨208,147574022958420607488,43974676688482136229937152⟩,⟨209,9223512776490614912,29240893261928843163205632⟩,⟨210,368943888673445904896,39554541660516148309917696⟩,⟨211,19599665595496268816,1171146887751672012996608⟩,⟨212,283674000097284,5817955506895402903273472⟩,⟨213,576531121047609346,78202388956321324738805760⟩,⟨214,296300826718319411208,51077115878718082631335936⟩,⟨215,295147907653253989376,44805813189467193787547648⟩,⟨216,290482244684939264,12769278969679520657833984⟩,⟨217,28823046411264262144,6573534144154546137464832⟩,⟨218,295147905179357036800,13600415470664578215444480⟩,⟨219,193690847958389489664,15338246336360607654084608⟩,⟨220,147573962485348171776,22667359117774297025740800⟩,⟨221,147862184065339785216,87798237649512443813036032⟩,⟨222,6597075009536,10200311602998433661583360⟩,⟨223,370231918175463669760,25009652893277641051734016⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk13OK : chunk13.all valid=true := by decide +kernel

private def chunk14 : List Row := [⟨224,184467440737095598080,117568035957522687240175616⟩,⟨225,92233720368556146752,50170421514007110750306304⟩,⟨226,405828369621643689988,16093824973619750888275968⟩,⟨227,152293724999160692800,10804774512805748248936448⟩,⟨228,147573952594105597952,1286297072069965441887371264⟩,⟨229,4683813981209493512,82660302916150269820534784⟩,⟨230,83014851933501390848,2342293775503344025993216⟩,⟨231,221577101666628927488,78504620411224982032482304⟩,⟨232,332041393335428972544,101852000302532507968995328⟩,⟨233,295153534678887301120,84927038827927699523108864⟩,⟨234,332122458188784074752,12920394697131349304672256⟩,⟨235,370087802983092912128,8084691418672832605847552⟩,⟨236,9223407225521836032,40574572820815991676076032⟩,⟨237,194843734278557147136,83793670872038984671821824⟩,⟨238,295729995431190462472,3551219595117973200699392⟩,⟨239,9007285187641344,11107005967709405542612992⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk14OK : chunk14.all valid=true := by decide +kernel

private def chunk15 : List Row := [⟨240,369223393325319454736,11862584604968548776804352⟩,⟨241,4755801206503243780,2500058594963053133292371968⟩,⟨242,45035996810641408,40121225638460505735561216⟩,⟨243,295147905196566249474,15413804200086521977503744⟩,⟨244,577586789649252352,156178104321464906507354112⟩,⟨245,2882303761785815040,79335756912210039590092800⟩,⟨246,303218637186577465344,16169382837345665211695104⟩,⟨247,83046378262583312384,4155682504925287788052480⟩,⟨248,295147913979740815361,23120706300129782966255616⟩,⟨249,304948863868417900544,11711468877516720129966080⟩,⟨250,147573952727132143632,155800315002835334890258432⟩,⟨251,36893496943512125474,157538145868531364328898560⟩,⟨252,576460752504750592,20173949614819124352909312⟩,⟨253,40352323029984870400,6573534144154546137464832⟩,⟨254,2269391999730692,7480228508865518018494464⟩,⟨255,2306476327911292936,79033525457306382296416256⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk15OK : chunk15.all valid=true := by decide +kernel

private def chunk16 : List Row := [⟨256,9241386435632693504,9066943647109718810296320⟩,⟨257,42658095670721773696,3551219595117973200699392⟩,⟨258,129127771465922379776,80318009140646925794541568⟩,⟨259,1125899908948000,4004566777473459141214208⟩,⟨260,184539498331133445122,6573534144154546137464832⟩,⟨261,92233720373917515776,3286767072077273068732416⟩,⟨262,305524269089558626368,43785782029167350421389312⟩,⟨263,351861034975232,11107005967709405542612992⟩,⟨264,322818302764893864448,8311365009850575576104960⟩,⟨265,295436698507605442560,50170421514007110750306304⟩,⟨266,295152408787570393088,81300261369083811998990336⟩,⟨267,297941262848229376,310467262049781954929229824⟩,⟨268,46116860734029709312,50170421514007110750306304⟩,⟨269,443028102543690433536,41632382912978792203943936⟩,⟨270,78556288300223561728,21080643979530096233938944⟩,⟨271,322818162027405508864,21382875434433753527615488⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk16OK : chunk16.all valid=true := by decide +kernel

private def chunk17 : List Row := [⟨272,156797324626531188872,89762742106386216221933568⟩,⟨273,221360999255406280704,169854077655855399046217728⟩,⟨274,36893488147421216776,8764712192206061516619776⟩,⟨275,78470860644808654848,3551219595117973200699392⟩,⟨276,521120555266666921984,622823470692711767943938048⟩,⟨277,9227877835505401858,43974676688482136229937152⟩,⟨278,152186764508547514368,1247838119433475051267031040⟩,⟨279,443298318539049402368,11862584604968548776804352⟩,⟨280,129128334433053573120,13147068288309092274929664⟩,⟨281,18451318042081099777,25085210757003555375153152⟩,⟨282,594475150812905985,80015777685743268500865024⟩,⟨283,18590876853971451968,193617025797655453761536000⟩,⟨284,405828369621643689986,16093824973619750888275968⟩,⟨285,288512400884236800,6951323462784117754560512⟩,⟨286,147573961385769435153,15867151382442007918018560⟩,⟨287,318206336371538264064,8084691418672832605847552⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk17OK : chunk17.all valid=true := by decide +kernel

private def chunk18 : List Row := [⟨288,314747570759816708160,6875765599058203431141376⟩,⟨289,37181720722594332672,83718113008313070348402688⟩,⟨290,73014476804,2191178048051515379154944⟩,⟨291,443879282873263456260,44050234552208050553356288⟩,⟨292,72057594037994512,3475661731392058877280256⟩,⟨293,9223372311799808000,155573641411657591920001024⟩,⟨294,37758181474897494024,2342293775503344025993216⟩,⟨295,387669855992771772416,16622730019701151152209920⟩,⟨296,23058434490183712768,31583187037432187189198848⟩,⟨297,46116860218633617440,97469644206429477210685440⟩,⟨298,170668446663204405248,82735860779876184143953920⟩,⟨299,230656358549767061504,80771356323002411735056384⟩,⟨300,368934951842935735296,3551219595117973200699392⟩,⟨301,313594649253062377664,315680754646870043245150208⟩,⟨302,36893496943512125473,157538145868531364328898560⟩,⟨303,41514181365101233152,51379347333621739925012480⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk18OK : chunk18.all valid=true := by decide +kernel

private def chunk19 : List Row := [⟨304,350488138499993239552,8915827919657890163458048⟩,⟨305,119903836479112086528,2631000372800062655777734656⟩,⟨306,4035506741100675072,622143449919178539033165824⟩,⟨307,9511602413006620672,79486872639661868236931072⟩,⟨308,442757887253242970112,12618163242227692010995712⟩,⟨309,184468003687116046336,1241264585289320505129566208⟩,⟨310,239861716153752616960,165849510878381939905003520⟩,⟨311,184539498331133445121,6573534144154546137464832⟩,⟨312,2269391999730690,7480228508865518018494464⟩,⟨313,1205073333977088,20173949614819124352909312⟩,⟨314,301488974004446298112,44050234552208050553356288⟩,⟨315,369151054256304881664,13524857606938663892025344⟩,⟨316,442784908163812425728,23611832414348226068480000⟩,⟨317,55952721770455236608,39818994183556848441884672⟩,⟨318,442721857769031467520,2342293775503344025993216⟩,⟨319,9007336693694608,3475661731392058877280256⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk19OK : chunk19.all valid=true := by decide +kernel

private def chunk20 : List Row := [⟨320,46694446836484145664,6875765599058203431141376⟩,⟨321,283674000097281,5817955506895402903273472⟩,⟨322,332041393464227659776,626299132424103826821218304⟩,⟨323,184467475930057539585,7669123168180303827042304⟩,⟨324,297237575406977028,12769278969679520657833984⟩,⟨325,442724109637562400768,2495600681003224188210642944⟩,⟨326,258254418131982221312,40876804275719648969752576⟩,⟨327,299759661566524407808,117416920230070858593337344⟩,⟨328,9227877835505401857,43974676688482136229937152⟩,⟨329,18734974449894834176,156707009367546306771288064⟩,⟨330,72339206453592072,7933575691221003959009280⟩,⟨331,148871130019847471616,3551219595117973200699392⟩,⟨332,295147905180426585088,24858537165825812404895744⟩,⟨333,119903836479112089664,8084691418672832605847552⟩,⟨334,50872942865753833472,44050234552208050553356288⟩,⟨335,405828369621643689985,16093824973619750888275968⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk20OK : chunk20.all valid=true := by decide +kernel

private def chunk21 : List Row := [⟨336,295220525998222082176,2228956979914472540864512⟩,⟨337,221369936083769372672,5969071234347231550111744⟩,⟨338,186777787346070798336,155875872866561249213677568⟩,⟨339,184467440737095778336,117568035957522687240175616⟩,⟨340,296012596308076396544,117870267412426344533852160⟩,⟨341,18446887010489597952,25463000075633126992248832⟩,⟨342,313594649253062443016,175445359571573058979233792⟩,⟨343,147718085378528247808,161089365463649337529597952⟩,⟨344,258326474626005204992,14204878380471892802797568⟩,⟨345,445099758372285054976,17302750793234380062982144⟩,⟨346,99079191802150928,15262688472634693330665472⟩,⟨347,144115190223339712,4080124641199373464633344⟩,⟨348,147666839331990929408,4155682504925287788052480⟩,⟨349,443879282873263456258,44050234552208050553356288⟩,⟨350,145241088049807376,20929528252078267587100672⟩,⟨351,332041393326771949568,329507843708712364430852096⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk21OK : chunk21.all valid=true := by decide +kernel

private def chunk22 : List Row := [⟨352,27043587996778496,15791593518716093594599424⟩,⟨353,370087803047785791488,8689154328480147193200640⟩,⟨354,79164845590528,6271302689250888843788288⟩,⟨355,78434972585328377856,3551219595117973200699392⟩,⟨356,161409081013702755328,12618163242227692010995712⟩,⟨357,78434691110284558400,59841828070924144147955712⟩,⟨358,9223374270237769732,39743436319830934118465536⟩,⟨359,1162491653815009312,80469124868098754441379840⟩,⟨360,8589975552,118474730322233659121205248⟩,⟨361,223667055567728279552,24707421438373983758057472⟩,⟨362,9260527008658489344,314698502418433157040701440⟩,⟨363,2269391999730689,7480228508865518018494464⟩,⟨364,578712552125497344,2630924814936336741454315520⟩,⟨365,295147905179621271552,41556825049252877880524800⟩,⟨366,4899918593602357248,310920609232137440869744640⟩,⟨367,341265891263533563904,23196264163855697289674752⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk22OK : chunk22.all valid=true := by decide +kernel

private def chunk23 : List Row := [⟨368,334347236335985639936,20476181069722781646585856⟩,⟨369,73859033957595611648,29769798308010243427139584⟩,⟨370,2314850209005305888,40574572820815991676076032⟩,⟨371,336671093743708799040,40876804275719648969752576⟩,⟨372,147573961385769435148,15867151382442007918018560⟩,⟨373,368934881478488096768,118776961777137316414881792⟩,⟨374,4629841154425356288,22516243390322468378902528⟩,⟨375,184476447936887130112,5969071234347231550111744⟩,⟨376,415051741658464976896,166076184469559682875260928⟩,⟨377,27742314442157719552,3551219595117973200699392⟩,⟨378,1152991873619460104,12542605378501777687576576⟩,⟨379,34360066176,2040062320599686732316672⟩,⟨380,147573956987722924033,2631831509301047713335345152⟩,⟨381,2323857407993708544,22214011935418811085225984⟩,⟨382,405828369657043615744,23196264163855697289674752⟩,⟨383,525732206100722221088,319987552879247159680040960⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk23OK : chunk23.all valid=true := by decide +kernel

private def chunk24 : List Row := [⟨384,216183777230061568,13449299743212749568606208⟩,⟨385,479615346208506118144,25160768620729469698572288⟩,⟨386,18446744142437417216,24556305710922155111219200⟩,⟨387,1099528405504,1276663444444911365651431424⟩,⟨388,36902495347210717184,17227192929508465739563008⟩,⟨389,297453748222926323712,162298291283263966704304128⟩,⟨390,296345862748952854528,4457913959828945081729024⟩,⟨391,68727865472,348321751776465030962216960⟩,⟨392,170632382681813549056,4609029687280773728567296⟩,⟨393,18451247673337053188,80242451276921011471122432⟩,⟨394,9223550157738475520,23120706300129782966255616⟩,⟨395,9259401117341581312,311071724959589269516582912⟩,⟨396,148159561416161886208,39252310205612491016241152⟩,⟨397,27742173704604352512,232869336003267944777777152⟩,⟨398,148726874094352465920,81602492823987469292666880⟩,⟨399,73014476801,2191178048051515379154944⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk24OK : chunk24.all valid=true := by decide +kernel

private def chunk25 : List Row := [⟨400,443879282873263456257,44050234552208050553356288⟩,⟨401,184467449533188539392,1245231373134931007109070848⟩,⟨402,295724368130679513088,162298291283263966704304128⟩,⟨403,147574093335754702912,82660302916150269820534784⟩,⟨404,516544862860886441984,88024911240690186783293440⟩,⟨405,368957399472344662016,15036014881456950360408064⟩,⟨406,78398662313267691536,161089365463649337529597952⟩,⟨407,299759591197914431524,5402387256402874124468224⟩,⟨408,147871190165082869760,1239828985878528132984602624⟩,⟨409,64563613054080647168,11711468877516720129966080⟩,⟨410,231160832042416996352,620707850508386166888202240⟩,⟨411,305525324620721291328,8235807146124661252685824⟩,⟨412,193690847958322511872,13675973334390492538863616⟩,⟨413,147582960889516523522,9954748545889212110471168⟩,⟨414,221363743634550161408,11409237422613062836289536⟩,⟨415,184467442937729384448,2342293775503344025993216⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk25OK : chunk25.all valid=true := by decide +kernel

private def chunk26 : List Row := [⟨416,9223374270237769730,39743436319830934118465536⟩,⟨417,92449893150661541892,12618163242227692010995712⟩,⟨418,193690812911389246464,78504620411224982032482304⟩,⟨419,334347236353165493248,4684587551006688051986432⟩,⟨420,314171110005365801248,11409237422613062836289536⟩,⟨421,184467440737099710592,1241037911698142762159308800⟩,⟨422,149879795598890111040,81602492823987469292666880⟩,⟨423,295147905185795277344,1643383536038636534366208⟩,⟨424,4755801207040114696,15262688472634693330665472⟩,⟨425,144116287587549248,20740633592763481778552832⟩,⟨426,73787257804174655490,29467566853106586133463040⟩,⟨427,4756082681479954436,30298703354091643691073536⟩,⟨428,36893490348052971520,13600415470664578215444480⟩,⟨429,73786985090935422992,41556825049252877880524800⟩,⟨430,443874779307995824132,39818994183556848441884672⟩,⟨431,46116860321712833536,89762742106386216221933568⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk26OK : chunk26.all valid=true := by decide +kernel

private def chunk27 : List Row := [⟨432,295149039875352690692,29920914035462072073977856⟩,⟨433,297237575406977025,12769278969679520657833984⟩,⟨434,369079559612228698112,8084691418672832605847552⟩,⟨435,369223393325319454728,11862584604968548776804352⟩,⟨436,446180624481873035264,46316970463985480255930368⟩,⟨437,576460752304472066,658864571689972900214865920⟩,⟨438,442721875429943148544,5969071234347231550111744⟩,⟨439,2199027712000,624410185830955968735739904⟩,⟨440,18014398509748480,6422418416702717490626560⟩,⟨441,159107671235372318720,8235807146124661252685824⟩,⟨442,4629700416936869956,12844836833405434981253120⟩,⟨443,296300826718319411204,51077115878718082631335936⟩,⟨444,305524198729404383296,4609029687280773728567296⟩,⟨445,147573952727132143624,155800315002835334890258432⟩,⟨446,355099823968664682496,46392528327711394579349504⟩,⟨447,369223147039009800192,8689154328480147193200640⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk27OK : chunk27.all valid=true := by decide +kernel

private def chunk28 : List Row := [⟨448,304947738037230501952,11409237422613062836289536⟩,⟨449,92234001852114403328,198339392280525098975232000⟩,⟨450,110685530993985585152,4457913959828945081729024⟩,⟨451,378167401447788904448,158747071688145993503604736⟩,⟨452,20177252247706533888,20816191456489396101971968⟩,⟨453,36897991747583344656,26671925895247756166955008⟩,⟨454,4563533856,2040062320599686732316672⟩,⟨455,13835058063874195456,23574053482485268906770432⟩,⟨456,36897991747050668544,164640585058767310730297344⟩,⟨457,46116860184274928640,34152154404113274185449472⟩,⟨458,4683813981209493508,82660302916150269820534784⟩,⟨459,332041428511144017984,331321232438134308192911360⟩,⟨460,9225623836672659456,21307317570707839204196352⟩,⟨461,387381626097656398080,9142501510835633133715456⟩,⟨462,203202415187023888384,26823041622699584813793280⟩,⟨463,18446814442453730320,82433629324972526850277376⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk28OK : chunk28.all valid=true := by decide +kernel

private def chunk29 : List Row := [⟨464,4629718009122914320,80469124868098754441379840⟩,⟨465,432345564235956480,156178104321464906507354112⟩,⟨466,443874955195496529920,23196264163855697289674752⟩,⟨467,295729995431190462468,3551219595117973200699392⟩,⟨468,83028363829714092048,39252310205612491016241152⟩,⟨469,221363251087432220672,7782459963769175312171008⟩,⟨470,55484347684082421760,4155682504925287788052480⟩,⟨471,295156913479192936452,1775609797558986600349696⟩,⟨472,332042237751702062080,10804774512805748248936448⟩,⟨473,96882561083900952576,23347379891307525936513024⟩,⟨474,168903018017089126400,80771356323002411735056384⟩,⟨475,92449893150661541890,12618163242227692010995712⟩,⟨476,41581735359511790592,5969071234347231550111744⟩,⟨477,73787257804174655489,29467566853106586133463040⟩,⟨478,369223111850342744068,2481622476213930038378102784⟩,⟨479,152203943277683015680,6573534144154546137464832⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk29OK : chunk29.all valid=true := by decide +kernel

private def chunk30 : List Row := [⟨480,159535513199972450304,17378308656960294386401280⟩,⟨481,442726361918412423200,7782459963769175312171008⟩,⟨482,612489626631798784,23045148436403868642836480⟩,⟨483,4683743613002186756,155800315002835334890258432⟩,⟨484,144678139103019010,155271409956753934626324480⟩,⟨485,4756082681479954434,30298703354091643691073536⟩,⟨486,1970393556451328,40121225638460505735561216⟩,⟨487,72057594037994504,3475661731392058877280256⟩,⟨488,443874779307995824130,39818994183556848441884672⟩,⟨489,295147905248072303632,15867151382442007918018560⟩,⟨490,295149039875352690690,29920914035462072073977856⟩,⟨491,147574515814507745280,83491439417135327378145280⟩,⟨492,148771910090556973056,155309188888616891788034048⟩,⟨493,1126449666850816,696492387825478233277595648⟩,⟨494,29977225757173219328,4684587551006688051986432⟩,⟨495,576478378853400576,78353504683773153385644032⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk30OK : chunk30.all valid=true := by decide +kernel

private def chunk31 : List Row := [⟨496,369655457415107182592,23196264163855697289674752⟩,⟨497,443343354517606367232,49792632195377539133210624⟩,⟨498,37615189987705225216,331321232438134308192911360⟩,⟨499,1152921513197043716,4382356096103030758309888⟩,⟨500,4629700416936869954,12844836833405434981253120⟩,⟨501,166025201362793398272,4155682504925287788052480⟩,⟨502,39204397706213590016,2342293775503344025993216⟩,⟨503,36893488147421216772,8764712192206061516619776⟩,⟨504,36893488148492845092,80166893413195097147703296⟩,⟨505,295147905196532711432,156404777912642649477611520⟩,⟨506,144115196674310144,4306798232377116434890752⟩,⟨507,442793915363067199492,22176233003555853923516416⟩,⟨508,113562768203774431232,25009652893277641051734016⟩,⟨509,304371277216207605888,118550288185959573444624384⟩,⟨510,74077458470803603464,34152154404113274185449472⟩,⟨511,74939897868164530180,97998549252510877474619392⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk31OK : chunk31.all valid=true := by decide +kernel

private def chunk32 : List Row := [⟨512,47269781689157550080,6573534144154546137464832⟩,⟨513,260560260049737351168,59010691569939086590345216⟩,⟨514,9007336693694600,3475661731392058877280256⟩,⟨515,11529215595824283776,314698502418433157040701440⟩,⟨516,4683813981209493506,82660302916150269820534784⟩,⟨517,480768276217148211200,166076184469559682875260928⟩,⟨518,295147905179353882625,155800315002835334890258432⟩,⟨519,295147922771539136512,29694240444284329103720448⟩,⟨520,36893489246930731296,157387030141079535682060288⟩,⟨521,2305843010287567104,4382356096103030758309888⟩,⟨522,295147905180426570752,48583706375762909958504448⟩,⟨523,37758181474897494020,2342293775503344025993216⟩,⟨524,1154047404513951746,8009133554946918282428416⟩,⟨525,295729995431190462466,3551219595117973200699392⟩,⟨526,92449893150661541889,12618163242227692010995712⟩,⟨527,152185779345593204736,88856047741675244340903936⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk32OK : chunk32.all valid=true := by decide +kernel

private def chunk33 : List Row := [⟨528,465780287861166178368,166000626605833768551841792⟩,⟨529,1152930369419347968,78353504683773153385644032⟩,⟨530,83298578707844767744,3551219595117973200699392⟩,⟨531,9009398345106432,4080124641199373464633344⟩,⟨532,147862185164851380232,1238922291513817161103572992⟩,⟨533,36893488147557515272,43748003097304393259679744⟩,⟨534,295219962773394956416,1171146887751672012996608⟩,⟨535,69179793876038189056,30903166263898958278426624⟩,⟨536,341265609788556836864,310618377777233783576068096⟩,⟨537,558345814016,1247762561569749136943611904⟩,⟨538,149015104470434973712,2342293775503344025993216⟩,⟨539,443874779307995824129,39818994183556848441884672⟩,⟨540,148726874661218942984,5647950313512095675580416⟩,⟨541,295149039875352690689,29920914035462072073977856⟩,⟨542,223811450031757590528,310618377777233783576068096⟩,⟨543,553402322215581515776,106763261444716938991239168⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk33OK : chunk33.all valid=true := by decide +kernel

private def chunk34 : List Row := [⟨544,368952895907077029888,10804774512805748248936448⟩,⟨545,145241088049807368,20929528252078267587100672⟩,⟨546,38118748789760065536,3551219595117973200699392⟩,⟨547,152185673792475893760,32036534219787673129713664⟩,⟨548,4611721207094509568,13373741879486835245187072⟩,⟨549,147576206588513353744,80695798459276497411637248⟩,⟨550,562955322134528,2266735911777429702574080⟩,⟨551,94827793754450034688,21533991161885582174453760⟩,⟨552,153340811912524349440,6875765599058203431141376⟩,⟨553,454251072815231926272,620707850508386166888202240⟩,⟨554,2449958266009042944,41556825049252877880524800⟩,⟨555,78403165912892964880,60748522435635116028985344⟩,⟨556,9223372036856873152,40272341365912334382399488⟩,⟨557,1152921513197043714,4382356096103030758309888⟩,⟨558,156798450526438031872,1243455763337372020508721152⟩,⟨559,156797324626531188866,89762742106386216221933568⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk34OK : chunk34.all valid=true := by decide +kernel

private def chunk35 : List Row := [⟨560,332622357678702727168,310505040981644912090939392⟩,⟨561,36893488147421216770,8764712192206061516619776⟩,⟨562,36893488148492845090,80166893413195097147703296⟩,⟨563,288793326113521672,39516762728653191148208128⟩,⟨564,442721857769431892992,7518007440728475180204032⟩,⟨565,4611687117939024896,40121225638460505735561216⟩,⟨566,314783599829566095360,58292891864542900517863424⟩,⟨567,4683813981209493505,82660302916150269820534784⟩,⟨568,2323857476442652736,157387030141079535682060288⟩,⟨569,74939897868164530178,97998549252510877474619392⟩,⟨570,115301157659939438608,155875872866561249213677568⟩,⟨571,81280966091962580992,13524857606938663892025344⟩,⟨572,75516358620467953664,329583401572438278754271232⟩,⟨573,304371558691721314304,2342293775503344025993216⟩,⟨574,369511342226494652416,12618163242227692010995712⟩,⟨575,369006939068229517312,10804774512805748248936448⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk35OK : chunk35.all valid=true := by decide +kernel

private def chunk36 : List Row := [⟨576,295729995431190462465,3551219595117973200699392⟩,⟨577,23095021839109324864,2342293775503344025993216⟩,⟨578,186773283746325987456,156215883253327863669063680⟩,⟨579,1649269604352,3248988140214315907022848⟩,⟨580,110680534811001491456,317040796193936501066694656⟩,⟨581,37758181474897494018,2342293775503344025993216⟩,⟨582,147573959186746183680,81073587777906069028732928⟩,⟨583,844493653803008,5893513370621317226692608⟩,⟨584,72057594039111680,10502543057902090955259904⟩,⟨585,74651667423293341952,63166374074864374378397696⟩,⟨586,299184256345383632896,25160768620729469698572288⟩,⟨587,369223111850342744065,2481622476213930038378102784⟩,⟨588,5189272670637662216,1171146887751672012996608⟩,⟨589,295183934045091268608,58481786523857686326411264⟩,⟨590,281509403558016,5666839779443574256435200⟩,⟨591,156797324635121123840,1239828985878528132984602624⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk36OK : chunk36.all valid=true := by decide +kernel

private def chunk37 : List Row := [⟨592,4683743613002186753,155800315002835334890258432⟩,⟨593,2306476327911292929,79033525457306382296416256⟩,⟨594,35326106010112,5666839779443574256435200⟩,⟨595,1099512152136,2191178048051515379154944⟩,⟨596,73823005093467783168,81149145641631983352152064⟩,⟨597,564049467146256,6271302689250888843788288⟩,⟨598,305524198720814457856,4457913959828945081729024⟩,⟨599,73788102469627150336,83491439417135327378145280⟩,⟨600,184755671113247227912,2495600681003224188210642944⟩,⟨601,78398662313267691528,161089365463649337529597952⟩,⟨602,18446744074254811168,8009133554946918282428416⟩,⟨603,2305864999446249488,21231759706981924880777216⟩,⟨604,295742459495002931200,5969071234347231550111744⟩,⟨605,148726874094284310528,88402700559319758400389120⟩,⟨606,74363437047141630144,165698395150930111258165248⟩,⟨607,184773686061512523776,13524857606938663892025344⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk37OK : chunk37.all valid=true := by decide +kernel

private def chunk38 : List Row := [⟨608,1152921513197043713,4382356096103030758309888⟩,⟨609,288230655324588032,12315931787324034717319168⟩,⟨610,443874924409170952192,40725688548267820322914304⟩,⟨611,73786976303428149264,43899118824756221906518016⟩,⟨612,36893488147421216769,8764712192206061516619776⟩,⟨613,36893488148492845089,80166893413195097147703296⟩,⟨614,156797329093297176576,120968139825188831794036736⟩,⟨615,41505174715602436104,10181422137066955080728576⟩,⟨616,36965545741478002688,312129535051752070044450816⟩,⟨617,72339206453592066,7933575691221003959009280⟩,⟨618,9223372041149751312,22138454071692896761806848⟩,⟨619,299183130454066724864,21533991161885582174453760⟩,⟨620,442721858353144791072,3551219595117973200699392⟩,⟨621,447333565777689182208,44050234552208050553356288⟩,⟨622,341264765501065666560,44012455620345093391646720⟩,⟨623,296300971819494539264,51983810243429054512365568⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk38OK : chunk38.all valid=true := by decide +kernel

private def chunk39 : List Row := [⟨624,73786985090935422984,41556825049252877880524800⟩,⟨625,295726054781516513288,11144784899572362704322560⟩,⟨626,37037884810740105216,319383089969439845092687872⟩,⟨627,11826452621475184640,3551219595117973200699392⟩,⟨628,351912440365064,4080124641199373464633344⟩,⟨629,313594649253062443010,175445359571573058979233792⟩,⟨630,9223373136370601984,11635911013790805806546944⟩,⟨631,55380799802147078144,20476181069722781646585856⟩,⟨632,37758181474897494017,2342293775503344025993216⟩,⟨633,115292159256777720064,4684587551006688051986432⟩,⟨634,166022385513246228480,633552687341791601869455360⟩,⟨635,19599665595496268804,1171146887751672012996608⟩,⟨636,9011597305446432,4080124641199373464633344⟩,⟨637,189079131153570463744,15036014881456950360408064⟩,⟨638,295147905179386904832,310429483117918997767520256⟩,⟨639,166020978688118489152,4344577164240073596600320⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk39OK : chunk39.all valid=true := by decide +kernel

private def chunk40 : List Row := [⟨640,295436276293529763840,97469644206429477210685440⟩,⟨641,175939040378880,10502543057902090955259904⟩,⟨642,84253341828847239168,25009652893277641051734016⟩,⟨643,144118486610739328,20173949614819124352909312⟩,⟨644,35184439206144,3248988140214315907022848⟩,⟨645,332041402191718645760,3551219595117973200699392⟩,⟨646,110752522036295762432,5969071234347231550111744⟩,⟨647,147650513783341719552,165773953014656025581584384⟩,⟨648,322890078952674557952,42539077277689764084973568⟩,⟨649,4620702013775167488,156404777912642649477611520⟩,⟨650,4611686018428436498,155271409956753934626324480⟩,⟨651,324263639936663552,79033525457306382296416256⟩,⟨652,2305843009230606336,10729216649079833925517312⟩,⟨653,185116240558413578240,48885937830666567252180992⟩,⟨654,18482808055100608512,81149145641631983352152064⟩,⟨655,115292220829430972416,39818994183556848441884672⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk40OK : chunk40.all valid=true := by decide +kernel

private def chunk41 : List Row := [⟨656,72075186358190096,12315931787324034717319168⟩,⟨657,148726874094283816960,88402700559319758400389120⟩,⟨658,18446814442453730312,82433629324972526850277376⟩,⟨659,147573961385769435142,15867151382442007918018560⟩,⟨660,2451084097196392576,164791700786219139377135616⟩,⟨661,445604161564906094592,83793670872038984671821824⟩,⟨662,288230376152244480,7631344236317346665332736⟩,⟨663,221360928884548174336,99434148663303249619582976⟩,⟨664,369223393325319454724,11862584604968548776804352⟩,⟨665,298030244125242032384,10804774512805748248936448⟩,⟨666,373546567492752769024,79297977980347082428383232⟩,⟨667,147573952744295235616,159804881780308794031472640⟩,⟨668,72339206453592065,7933575691221003959009280⟩,⟨669,73786976299135270976,29240893261928843163205632⟩,⟨670,2306124518684360704,156178104321464906507354112⟩,⟨671,149015113266528002048,3551219595117973200699392⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk41OK : chunk41.all valid=true := by decide +kernel

private def chunk42 : List Row := [⟨672,451945229823063883808,15338246336360607654084608⟩,⟨673,297453765780752568336,3286767072077273068732416⟩,⟨674,147573952727132143620,155800315002835334890258432⟩,⟨675,152185638612801421312,2077841252462643894026240⟩,⟨676,221360928901694496768,194788172685407125774532608⟩,⟨677,295725491831563616256,315680754646870043245150208⟩,⟨678,46170912175895347200,24594084642785112272928768⟩,⟨679,83010352729739493888,1243153531882468363215044608⟩,⟨680,313594649253062443009,175445359571573058979233792⟩,⟨681,55340232229718589696,621841218464274881739489280⟩,⟨682,9223372586610720784,8009133554946918282428416⟩,⟨683,18446744074246423560,155573641411657591920001024⟩,⟨684,295147905248072303624,15867151382442007918018560⟩,⟨685,38190544631311106048,3551219595117973200699392⟩,⟨686,72057731493920768,7631344236317346665332736⟩,⟨687,36893488149600141568,159767102848445836869763072⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk42OK : chunk42.all valid=true := by decide +kernel

private def chunk43 : List Row := [⟨688,290482210325200896,22138454071692896761806848⟩,⟨689,549760008264,2191178048051515379154944⟩,⟨690,1619003392,2040062320599686732316672⟩,⟨691,332041674806043607072,4155682504925287788052480⟩,⟨692,4503599627378760,5817955506895402903273472⟩,⟨693,19599665595496268802,1171146887751672012996608⟩,⟨694,204067106315416109056,312431766506655727338127360⟩,⟨695,315901055212233687040,8840270055931975840038912⟩,⟨696,580981948411805696,17000519338330722769305600⟩,⟨697,9223372039002521632,22138454071692896761806848⟩,⟨698,864691403349819392,15413804200086521977503744⟩,⟨699,193690812773950816512,11862584604968548776804352⟩,⟨700,147576230777769164800,42916866596319335702069248⟩,⟨701,4611686018428436497,155271409956753934626324480⟩,⟨702,221365573221630345224,78391283615636110547353600⟩,⟨703,152476120784069197828,40159004570323462897270784⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk43OK : chunk43.all valid=true := by decide +kernel

private def chunk44 : List Row := [⟨704,148150413342046945408,621614544873097138769231872⟩,⟨705,168326539947611783168,6875765599058203431141376⟩,⟨706,332122458154424336384,22289569799144725408645120⟩,⟨707,2305843077933449216,20929528252078267587100672⟩,⟨708,35184439214096,3248988140214315907022848⟩,⟨709,1152921642045931552,11333679558887148512870400⟩,⟨710,147573961385769435141,15867151382442007918018560⟩,⟨711,4755801207040114690,15262688472634693330665472⟩,⟨712,1653562409472,10200311602998433661583360⟩,⟨713,563018672899328,2266735911777429702574080⟩,⟨714,442722139244006080512,623201260011341339561033728⟩,⟨715,38631877603584122880,4457913959828945081729024⟩,⟨716,1152991873619460097,12542605378501777687576576⟩,⟨717,55376261018147880960,349455119732353745813504000⟩,⟨718,369515854622214848512,23196264163855697289674752⟩,⟨719,221505045172104200192,7782459963769175312171008⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk44OK : chunk44.all valid=true := by decide +kernel

private def chunk45 : List Row := [⟨720,2305843563264475144,39667878456105019795046400⟩,⟨721,18447307023662973216,23045148436403868642836480⟩,⟨722,369223393325319454722,11862584604968548776804352⟩,⟨723,10737423360,5364608324539916962758656⟩,⟨724,4503599627376656,5817955506895402903273472⟩,⟨725,43811017175060711424,3551219595117973200699392⟩,⟨726,288230376152252432,7631344236317346665332736⟩,⟨727,295183934113944961024,160333786826390194295406592⟩,⟨728,110680464510976786688,195921540641295840625819648⟩,⟨729,308982998419007078528,21080643979530096233938944⟩,⟨730,295150157254312853504,314547386690981328393863168⟩,⟨731,2306124518550143040,21231759706981924880777216⟩,⟨732,56494279625642344960,20476181069722781646585856⟩,⟨733,149015104470434973704,2342293775503344025993216⟩,⟨734,369006939136948437056,4609029687280773728567296⟩,⟨735,18446744352882425888,156329220048916735154192384⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk45OK : chunk45.all valid=true := by decide +kernel

private def chunk46 : List Row := [⟨736,295147940363758469136,79486872639661868236931072⟩,⟨737,442724109638099271680,10804774512805748248936448⟩,⟨738,73788104393776693248,48810379966940652928761856⟩,⟨739,74077458470803603460,34152154404113274185449472⟩,⟨740,369224272934621675520,15489362063812436300922880⟩,⟨741,46152889050012320768,7669123168180303827042304⟩,⟨742,36028806951075840,4306798232377116434890752⟩,⟨743,93386641941874081824,4457913959828945081729024⟩,⟨744,147576206588513353736,80695798459276497411637248⟩,⟨745,2305843009750565904,20778412524626438940262400⟩,⟨746,332131465869075152896,13071510424583177951510528⟩,⟨747,4505802945724416,7480228508865518018494464⟩,⟨748,304371277284927078408,315680754646870043245150208⟩,⟨749,9223935055527673920,23045148436403868642836480⟩,⟨750,110986779585662681088,15338246336360607654084608⟩,⟨751,352793980418285109248,23876284937388926200446976⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk46OK : chunk46.all valid=true := by decide +kernel

private def chunk47 : List Row := [⟨752,321088639033006882816,162676080601893538321399808⟩,⟨753,5633897582821376,11333679558887148512870400⟩,⟨754,147573953139433275456,41556825049252877880524800⟩,⟨755,2323857409870663680,12844836833405434981253120⟩,⟨756,297454064847932096512,2342293775503344025993216⟩,⟨757,18023194736721936,5893513370621317226692608⟩,⟨758,39199353146865352704,313262903007640784895737856⟩,⟨759,149304460746493542400,10804774512805748248936448⟩,⟨760,9895605178368,3400103867666144553861120⟩,⟨761,341265328314653868032,29543124716832500456882176⟩,⟨762,4755801207040114689,15262688472634693330665472⟩,⟨763,78542777570060943360,2342293775503344025993216⟩,⟨764,281749854621704,20060612819230252867780608⟩,⟨765,115301157659939438600,155875872866561249213677568⟩,⟨766,1477180677777530880,45032486780644936757805056⟩,⟨767,83010920077740474368,2342293775503344025993216⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk47OK : chunk47.all valid=true := by decide +kernel

private def chunk48 : List Row := [⟨768,305596291499224465408,29543124716832500456882176⟩,⟨769,4611686327665037312,41443488253664006395396096⟩,⟨770,99079191802150916,15262688472634693330665472⟩,⟨771,288230934497460256,20173949614819124352909312⟩,⟨772,576465150383489280,4533471823554859405148160⟩,⟨773,369223393325319454721,11862584604968548776804352⟩,⟨774,72057594037994498,3475661731392058877280256⟩,⟨775,405828369621610136704,17264971861371422901272576⟩,⟨776,38046695525049174016,3286767072077273068732416⟩,⟨777,442730873764377002048,6875765599058203431141376⟩,⟨778,576601489800167456,21987338344241068114968576⟩,⟨779,313666706851395272832,6573534144154546137464832⟩,⟨780,73786977428709572609,24858537165825812404895744⟩,⟨781,18014398509645832,6422418416702717490626560⟩,⟨782,27742173773323829248,3513440663255016038989824⟩,⟨783,147573952727132143617,155800315002835334890258432⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk48OK : chunk48.all valid=true := by decide +kernel

private def chunk49 : List Row := [⟨784,73795983562812424320,312129535051752070044450816⟩,⟨785,147573952864587876352,24631863574648069434638336⟩,⟨786,18446744142433222784,156178104321464906507354112⟩,⟨787,4611686018428436492,155271409956753934626324480⟩,⟨788,147862182967975612416,58481786523857686326411264⟩,⟨789,147573952591823906816,29392008989380671810043904⟩,⟨790,295156921174700589120,18133887294219437620592640⟩,⟨791,72075323662925824,697550197917641033805463552⟩,⟨792,295147905196532711426,156404777912642649477611520⟩,⟨793,36938524418570717184,2077841252462643894026240⟩,⟨794,70373072715776,3400103867666144553861120⟩,⟨795,297453748223194701824,2228956979914472540864512⟩,⟨796,304947737968511025156,251532128343568782662303744⟩,⟨797,74077458470803603458,34152154404113274185449472⟩,⟨798,2305864999446249480,21231759706981924880777216⟩,⟨799,4611969692427356160,80166893413195097147703296⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk49OK : chunk49.all valid=true := by decide +kernel

private def chunk50 : List Row := [⟨800,93098413696026148864,15942709246167922241437696⟩,⟨801,9007336693694594,3475661731392058877280256⟩,⟨802,92233720368681984000,621841218464274881739489280⟩,⟨803,295150456046463483904,5402387256402874124468224⟩,⟨804,300408109544129953792,8235807146124661252685824⟩,⟨805,5066549597569040,155460304616068720434872320⟩,⟨806,2314920577212612612,156631451503820392447868928⟩,⟨807,202914184845164806656,79109083321032296619835392⟩,⟨808,57646215967830708224,7026881326510032077979648⟩,⟨809,149339645118582358016,40423457093364163029237760⟩,⟨810,39199332256152813584,2984535617173615775055872⟩,⟨811,295580255141895340032,2342293775503344025993216⟩,⟨812,2305843009750565440,20778412524626438940262400⟩,⟨813,152780113758917230592,7026881326510032077979648⟩,⟨814,295724401116095447040,92029478018163645924507648⟩,⟨815,295147913975445913608,40801246411993734646333440⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk50OK : chunk50.all valid=true := by decide +kernel

private def chunk51 : List Row := [⟨816,36893496943512125460,157538145868531364328898560⟩,⟨817,184755671113784098832,10804774512805748248936448⟩,⟨818,92404857154387836928,8311365009850575576104960⟩,⟨819,147862185164851380226,1238922291513817161103572992⟩,⟨820,369511342501372379136,4684587551006688051986432⟩,⟨821,314747570757669226496,2482075823396285524318617600⟩,⟨822,295832452357072879616,11409237422613062836289536⟩,⟨823,147574524335723905024,160258228962664279971987456⟩,⟨824,1099512152132,2191178048051515379154944⟩,⟨825,305524199820326076448,6875765599058203431141376⟩,⟨826,516508836262957809664,42539077277689764084973568⟩,⟨827,295183938374422495232,25991905121714527256182784⟩,⟨828,480768267422128930816,88704932014223415694065664⟩,⟨829,184755671113247227908,2495600681003224188210642944⟩,⟨830,298030771890831753216,4609029687280773728567296⟩,⟨831,150024473754099253248,5969071234347231550111744⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk51OK : chunk51.all valid=true := by decide +kernel

private def chunk52 : List Row := [⟨832,145241088049807362,20929528252078267587100672⟩,⟨833,295183933976657264640,1171146887751672012996608⟩,⟨834,153338595297091125248,10804774512805748248936448⟩,⟨835,297561834579624460288,11409237422613062836289536⟩,⟨836,9223374236012249344,14960457017731036036988928⟩,⟨837,368935022233154224128,5969071234347231550111744⟩,⟨838,18446744074783359232,13373741879486835245187072⟩,⟨839,415051741658464911488,317078575125799458228404224⟩,⟨840,368943910663678328832,20476181069722781646585856⟩,⟨841,66869447267197124672,156933682958724049741545472⟩,⟨842,74545832832050135040,12618163242227692010995712⟩,⟨843,298030208945164914688,5969071234347231550111744⟩,⟨844,1297036761402212352,155800315002835334890258432⟩,⟨845,4611686018428436490,155271409956753934626324480⟩,⟨846,147736082176261754880,193881478320696153893502976⟩,⟨847,23058430092204572672,30525376945269386661330944⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk52OK : chunk52.all valid=true := by decide +kernel

private def chunk53 : List Row := [⟨848,74077458470803603457,34152154404113274185449472⟩,⟨849,110682716242071003136,625316880195666940616769536⟩,⟨850,240384133710527594528,49792632195377539133210624⟩,⟨851,72075186358190088,12315931787324034717319168⟩,⟨852,9007336693694593,3475661731392058877280256⟩,⟨853,451947551974441877504,25236326484455384021991424⟩,⟨854,304947737968511025154,251532128343568782662303744⟩,⟨855,148636388479205376,80015777685743268500865024⟩,⟨856,46261010556722348032,5969071234347231550111744⟩,⟨857,351912440365060,4080124641199373464633344⟩,⟨858,288231510023143424,12467047514775863364157440⟩,⟨859,369227615449974308864,79109083321032296619835392⟩,⟨860,36893769622396346368,42387961550237935438135296⟩,⟨861,1729382342809616384,24934095029551726728314880⟩,⟨862,1409294336,2040062320599686732316672⟩,⟨863,373547130442571841552,11938142468694463100223488⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk53OK : chunk53.all valid=true := by decide +kernel

private def chunk54 : List Row := [⟨864,2314920577212612610,156631451503820392447868928⟩,⟨865,76669420793843679264,6573534144154546137464832⟩,⟨866,47272033488761520128,12618163242227692010995712⟩,⟨867,73787011479243866112,25463000075633126992248832⟩,⟨868,288371113640100352,14733783426553293066731520⟩,⟨869,73786976432285548608,79260199048484125266673664⟩,⟨870,370087802983093370880,21080643979530096233938944⟩,⟨871,36893488147557515265,43748003097304393259679744⟩,⟨872,73786978493878243328,157538145868531364328898560⟩,⟨873,387382188497856102400,13978204789294149832540160⟩,⟨874,36893496943512125458,157538145868531364328898560⟩,⟨875,4616198414147780612,15262688472634693330665472⟩,⟨876,110684968059064549504,12353710719186991879028736⟩,⟨877,36897991747583344644,26671925895247756166955008⟩,⟨878,36929521351074512896,29920914035462072073977856⟩,⟨879,157373785928590427136,10804774512805748248936448⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk54OK : chunk54.all valid=true := by decide +kernel

private def chunk55 : List Row := [⟨880,313603656591903555584,6573534144154546137464832⟩,⟨881,161555377632848117760,156782567231272221094707200⟩,⟨882,1099512152130,2191178048051515379154944⟩,⟨883,145241088049807361,20929528252078267587100672⟩,⟨884,221360928887198973952,53797198972850998274424832⟩,⟨885,97998327908761862144,21609549025611496497872896⟩,⟨886,368934881474199552000,320063110742973074003460096⟩,⟨887,184755671113247227906,2495600681003224188210642944⟩,⟨888,78398662313267691522,161089365463649337529597952⟩,⟨889,336653360820310245376,24707421438373983758057472⟩,⟨890,576469548497108992,8538038601028318546362368⟩,⟨891,202915310710711926784,13147068288309092274929664⟩,⟨892,442868224756918780032,40423457093364163029237760⟩,⟨893,1152921526618554368,14884899154005121713569792⟩,⟨894,13981425043171704832,168040688926433455284158464⟩,⟨895,156833357821596663808,1244135784110905249419493376⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk55OK : chunk55.all valid=true := by decide +kernel

private def chunk56 : List Row := [⟨896,4611686018428436489,155271409956753934626324480⟩,⟨897,9223372036989059136,78806851866128639326158848⟩,⟨898,36893488148492845080,80166893413195097147703296⟩,⟨899,35184372105504,5780176575032445741563904⟩,⟨900,576460752303423556,1392833659923504637908353024⟩,⟨901,288793326113521665,39516762728653191148208128⟩,⟨902,239825687356733685760,160107113235212451325149184⟩,⟨903,35184439214088,3248988140214315907022848⟩,⟨904,8070732024404508672,4344577164240073596600320⟩,⟨905,304947737968511025153,251532128343568782662303744⟩,⟨906,442757887115804016704,6875765599058203431141376⟩,⟨907,73786976294838272192,43748003097304393259679744⟩,⟨908,443874779273770303744,15036014881456950360408064⟩,⟨909,221398083581507534848,12618163242227692010995712⟩,⟨910,1125934267105792,5817955506895402903273472⟩,⟨911,73786985090935422978,41556825049252877880524800⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk56OK : chunk56.all valid=true := by decide +kernel

private def chunk57 : List Row := [⟨912,18446744074246423556,155573641411657591920001024⟩,⟨913,295147905248072303620,15867151382442007918018560⟩,⟨914,37469948899722536960,58481786523857686326411264⟩,⟨915,2314920577212612609,156631451503820392447868928⟩,⟨916,295219962773394952192,174463107343136172774785024⟩,⟨917,18482772870728582144,79335756912210039590092800⟩,⟨918,549760008260,2191178048051515379154944⟩,⟨919,4503599627376648,5817955506895402903273472⟩,⟨920,157959288514764865536,8311365009850575576104960⟩,⟨921,4503599627378756,5817955506895402903273472⟩,⟨922,41505174165850685456,232340430957186544513843200⟩,⟨923,221649159264961298464,7782459963769175312171008⟩,⟨924,304371417962287988736,2342293775503344025993216⟩,⟨925,36893496943512125457,157538145868531364328898560⟩,⟨926,9232379236109549600,159804881780308794031472640⟩,⟨927,147573952589694238728,79033525457306382296416256⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk57OK : chunk57.all valid=true := by decide +kernel

private def chunk58 : List Row := [⟨928,2314850208468566024,43748003097304393259679744⟩,⟨929,151032717103496954112,638766179938879690185375744⟩,⟨930,37217888058078135296,6309081621113846005497856⟩,⟨931,304409557815187734528,6875765599058203431141376⟩,⟨932,295148468404184186880,25689673666810869962506240⟩,⟨933,1099512152129,2191178048051515379154944⟩,⟨934,9007267990995008,3475661731392058877280256⟩,⟨935,58222535982662549504,40725688548267820322914304⟩,⟨936,83028362730202464320,167436226016626140696805376⟩,⟨937,92234002118402376704,19909497091778424220942336⟩,⟨938,184755671113247227905,2495600681003224188210642944⟩,⟨939,78975123340446925056,4155682504925287788052480⟩,⟨940,405828369896488108032,22742916981500211349159936⟩,⟨941,239807743395687825408,13147068288309092274929664⟩,⟨942,18446744091157856288,156178104321464906507354112⟩,⟨943,73787015877256806528,22667359117774297025740800⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk58OK : chunk58.all valid=true := by decide +kernel

private def chunk59 : List Row := [⟨944,111833421131236245760,8084691418672832605847552⟩,⟨945,202932199209316646912,156782567231272221094707200⟩,⟨946,154491481754756464640,6573534144154546137464832⟩,⟨947,314747570758239649792,6875765599058203431141376⟩,⟨948,295147905179369604352,24631863574648069434638336⟩,⟨949,2305843563264475140,39667878456105019795046400⟩,⟨950,42658201223569604608,6875765599058203431141376⟩,⟨951,375852410501832179712,17604982248138037356658688⟩,⟨952,18023194736721928,5893513370621317226692608⟩,⟨953,148735881293538009088,1241037911698142762159308800⟩,⟨954,166025200331766366208,3551219595117973200699392⟩,⟨955,2323857682601115648,12995952560857263628091392⟩,⟨956,442724144753215012866,13411520811349792406896640⟩,⟨957,48422703193554681984,6573534144154546137464832⟩,⟨958,368970910271747915776,10804774512805748248936448⟩,⟨959,594476251398275072,29392008989380671810043904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk59OK : chunk59.all valid=true := by decide +kernel

private def chunk60 : List Row := [⟨960,74957912197954535488,348548425367642773932474368⟩,⟨961,37181718523637923872,44881371053193108110966784⟩,⟨962,149015104470434973700,2342293775503344025993216⟩,⟨963,37037612131587981440,116434668001633972388888576⟩,⟨964,462357552144364601344,36343332452164789564604416⟩,⟨965,313882879629750960136,6837986667195246269431808⟩,⟨966,180143985094819840000,99358590799577335296163840⟩,⟨967,18482772870762070048,310467262049781954929229824⟩,⟨968,148150413341979934720,1239375638696172647044087808⟩,⟨969,18446761665895597064,22214011935418811085225984⟩,⟨970,203094328795899887616,1239073407241268989750411264⟩,⟨971,442721857769033442304,2342293775503344025993216⟩,⟨972,84451500212451542016,80280230208783968632832000⟩,⟨973,147576206588513353732,80695798459276497411637248⟩,⟨974,1441156278805069888,43974676688482136229937152⟩,⟨975,1441151880758560772,13600415470664578215444480⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk60OK : chunk60.all valid=true := by decide +kernel

private def chunk61 : List Row := [⟨976,369512468126468407296,21382875434433753527615488⟩,⟨977,304371277284927078404,315680754646870043245150208⟩,⟨978,156797324626531188816,89762742106386216221933568⟩,⟨979,4503599627378754,5817955506895402903273472⟩,⟨980,2305878472758657024,155724757139109420566839296⟩,⟨981,32282365078945169408,11409237422613062836289536⟩,⟨982,1162491653815009296,80469124868098754441379840⟩,⟨983,73787046663603355648,42387961550237935438135296⟩,⟨984,259407338553720438784,89687184242660301898514432⟩,⟨985,73861285963567726592,84020344463216727642079232⟩,⟨986,36897991747583344641,26671925895247756166955008⟩,⟨987,147573953139432228352,15262688472634693330665472⟩,⟨988,83334616300956680192,11862584604968548776804352⟩,⟨989,221365573221630345218,78391283615636110547353600⟩,⟨990,577586656522010624,11635911013790805806546944⟩,⟨991,55628462597280366596,195241519867762611715047424⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk61OK : chunk61.all valid=true := by decide +kernel

private def chunk62 : List Row := [⟨992,101466099604657291264,29732019376147286265430016⟩,⟨993,2314850209005305872,40574572820815991676076032⟩,⟨994,115301157659939438596,155875872866561249213677568⟩,⟨995,18447342208035061776,310467262049781954929229824⟩,⟨996,18446814442453730305,82433629324972526850277376⟩,⟨997,4629718009122914305,80469124868098754441379840⟩,⟨998,166020731847758053408,194788172685407125774532608⟩,⟨999,18447025548694650896,23045148436403868642836480⟩,⟨1000,36029896530591746,1315462407468168370727157760⟩,⟨1001,221360929021953572880,464454188323195346057428992⟩,⟨1002,350488137400482021376,13071510424583177951510528⟩,⟨1003,55917537398362210304,40423457093364163029237760⟩,⟨1004,1266645985656832,11258121695161234189451264⟩,⟨1005,451945229814474080256,8311365009850575576104960⟩,⟨1006,525732206100722221072,319987552879247159680040960⟩,⟨1007,2305843563264475138,39667878456105019795046400⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk62OK : chunk62.all valid=true := by decide +kernel

private def chunk63 : List Row := [⟨1008,72057594037953024,3475661731392058877280256⟩,⟨1009,295147905179353415936,155800315002835334890258432⟩,⟨1010,18014398509645828,6422418416702717490626560⟩,⟨1011,36893496943512125452,157538145868531364328898560⟩,⟨1012,184755671113784098824,10804774512805748248936448⟩,⟨1013,313594719621806559232,626299132424103826821218304⟩,⟨1014,442739872236258197504,774165871735718157752467456⟩,⟨1015,92305777962585686080,329583401572438278754271232⟩,⟨1016,442722033690889687040,10804774512805748248936448⟩,⟨1017,2314850210616442880,22214011935418811085225984⟩,⟨1018,42739160463746007040,8915827919657890163458048⟩,⟨1019,152258822102048571392,317947490558647472947724288⟩,⟨1020,149015104470434973698,2342293775503344025993216⟩,⟨1021,18446744074246423553,155573641411657591920001024⟩,⟨1022,295147905248072303617,15867151382442007918018560⟩,⟨1023,451945301274139820032,15564919927538350624342016⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk63OK : chunk63.all valid=true := by decide +kernel

private def suffix63 : List Row := chunk63
private theorem suffix63OK : suffix63.all valid=true := chunk63OK

private def suffix62 : List Row := chunk62 ++ suffix63
private theorem suffix62OK : suffix62.all valid=true :=
  allAppendOK valid chunk62 suffix63 chunk62OK suffix63OK

private def suffix61 : List Row := chunk61 ++ suffix62
private theorem suffix61OK : suffix61.all valid=true :=
  allAppendOK valid chunk61 suffix62 chunk61OK suffix62OK

private def suffix60 : List Row := chunk60 ++ suffix61
private theorem suffix60OK : suffix60.all valid=true :=
  allAppendOK valid chunk60 suffix61 chunk60OK suffix61OK

private def suffix59 : List Row := chunk59 ++ suffix60
private theorem suffix59OK : suffix59.all valid=true :=
  allAppendOK valid chunk59 suffix60 chunk59OK suffix60OK

private def suffix58 : List Row := chunk58 ++ suffix59
private theorem suffix58OK : suffix58.all valid=true :=
  allAppendOK valid chunk58 suffix59 chunk58OK suffix59OK

private def suffix57 : List Row := chunk57 ++ suffix58
private theorem suffix57OK : suffix57.all valid=true :=
  allAppendOK valid chunk57 suffix58 chunk57OK suffix58OK

private def suffix56 : List Row := chunk56 ++ suffix57
private theorem suffix56OK : suffix56.all valid=true :=
  allAppendOK valid chunk56 suffix57 chunk56OK suffix57OK

private def suffix55 : List Row := chunk55 ++ suffix56
private theorem suffix55OK : suffix55.all valid=true :=
  allAppendOK valid chunk55 suffix56 chunk55OK suffix56OK

private def suffix54 : List Row := chunk54 ++ suffix55
private theorem suffix54OK : suffix54.all valid=true :=
  allAppendOK valid chunk54 suffix55 chunk54OK suffix55OK

private def suffix53 : List Row := chunk53 ++ suffix54
private theorem suffix53OK : suffix53.all valid=true :=
  allAppendOK valid chunk53 suffix54 chunk53OK suffix54OK

private def suffix52 : List Row := chunk52 ++ suffix53
private theorem suffix52OK : suffix52.all valid=true :=
  allAppendOK valid chunk52 suffix53 chunk52OK suffix53OK

private def suffix51 : List Row := chunk51 ++ suffix52
private theorem suffix51OK : suffix51.all valid=true :=
  allAppendOK valid chunk51 suffix52 chunk51OK suffix52OK

private def suffix50 : List Row := chunk50 ++ suffix51
private theorem suffix50OK : suffix50.all valid=true :=
  allAppendOK valid chunk50 suffix51 chunk50OK suffix51OK

private def suffix49 : List Row := chunk49 ++ suffix50
private theorem suffix49OK : suffix49.all valid=true :=
  allAppendOK valid chunk49 suffix50 chunk49OK suffix50OK

private def suffix48 : List Row := chunk48 ++ suffix49
private theorem suffix48OK : suffix48.all valid=true :=
  allAppendOK valid chunk48 suffix49 chunk48OK suffix49OK

private def suffix47 : List Row := chunk47 ++ suffix48
private theorem suffix47OK : suffix47.all valid=true :=
  allAppendOK valid chunk47 suffix48 chunk47OK suffix48OK

private def suffix46 : List Row := chunk46 ++ suffix47
private theorem suffix46OK : suffix46.all valid=true :=
  allAppendOK valid chunk46 suffix47 chunk46OK suffix47OK

private def suffix45 : List Row := chunk45 ++ suffix46
private theorem suffix45OK : suffix45.all valid=true :=
  allAppendOK valid chunk45 suffix46 chunk45OK suffix46OK

private def suffix44 : List Row := chunk44 ++ suffix45
private theorem suffix44OK : suffix44.all valid=true :=
  allAppendOK valid chunk44 suffix45 chunk44OK suffix45OK

private def suffix43 : List Row := chunk43 ++ suffix44
private theorem suffix43OK : suffix43.all valid=true :=
  allAppendOK valid chunk43 suffix44 chunk43OK suffix44OK

private def suffix42 : List Row := chunk42 ++ suffix43
private theorem suffix42OK : suffix42.all valid=true :=
  allAppendOK valid chunk42 suffix43 chunk42OK suffix43OK

private def suffix41 : List Row := chunk41 ++ suffix42
private theorem suffix41OK : suffix41.all valid=true :=
  allAppendOK valid chunk41 suffix42 chunk41OK suffix42OK

private def suffix40 : List Row := chunk40 ++ suffix41
private theorem suffix40OK : suffix40.all valid=true :=
  allAppendOK valid chunk40 suffix41 chunk40OK suffix41OK

private def suffix39 : List Row := chunk39 ++ suffix40
private theorem suffix39OK : suffix39.all valid=true :=
  allAppendOK valid chunk39 suffix40 chunk39OK suffix40OK

private def suffix38 : List Row := chunk38 ++ suffix39
private theorem suffix38OK : suffix38.all valid=true :=
  allAppendOK valid chunk38 suffix39 chunk38OK suffix39OK

private def suffix37 : List Row := chunk37 ++ suffix38
private theorem suffix37OK : suffix37.all valid=true :=
  allAppendOK valid chunk37 suffix38 chunk37OK suffix38OK

private def suffix36 : List Row := chunk36 ++ suffix37
private theorem suffix36OK : suffix36.all valid=true :=
  allAppendOK valid chunk36 suffix37 chunk36OK suffix37OK

private def suffix35 : List Row := chunk35 ++ suffix36
private theorem suffix35OK : suffix35.all valid=true :=
  allAppendOK valid chunk35 suffix36 chunk35OK suffix36OK

private def suffix34 : List Row := chunk34 ++ suffix35
private theorem suffix34OK : suffix34.all valid=true :=
  allAppendOK valid chunk34 suffix35 chunk34OK suffix35OK

private def suffix33 : List Row := chunk33 ++ suffix34
private theorem suffix33OK : suffix33.all valid=true :=
  allAppendOK valid chunk33 suffix34 chunk33OK suffix34OK

private def suffix32 : List Row := chunk32 ++ suffix33
private theorem suffix32OK : suffix32.all valid=true :=
  allAppendOK valid chunk32 suffix33 chunk32OK suffix33OK

private def suffix31 : List Row := chunk31 ++ suffix32
private theorem suffix31OK : suffix31.all valid=true :=
  allAppendOK valid chunk31 suffix32 chunk31OK suffix32OK

private def suffix30 : List Row := chunk30 ++ suffix31
private theorem suffix30OK : suffix30.all valid=true :=
  allAppendOK valid chunk30 suffix31 chunk30OK suffix31OK

private def suffix29 : List Row := chunk29 ++ suffix30
private theorem suffix29OK : suffix29.all valid=true :=
  allAppendOK valid chunk29 suffix30 chunk29OK suffix30OK

private def suffix28 : List Row := chunk28 ++ suffix29
private theorem suffix28OK : suffix28.all valid=true :=
  allAppendOK valid chunk28 suffix29 chunk28OK suffix29OK

private def suffix27 : List Row := chunk27 ++ suffix28
private theorem suffix27OK : suffix27.all valid=true :=
  allAppendOK valid chunk27 suffix28 chunk27OK suffix28OK

private def suffix26 : List Row := chunk26 ++ suffix27
private theorem suffix26OK : suffix26.all valid=true :=
  allAppendOK valid chunk26 suffix27 chunk26OK suffix27OK

private def suffix25 : List Row := chunk25 ++ suffix26
private theorem suffix25OK : suffix25.all valid=true :=
  allAppendOK valid chunk25 suffix26 chunk25OK suffix26OK

private def suffix24 : List Row := chunk24 ++ suffix25
private theorem suffix24OK : suffix24.all valid=true :=
  allAppendOK valid chunk24 suffix25 chunk24OK suffix25OK

private def suffix23 : List Row := chunk23 ++ suffix24
private theorem suffix23OK : suffix23.all valid=true :=
  allAppendOK valid chunk23 suffix24 chunk23OK suffix24OK

private def suffix22 : List Row := chunk22 ++ suffix23
private theorem suffix22OK : suffix22.all valid=true :=
  allAppendOK valid chunk22 suffix23 chunk22OK suffix23OK

private def suffix21 : List Row := chunk21 ++ suffix22
private theorem suffix21OK : suffix21.all valid=true :=
  allAppendOK valid chunk21 suffix22 chunk21OK suffix22OK

private def suffix20 : List Row := chunk20 ++ suffix21
private theorem suffix20OK : suffix20.all valid=true :=
  allAppendOK valid chunk20 suffix21 chunk20OK suffix21OK

private def suffix19 : List Row := chunk19 ++ suffix20
private theorem suffix19OK : suffix19.all valid=true :=
  allAppendOK valid chunk19 suffix20 chunk19OK suffix20OK

private def suffix18 : List Row := chunk18 ++ suffix19
private theorem suffix18OK : suffix18.all valid=true :=
  allAppendOK valid chunk18 suffix19 chunk18OK suffix19OK

private def suffix17 : List Row := chunk17 ++ suffix18
private theorem suffix17OK : suffix17.all valid=true :=
  allAppendOK valid chunk17 suffix18 chunk17OK suffix18OK

private def suffix16 : List Row := chunk16 ++ suffix17
private theorem suffix16OK : suffix16.all valid=true :=
  allAppendOK valid chunk16 suffix17 chunk16OK suffix17OK

private def suffix15 : List Row := chunk15 ++ suffix16
private theorem suffix15OK : suffix15.all valid=true :=
  allAppendOK valid chunk15 suffix16 chunk15OK suffix16OK

private def suffix14 : List Row := chunk14 ++ suffix15
private theorem suffix14OK : suffix14.all valid=true :=
  allAppendOK valid chunk14 suffix15 chunk14OK suffix15OK

private def suffix13 : List Row := chunk13 ++ suffix14
private theorem suffix13OK : suffix13.all valid=true :=
  allAppendOK valid chunk13 suffix14 chunk13OK suffix14OK

private def suffix12 : List Row := chunk12 ++ suffix13
private theorem suffix12OK : suffix12.all valid=true :=
  allAppendOK valid chunk12 suffix13 chunk12OK suffix13OK

private def suffix11 : List Row := chunk11 ++ suffix12
private theorem suffix11OK : suffix11.all valid=true :=
  allAppendOK valid chunk11 suffix12 chunk11OK suffix12OK

private def suffix10 : List Row := chunk10 ++ suffix11
private theorem suffix10OK : suffix10.all valid=true :=
  allAppendOK valid chunk10 suffix11 chunk10OK suffix11OK

private def suffix9 : List Row := chunk9 ++ suffix10
private theorem suffix9OK : suffix9.all valid=true :=
  allAppendOK valid chunk9 suffix10 chunk9OK suffix10OK

private def suffix8 : List Row := chunk8 ++ suffix9
private theorem suffix8OK : suffix8.all valid=true :=
  allAppendOK valid chunk8 suffix9 chunk8OK suffix9OK

private def suffix7 : List Row := chunk7 ++ suffix8
private theorem suffix7OK : suffix7.all valid=true :=
  allAppendOK valid chunk7 suffix8 chunk7OK suffix8OK

private def suffix6 : List Row := chunk6 ++ suffix7
private theorem suffix6OK : suffix6.all valid=true :=
  allAppendOK valid chunk6 suffix7 chunk6OK suffix7OK

private def suffix5 : List Row := chunk5 ++ suffix6
private theorem suffix5OK : suffix5.all valid=true :=
  allAppendOK valid chunk5 suffix6 chunk5OK suffix6OK

private def suffix4 : List Row := chunk4 ++ suffix5
private theorem suffix4OK : suffix4.all valid=true :=
  allAppendOK valid chunk4 suffix5 chunk4OK suffix5OK

private def suffix3 : List Row := chunk3 ++ suffix4
private theorem suffix3OK : suffix3.all valid=true :=
  allAppendOK valid chunk3 suffix4 chunk3OK suffix4OK

private def suffix2 : List Row := chunk2 ++ suffix3
private theorem suffix2OK : suffix2.all valid=true :=
  allAppendOK valid chunk2 suffix3 chunk2OK suffix3OK

private def suffix1 : List Row := chunk1 ++ suffix2
private theorem suffix1OK : suffix1.all valid=true :=
  allAppendOK valid chunk1 suffix2 chunk1OK suffix2OK

private def suffix0 : List Row := chunk0 ++ suffix1
private theorem suffix0OK : suffix0.all valid=true :=
  allAppendOK valid chunk0 suffix1 chunk0OK suffix1OK

private def cover (ls : List ℕ) : ℕ := (mark ls >>> 0) % 2^1024

set_option maxRecDepth 10000 in
private theorem hereHit (entries : List ℕ)
    (same : cover entries = 2^1024-1) (i : ℕ) (inside : i<1024) :
    0+i ∈ entries := by
  have test := congrArg (fun x : ℕ => x.testBit i) same
  rw [cover,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true inside] at test
  change (mark entries).testBit (0+i)=true at test
  exact (mark_mem _ _).mp test

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : cover (suffix0.map Row.offset) = 2^1024-1 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro q lo hi
  let i := q-1396703232
  have within : i<1024 := by dsimp [i]; omega
  have rel : 0+i=q-1396703232 := by dsimp [i]; omega
  have hit := hereHit (suffix0.map Row.offset) checked i within
  rw [rel] at hit
  obtain ⟨row,mem,offsetEq⟩ := List.mem_map.mp hit
  have proof := row_sound row (List.all_eq_true.mp suffix0OK row mem)
  have point : 1396703232+row.offset=q := by omega
  rw [point] at proof
  exact proof

end WitnessLedger
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := WitnessLedger.answer
