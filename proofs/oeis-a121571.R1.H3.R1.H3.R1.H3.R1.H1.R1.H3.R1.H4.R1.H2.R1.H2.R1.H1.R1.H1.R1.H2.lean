import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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


def localWeights : List ℕ := [0,4512122,7395119,8799937,15468310,19194581,27134471,29218280,30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624]

namespace FiveBand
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

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤5) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<7 by omega),Option.map_some,Option.getD_some]

def Exact (ws lo hi : List ℕ) (s : Saved) : Prop :=
  ∀ k≤5, ∀ q, limit lo k≤q → q<limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup (FourthPaged.dense 5 ws) k).testBit q

private def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 7).all fun i => decide (
    (limit t.lo i < limit t.hi i → limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i) ∧
    (i<5 → limit t.lo (i+1) < limit t.hi (i+1) → t.weight < limit t.hi (i+1) →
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
  have demand (i : ℕ) (iBound : i≤5) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have current := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have same := old k hk q (current.1.trans lower) (lt_of_lt_of_le upper current.2)
  rw [at_row _ _ _ hk,dense_step 5 _ _ _ hk]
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

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤5) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤5 := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤5) :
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
    (same : ∀ k≤5, row (unpack s) k = row (unpack t) k)
    (sound : Exact ws lo hi t) : Exact ws lo hi s := by
  intro k hk q lower upper
  rw [same k hk]
  exact sound k hk q lower upper

end FiveBand

namespace FiveBand
open FourthWindow FourthWindowCheckpoint FourthQuotientCount
private def seedLo : List ℕ := [0,0,0,0,39139046,108348670]
private def seedHi : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
private theorem good0 : Exact [] seedLo seedHi seed := init _ _

private def group1 : List Step := [⟨69209624,[0,0,0,0,39139097,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69209573,[0,0,0,0,39139155,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69209515,[0,0,0,0,39139384,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69209286,[0,0,0,0,39139579,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69209091,[0,0,0,0,39140202,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69208468,[0,0,0,0,39141983,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69206687,[0,0,0,0,39142884,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo1 : List ℕ := [0,0,0,0,39142884,108348670]
private def hi1 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1 : Saved := eval% run seed group1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge1 : run seed group1 = state1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good1 : Exact [69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo1 hi1 state1 := by
  have fit : fits seedLo seedHi group1=true := by decide +kernel
  have exactRun := run_exact group1 [] seedLo seedHi seed fit good0
  rw [edge1] at exactRun
  exact exactRun

private def group2 : List Step := [⟨69205786,[0,0,0,0,39146845,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69201825,[0,0,0,0,39150810,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69197860,[0,0,0,0,39153281,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69195389,[0,0,0,0,39159368,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69189302,[0,0,0,0,39171913,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69176757,[0,0,0,0,39189525,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69159145,[0,0,0,0,39196727,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69151943,[0,0,0,0,39222999,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69125671,[0,0,0,0,39244918,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69103752,[0,0,0,0,39257362,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo2 : List ℕ := [0,0,0,0,39257362,108348670]
private def hi2 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2 : Saved := eval% run state1 group2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge2 : run state1 group2 = state2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good2 : Exact [69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo2 hi2 state2 := by
  have fit : fits lo1 hi1 group2=true := by decide +kernel
  have exactRun := run_exact group2 [69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo1 hi1 state1 fit good1
  rw [edge2] at exactRun
  exact exactRun

private def group3 : List Step := [⟨69091308,[0,0,0,0,39301328,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69047342,[0,0,0,0,39336779,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨69011891,[0,0,0,0,39400462,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨68948208,[0,0,0,0,39507908,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨68840762,[0,0,0,0,39572621,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨68776049,[0,0,0,0,39607998,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨68740672,[0,0,0,0,39685201,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨68663469,[0,0,0,0,39727195,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨68621475,[0,0,0,0,39818400,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨68530270,[0,0,0,0,40222972,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo3 : List ℕ := [0,0,0,0,40222972,108348670]
private def hi3 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3 : Saved := eval% run state2 group3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge3 : run state2 group3 = state3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good3 : Exact [68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo3 hi3 state3 := by
  have fit : fits lo2 hi2 group3=true := by decide +kernel
  have exactRun := run_exact group3 [69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo2 hi2 state2 fit good2
  rw [edge3] at exactRun
  exact exactRun

private def group4 : List Step := [⟨68125698,[0,0,0,0,40366119,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨67982551,[0,0,0,0,40606850,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨67741820,[0,0,0,0,40694457,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨67654213,[0,0,0,0,41192721,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨67155949,[0,0,0,0,41305226,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨67043444,[0,0,0,0,41670591,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨66678079,[0,0,0,0,42080335,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨66268335,[0,0,0,0,42379854,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨65968816,[0,0,0,0,42871307,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo4 : List ℕ := [0,0,0,0,42871307,108348670]
private def hi4 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4 : Saved := eval% run state3 group4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge4 : run state3 group4 = state4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good4 : Exact [65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo4 hi4 state4 := by
  have fit : fits lo3 hi3 group4=true := by decide +kernel
  have exactRun := run_exact group4 [68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo3 hi3 state3 fit good3
  rw [edge4] at exactRun
  exact exactRun

private def group5 : List Step := [⟨65477363,[0,0,0,0,43416643,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨64932027,[0,0,0,0,43611049,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨64737621,[0,0,0,0,44684300,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo5 : List ℕ := [0,0,0,0,44684300,108348670]
private def hi5 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5 : Saved := eval% run state4 group5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge5 : run state4 group5 = state5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good5 : Exact [64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo5 hi5 state5 := by
  have fit : fits lo4 hi4 group5=true := by decide +kernel
  have exactRun := run_exact group5 [65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo4 hi4 state4 fit good4
  rw [edge5] at exactRun
  exact exactRun

private def group6 : List Step := [⟨63664370,[0,0,0,0,44920236,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨63428434,[0,0,0,0,45414613,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨62934057,[0,0,0,0,45673366,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo6 : List ℕ := [0,0,0,0,45673366,108348670]
private def hi6 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step6Rank0 : ℕ × ℕ := eval% rankPair (rankAfter state5 group6.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step6Rank0Eq : rankPair (rankAfter state5 group6.reverse 0) = step6Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step6Rank1 : ℕ × ℕ := eval% rankPair (rankAfter state5 group6.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step6Rank1Eq : rankPair (rankAfter state5 group6.reverse 1) = step6Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step6Rank2 : ℕ × ℕ := eval% rankPair (rankAfter state5 group6.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step6Rank2Eq : rankPair (rankAfter state5 group6.reverse 2) = step6Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step6Rank3 : ℕ × ℕ := eval% rankPair (rankAfter state5 group6.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step6Rank3Eq : rankPair (rankAfter state5 group6.reverse 3) = step6Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step6Rank4 : ℕ × ℕ := eval% rankPair (rankAfter state5 group6.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step6Rank4Eq : rankPair (rankAfter state5 group6.reverse 4) = step6Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step6Rank5 : ℕ × ℕ := eval% rankPair (rankAfter state5 group6.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem step6Rank5Eq : rankPair (rankAfter state5 group6.reverse 5) = step6Rank5 := by decide +kernel
private def state6 : Saved := [step6Rank0,step6Rank1,step6Rank2,step6Rank3,step6Rank4,step6Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows6 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state6) k = row (unpack (run state5 group6)) k := by
  have point : row (unpack state6) k = rankAfter state5 group6.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨step6Rank0.1,step6Rank0.2⟩ : Window) = rankAfter state5 group6.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step6Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨step6Rank1.1,step6Rank1.2⟩ : Window) = rankAfter state5 group6.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step6Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨step6Rank2.1,step6Rank2.2⟩ : Window) = rankAfter state5 group6.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step6Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨step6Rank3.1,step6Rank3.2⟩ : Window) = rankAfter state5 group6.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step6Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨step6Rank4.1,step6Rank4.2⟩ : Window) = rankAfter state5 group6.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step6Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨step6Rank5.1,step6Rank5.2⟩ : Window) = rankAfter state5 group6.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) step6Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match state5 group6 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good6 : Exact [62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo6 hi6 state6 := by
  have fit : fits lo5 hi5 group6=true := by decide +kernel
  have exactRun := run_exact group6 [64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo5 hi5 state5 fit good5
  exact transfer_rows rows6 exactRun

private def group7 : List Step := [⟨62675304,[0,0,0,0,47397867,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨60950803,[0,0,0,0,49443092,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨58905578,[0,0,0,0,50202527,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo7 : List ℕ := [0,0,0,0,50202527,108348670]
private def hi7 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state7 : Saved := [step7Rank0,step7Rank1,step7Rank2,step7Rank3,step7Rank4,step7Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows7 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state7) k = row (unpack (run state6 group7)) k := by
  have point : row (unpack state7) k = rankAfter state6 group7.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state6 group7 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good7 : Exact [58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo7 hi7 state7 := by
  have fit : fits lo6 hi6 group7=true := by decide +kernel
  have exactRun := run_exact group7 [62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo6 hi6 state6 fit good6
  exact transfer_rows rows7 exactRun

private def group8 : List Step := [⟨58146143,[0,0,0,0,50597613,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨57751057,[0,0,0,0,51419434,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨56929236,[0,0,0,0,52734072,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo8 : List ℕ := [0,0,0,0,52734072,108348670]
private def hi8 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state8 : Saved := [step8Rank0,step8Rank1,step8Rank2,step8Rank3,step8Rank4,step8Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows8 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state8) k = row (unpack (run state7 group8)) k := by
  have point : row (unpack state8) k = rankAfter state7 group8.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state7 group8 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good8 : Exact [56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo8 hi8 state8 := by
  have fit : fits lo7 hi7 group8=true := by decide +kernel
  have exactRun := run_exact group8 [58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo7 hi7 state7 fit good7
  exact transfer_rows rows8 exactRun

private def group9 : List Step := [⟨55614598,[0,0,0,523271,53194880,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨55153790,[0,0,0,4644387,55677061,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨52671609,[0,0,0,8041156,57315996,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo9 : List ℕ := [0,0,0,8041156,57315996,108348670]
private def hi9 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state9 : Saved := [step9Rank0,step9Rank1,step9Rank2,step9Rank3,step9Rank4,step9Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows9 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state9) k = row (unpack (run state8 group9)) k := by
  have point : row (unpack state9) k = rankAfter state8 group9.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state8 group9 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good9 : Exact [52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo9 hi9 state9 := by
  have fit : fits lo8 hi8 group9=true := by decide +kernel
  have exactRun := run_exact group9 [56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo8 hi8 state8 fit good8
  exact transfer_rows rows9 exactRun

private def group10 : List Step := [⟨51032674,[0,0,0,11681339,59073830,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨49274840,[0,0,0,14219797,60956179,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨47392491,[0,0,0,16933235,61612288,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo10 : List ℕ := [0,0,0,16933235,61612288,108348670]
private def hi10 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state10 : Saved := [step10Rank0,step10Rank1,step10Rank2,step10Rank3,step10Rank4,step10Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows10 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state10) k = row (unpack (run state9 group10)) k := by
  have point : row (unpack state10) k = rankAfter state9 group10.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state9 group10 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good10 : Exact [47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo10 hi10 state10 := by
  have fit : fits lo9 hi9 group10=true := by decide +kernel
  have exactRun := run_exact group10 [52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo9 hi9 state9 fit good9
  exact transfer_rows rows10 exactRun

private def group11 : List Step := [⟨46736382,[0,0,0,20438481,63669617,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨44679053,[0,0,0,22633933,65117534,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨43231136,[0,0,0,27363980,65865069,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo11 : List ℕ := [0,0,0,27363980,65865069,108348670]
private def hi11 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state11 : Saved := [step11Rank0,step11Rank1,step11Rank2,step11Rank3,step11Rank4,step11Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows11 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state11) k = row (unpack (run state10 group11)) k := by
  have point : row (unpack state11) k = rankAfter state10 group11.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state10 group11 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good11 : Exact [43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo11 hi11 state11 := by
  have fit : fits lo10 hi10 group11=true := by decide +kernel
  have exactRun := run_exact group11 [47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo10 hi10 state10 fit good10
  exact transfer_rows rows11 exactRun

private def group12 : List Step := [⟨42483601,[0,0,7419254,37649922,69847581,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨38501089,[0,0,16702063,45920343,76151011,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo12 : List ℕ := [0,0,16702063,45920343,76151011,108348670]
private def hi12 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state12 : Saved := [step12Rank0,step12Rank1,step12Rank2,step12Rank3,step12Rank4,step12Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows12 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state12) k = row (unpack (run state11 group12)) k := by
  have point : row (unpack state12) k = rankAfter state11 group12.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state11 group12 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good12 : Exact [38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo12 hi12 state12 := by
  have fit : fits lo11 hi11 group12=true := by decide +kernel
  have exactRun := run_exact group12 [43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo11 hi11 state11 fit good11
  exact transfer_rows rows12 exactRun

private def group13 : List Step := [⟨32197659,[0,2570670,21765251,48899722,78118002,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨30230668,[8533091,17333028,32801338,51995919,79130390,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo13 : List ℕ := [8533091,17333028,32801338,51995919,79130390,108348670]
private def hi13 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state13 : Saved := [step13Rank0,step13Rank1,step13Rank2,step13Rank3,step13Rank4,step13Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows13 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state13) k = row (unpack (run state12 group13)) k := by
  have point : row (unpack state13) k = rankAfter state12 group13.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state12 group13 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good13 : Exact [30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo13 hi13 state13 := by
  have fit : fits lo12 hi12 group13=true := by decide +kernel
  have exactRun := run_exact group13 [38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo12 hi12 state12 fit good12
  exact transfer_rows rows13 exactRun

private def group14 : List Step := [⟨29218280,[30356252,37751371,46551308,62019618,81214199,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨27134471,[52978601,57490723,64885842,73685779,89154089,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo14 : List ℕ := [52978601,57490723,64885842,73685779,89154089,108348670]
private def hi14 : List ℕ := [171446581,186914891,195714828,203109947,207622069,207622069]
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
private def state14 : Saved := [step14Rank0,step14Rank1,step14Rank2,step14Rank3,step14Rank4,step14Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows14 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state14) k = row (unpack (run state13 group14)) k := by
  have point : row (unpack state14) k = rankAfter state13 group14.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state13 group14 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good14 : Exact [27134471,29218280,30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo14 hi14 state14 := by
  have fit : fits lo13 hi13 group14=true := by decide +kernel
  have exactRun := run_exact group14 [30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo13 hi13 state13 fit good13
  exact transfer_rows rows14 exactRun

private def group15 : List Step := [⟨19194581,[72173182,72173182,76685304,84080423,92880360,108348670],[171446581,186914891,195714828,203109947,207622069,207622069]⟩,⟨15468310,[0,87641492,87641492,92153614,99548733,108348670],[0,186914891,195714828,203109947,207622069,207622069]⟩]
private def lo15 : List ℕ := [0,87641492,87641492,92153614,99548733,108348670]
private def hi15 : List ℕ := [0,186914891,195714828,203109947,207622069,207622069]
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
private def state15 : Saved := [step15Rank0,step15Rank1,step15Rank2,step15Rank3,step15Rank4,step15Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows15 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state15) k = row (unpack (run state14 group15)) k := by
  have point : row (unpack state15) k = rankAfter state14 group15.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state14 group15 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good15 : Exact [15468310,19194581,27134471,29218280,30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo15 hi15 state15 := by
  have fit : fits lo14 hi14 group15=true := by decide +kernel
  have exactRun := run_exact group15 [27134471,29218280,30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo14 hi14 state14 fit good14
  exact transfer_rows rows15 exactRun

private def group16 : List Step := [⟨8799937,[0,0,96441429,96441429,100953551,108348670],[0,0,195714828,203109947,207622069,207622069]⟩,⟨7395119,[0,0,0,103836548,103836548,108348670],[0,0,0,203109947,207622069,207622069]⟩]
private def lo16 : List ℕ := [0,0,0,103836548,103836548,108348670]
private def hi16 : List ℕ := [0,0,0,203109947,207622069,207622069]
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
private def state16 : Saved := [step16Rank0,step16Rank1,step16Rank2,step16Rank3,step16Rank4,step16Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows16 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state16) k = row (unpack (run state15 group16)) k := by
  have point : row (unpack state16) k = rankAfter state15 group16.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state15 group16 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good16 : Exact [7395119,8799937,15468310,19194581,27134471,29218280,30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo16 hi16 state16 := by
  have fit : fits lo15 hi15 group16=true := by decide +kernel
  have exactRun := run_exact group16 [15468310,19194581,27134471,29218280,30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo15 hi15 state15 fit good15
  exact transfer_rows rows16 exactRun

private def group17 : List Step := [⟨4512122,[0,0,0,0,108348670,108348670],[0,0,0,0,207622069,207622069]⟩,⟨0,[0,0,0,0,0,108348670],[0,0,0,0,0,207622069]⟩]
private def lo17 : List ℕ := [0,0,0,0,0,108348670]
private def hi17 : List ℕ := [0,0,0,0,0,207622069]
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
private def state17 : Saved := [step17Rank0,step17Rank1,step17Rank2,step17Rank3,step17Rank4,step17Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rows17 (k : ℕ) (hk : k ≤ 5) :
    row (unpack state17) k = row (unpack (run state16 group17)) k := by
  have point : row (unpack state17) k = rankAfter state16 group17.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match state16 group17 k hk)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem good17 : Exact localWeights lo17 hi17 state17 := by
  have fit : fits lo16 hi16 group17=true := by decide +kernel
  have exactRun := run_exact group17 [7395119,8799937,15468310,19194581,27134471,29218280,30230668,32197659,38501089,42483601,43231136,44679053,46736382,47392491,49274840,51032674,52671609,55153790,55614598,56929236,57751057,58146143,58905578,60950803,62675304,62934057,63428434,63664370,64737621,64932027,65477363,65968816,66268335,66678079,67043444,67155949,67654213,67741820,67982551,68125698,68530270,68621475,68663469,68740672,68776049,68840762,68948208,69011891,69047342,69091308,69103752,69125671,69151943,69159145,69176757,69189302,69195389,69197860,69201825,69205786,69206687,69208468,69209091,69209286,69209515,69209573,69209624] lo16 hi16 state16 fit good16
  exact transfer_rows rows17 exactRun

abbrev terminal : Window := row (unpack state17) 5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem bounds (q : ℕ) (lo : 108348670≤q) (hi : q<207622069) :
    (expanded terminal).testBit q = (lookup (FourthPaged.dense 5 localWeights) 5).testBit q :=
  good17 5 (by decide) q lo hi

end FiveBand
namespace R85AnchorCoverage
open Finset FourthQuotientCount FourthWindow
open scoped Classical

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
    simp [reaches, show start-offset+q=start+q-offset by omega]
  · simp only [if_neg before]
    by_cases reach : offset-start ≤ q
    · have within : ¬ width < offset-start := by omega
      have later : offset ≤ start+q := by omega
      simp only [if_neg within,FourthWindow.trim_bit _ _ _ hq,Nat.testBit_shiftLeft]
      have beforeEnd : start+q-offset<width := by omega
      simp [reach,later, show q-(offset-start)=start+q-offset by omega,FourthWindow.trim_bit _ _ _ beforeEnd]
    · have earlier : ¬ offset ≤ start+q := by omega
      by_cases far : width < offset-start
      · simp [far, Nat.testBit_shiftLeft, earlier]
      · simp [far,FourthWindow.trim_bit _ _ _ hq,Nat.testBit_shiftLeft,reach,earlier]


private theorem dense_at (k : ℕ) (h : k≤5) (w : ℕ) (ws : List ℕ) :
    lookup (FourthPaged.dense 5 (w::ws)) k =
      FourthPaged.denseCell w (FourthPaged.dense 5 ws) k := by
  simp [FourthPaged.dense,FourthPaged.denseUp,lookup,List.getElem?_range (show k<6 by omega)]

private theorem dense_reach (f : ℕ → ℕ) (ps : List ℕ) (nd : ps.Nodup)
    (k q : ℕ) (within : k≤5) :
    (lookup (FourthPaged.dense 5 (ps.map f)) k).testBit q=true ↔ Reach f ps.toFinset k q := by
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
        ih nd'.2 j (q-f p) (by omega : j≤5)]

open FourthExchange FourthQuotientCount.DAG.Audit.Data

private def omitIds : List ℕ := [68,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]
private theorem omitNodup : omitIds.Nodup := by decide +kernel
private theorem omitSet : omitIds.toFinset=Limits.low 69 := by decide +kernel
private theorem weightList : omitIds.map (Limits.down 69)=localWeights := by decide +kernel

private theorem omission (d : ℕ) (lo : 108348670≤d) (hi : d<207622069)
    (bit : (expanded FiveBand.terminal).testBit d=true) :
    Reach (Limits.down 69) (Limits.low 69) 5 d := by
  have dense := FiveBand.bounds d lo hi
  have proof := dense_reach (Limits.down 69) omitIds omitNodup 5 d (by decide)
  rw [weightList,omitSet] at proof
  exact proof.mp (dense.symm.trans bit)

private structure Anchor where
  delta : ℕ
  additions : List ℕ

private def soundAnchor (a : Anchor) : Bool :=
  let s := a.additions.toFinset
  decide (s ⊆ Limits.high 69 ∧ s.card=5 ∧ (∑ j ∈ s, Limits.up 69 j)=a.delta ∧
    864950318+a.delta+108348670≤1397138381 ∧ 1397556123≤864950318+a.delta+207622069)

private def shifted (v : Window) (start width : ℕ) (a : Anchor) : ℕ :=
  slice v.bits (v.offset+(864950318+a.delta)) start width

private def paint (v : Window) (start width : ℕ) : List Anchor → ℕ
  | [] => 0
  | a :: rest => shifted v start width a ||| paint v start width rest

private theorem paint_append (v : Window) (start width : ℕ) (as bs : List Anchor) :
    paint v start width (as++bs) = paint v start width as ||| paint v start width bs := by
  induction as with
  | nil => simp [paint]
  | cons a rest ih => simp only [List.cons_append,paint,ih,Nat.or_assoc]

private theorem locate (v : Window) (start width i : ℕ) (as : List Anchor)
    (bit : (paint v start width as).testBit i=true) :
    ∃ a ∈ as, (shifted v start width a).testBit i=true := by
  induction as with
  | nil => simp [paint] at bit
  | cons a rest ih =>
    rw [paint,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with here | later
    · exact ⟨a,List.mem_cons_self,here⟩
    · obtain ⟨b,member,found⟩ := ih later
      exact ⟨b,List.mem_cons_of_mem a member,found⟩

private theorem positive (q : ℕ) (lower : 1397138381≤q) (upper : q<1397556123) (a : Anchor)
    (ok : soundAnchor a=true)
    (hit : (shifted FiveBand.terminal 1397138381 417742 a).testBit (q-1397138381)=true) :
    OMA.S_oeis_a121571.Rep (240*q+85) := by
  have fields : a.additions.toFinset ⊆ Limits.high 69 ∧ a.additions.toFinset.card=5 ∧
      (∑ j ∈ a.additions.toFinset, Limits.up 69 j)=a.delta ∧
      864950318+a.delta+108348670≤1397138381 ∧ 1397556123≤864950318+a.delta+207622069 :=
    of_decide_eq_true ok
  obtain ⟨high,card,summed,left,right⟩ := fields
  have room : q-1397138381 < 417742 := by omega
  have translate := sevenWindowSlice_bit FiveBand.terminal.bits
    (FiveBand.terminal.offset+(864950318+a.delta)) 1397138381 417742 (q-1397138381) room
  change (shifted FiveBand.terminal 1397138381 417742 a).testBit (q-1397138381) = _ at translate
  rw [hit,show 1397138381+(q-1397138381)=q by omega,Nat.shiftLeft_add] at translate
  change true = ((expanded FiveBand.terminal) <<< (864950318+a.delta)).testBit q at translate
  have bit := translate.symm
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at bit
  let d := q-(864950318+a.delta)
  have dlow : 108348670≤d := by dsimp [d]; omega
  have dhigh : d<207622069 := by dsimp [d]; omega
  obtain ⟨s,inside,size,total⟩ := omission d dlow dhigh bit.2
  have boundOK : Limits.checkBounds 69 10 (1397556123-1)=true := by decide +kernel
  have base : Limits.initial 69=864950318 := by decide +kernel
  have indexed := (Limits.bounded 69 10 (1397556123-1) q boundOK (by omega)).mpr
    ⟨s,inside,a.additions.toFinset,high,size.trans card.symm,by omega,by
      rw [base,total,summed]
      dsimp [d]
      omega⟩
  have witness := (MixedRowPackage.index_iff 69 q).mpr indexed
  change FourthRep.BRep (240*q+85)
  have within : 240*q+85≤FourthRep.B := by change 240*q+85≤340250525752; omega
  exact (FourthRep.rep_iff within).mpr ⟨16,by decide,69,by decide,q,
    by change q≤1417710523; omega,by omega,witness⟩

private def mark : List ℕ → ℕ
  | [] => 0
  | j :: rest => (1 <<< j) ||| mark rest

private theorem mark_mem (xs : List ℕ) (i : ℕ) : (mark xs).testBit i=true ↔ i∈xs := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,List.mem_cons]
    exact or_congr (by omega) Iff.rfl


private def anchor0 : List Anchor := [⟨324983736,[69,70,77,85,87]⟩,⟨325770249,[69,70,81,83,86]⟩,⟨326590208,[69,70,80,84,85]⟩,⟨327033393,[69,70,78,79,90]⟩,⟨327189861,[69,70,79,84,86]⟩,⟨327251179,[69,70,77,80,90]⟩,⟨327309354,[69,70,77,83,88]⟩,⟨327453350,[69,70,78,85,87]⟩,⟨327744282,[69,70,77,81,89]⟩,⟨327849914,[69,70,77,78,91]⟩,⟨328075625,[69,70,79,81,88]⟩,⟨328201055,[69,70,82,83,85]⟩,⟨328270789,[69,70,77,86,87]⟩,⟨329720793,[69,70,78,80,90]⟩,⟨329778968,[69,70,78,83,88]⟩,⟨329877261,[69,70,80,84,86]⟩,⟨330213896,[69,70,78,81,89]⟩,⟨330299812,[69,71,77,85,87]⟩,⟨330740403,[69,70,78,86,87]⟩,⟨330763025,[69,70,80,81,88]⟩,⟨331086325,[69,71,81,83,86]⟩,⟨331488108,[69,70,82,83,86]⟩,⟨331906284,[69,71,80,84,85]⟩,⟨332349469,[69,71,78,79,90]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor0OK : anchor0.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor0Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor0MaskEq : paint FiveBand.terminal 1397138381 417742 anchor0 = anchor0Mask := by decide +kernel

private def anchor1 : List Anchor := [⟨332473348,[69,70,81,83,87]⟩,⟨332505937,[69,71,79,84,86]⟩,⟨332567255,[69,71,77,80,90]⟩,⟨332625430,[69,71,77,83,88]⟩,⟨332769426,[69,71,78,85,87]⟩,⟨333060358,[69,71,77,81,89]⟩,⟨333165990,[69,71,77,78,91]⟩,⟨333391701,[69,71,79,81,88]⟩,⟨333462141,[69,70,77,82,89]⟩,⟨333517131,[69,71,82,83,85]⟩,⟨333586865,[69,71,77,86,87]⟩,⟨333636822,[69,70,79,85,86]⟩,⟨333793484,[69,70,79,82,88]⟩,⟨333892960,[69,70,79,84,87]⟩,⟨333987003,[69,72,77,85,87]⟩,⟨334773516,[69,72,81,83,86]⟩,⟨334811889,[69,70,79,80,89]⟩,⟨334878786,[69,70,81,84,85]⟩,⟨335036869,[69,71,78,80,90]⟩,⟨335095044,[69,71,78,83,88]⟩,⟨335193337,[69,71,80,84,86]⟩,⟨335365445,[70,71,77,85,87]⟩,⟨335529972,[69,71,78,81,89]⟩,⟨335539757,[69,70,77,81,90]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor1OK : anchor1.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor1Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor1MaskEq : paint FiveBand.terminal 1397138381 417742 anchor1 = anchor1Mask := by decide +kernel

private def anchor2 : List Anchor := [⟨335593475,[69,72,80,84,85]⟩,⟨335931755,[69,70,78,82,89]⟩,⟨336036660,[69,72,78,79,90]⟩,⟨336056479,[69,71,78,86,87]⟩,⟨336079101,[69,71,80,81,88]⟩,⟨336151958,[70,71,81,83,86]⟩,⟨336193128,[69,72,79,84,86]⟩,⟨336233481,[69,70,77,78,92]⟩,⟨336254446,[69,72,77,80,90]⟩,⟨336312621,[69,72,77,83,88]⟩,⟨336324222,[69,70,80,85,86]⟩,⟨336456617,[69,72,78,85,87]⟩,⟨336480884,[69,70,80,82,88]⟩,⟨336580360,[69,70,80,84,87]⟩,⟨336747549,[69,72,77,81,89]⟩,⟨336804184,[69,71,82,83,86]⟩,⟨336853181,[69,72,77,78,91]⟩,⟨336971917,[70,71,80,84,85]⟩,⟨337078892,[69,72,79,81,88]⟩,⟨337204322,[69,72,82,83,85]⟩,⟨337274056,[69,72,77,86,87]⟩,⟨337415102,[70,71,78,79,90]⟩,⟨337571570,[70,71,79,84,86]⟩,⟨337632888,[70,71,77,80,90]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor2OK : anchor2.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor2Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor2MaskEq : paint FiveBand.terminal 1397138381 417742 anchor2 = anchor2Mask := by decide +kernel

private def anchor3 : List Anchor := [⟨337691063,[70,71,77,83,88]⟩,⟨337789424,[69,71,81,83,87]⟩,⟨337835059,[70,71,78,85,87]⟩,⟨338009371,[69,70,78,81,90]⟩,⟨338125991,[70,71,77,81,89]⟩,⟨338165839,[69,70,81,84,86]⟩,⟨338191207,[69,70,82,83,87]⟩,⟨338231623,[70,71,77,78,91]⟩,⟨338457334,[70,71,79,81,88]⟩,⟨338582764,[70,71,82,83,85]⟩,⟨338652498,[70,71,77,86,87]⟩,⟨338724060,[69,72,78,80,90]⟩,⟨338778217,[69,71,77,82,89]⟩,⟨338782235,[69,72,78,83,88]⟩,⟨338880528,[69,72,80,84,86]⟩,⟨338952898,[69,71,79,85,86]⟩,⟨339052636,[70,72,77,85,87]⟩,⟨339109560,[69,71,79,82,88]⟩,⟨339209036,[69,71,79,84,87]⟩,⟨339217163,[69,72,78,81,89]⟩,⟨339704944,[69,70,77,84,88]⟩,⟨339738596,[69,73,77,85,87]⟩,⟨339743670,[69,72,78,86,87]⟩,⟨339766292,[69,72,80,81,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor3OK : anchor3.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor3Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor3MaskEq : paint FiveBand.terminal 1397138381 417742 anchor3 = anchor3Mask := by decide +kernel

private def anchor4 : List Anchor := [⟨339839149,[70,72,81,83,86]⟩,⟨340102502,[70,71,78,80,90]⟩,⟨340127965,[69,71,79,80,89]⟩,⟨340160677,[70,71,78,83,88]⟩,⟨340194862,[69,71,81,84,85]⟩,⟨340258970,[70,71,80,84,86]⟩,⟨340339921,[69,70,79,85,87]⟩,⟨340491375,[69,72,82,83,86]⟩,⟨340525109,[69,73,81,83,86]⟩,⟨340595605,[70,71,78,81,89]⟩,⟨340596645,[69,70,82,84,85]⟩,⟨340659108,[70,72,80,84,85]⟩,⟨340736485,[69,70,77,79,91]⟩,⟨340855833,[69,71,77,81,90]⟩,⟨341102293,[70,72,78,79,90]⟩,⟨341122112,[70,71,78,86,87]⟩,⟨341144734,[70,71,80,81,88]⟩,⟨341247831,[69,71,78,82,89]⟩,⟨341257616,[69,70,77,82,90]⟩,⟨341258761,[70,72,79,84,86]⟩,⟨341320079,[70,72,77,80,90]⟩,⟨341345068,[69,73,80,84,85]⟩,⟨341378254,[70,72,77,83,88]⟩,⟨341476615,[69,72,81,83,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor4OK : anchor4.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor4Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor4MaskEq : paint FiveBand.terminal 1397138381 417742 anchor4 = anchor4Mask := by decide +kernel

private def anchor5 : List Anchor := [⟨341522250,[70,72,78,85,87]⟩,⟨341549557,[69,71,77,78,92]⟩,⟨341640298,[69,71,80,85,86]⟩,⟨341788253,[69,73,78,79,90]⟩,⟨341796960,[69,71,80,82,88]⟩,⟨341813182,[70,72,77,81,89]⟩,⟨341869817,[70,71,82,83,86]⟩,⟨341896436,[69,71,80,84,87]⟩,⟨341918814,[70,72,77,78,91]⟩,⟨341944721,[69,73,79,84,86]⟩,⟨342006039,[69,73,77,80,90]⟩,⟨342064214,[69,73,77,83,88]⟩,⟨342144525,[70,72,79,81,88]⟩,⟨342174558,[69,70,78,84,88]⟩,⟨342208210,[69,73,78,85,87]⟩,⟨342269955,[70,72,82,83,85]⟩,⟨342334196,[69,70,77,83,89]⟩,⟨342339689,[70,72,77,86,87]⟩,⟨342465408,[69,72,77,82,89]⟩,⟨342499142,[69,73,77,81,89]⟩,⟨342604774,[69,73,77,78,91]⟩,⟨342607364,[69,70,79,80,90]⟩,⟨342640089,[69,72,79,85,86]⟩,⟨342665539,[69,70,79,83,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor5OK : anchor5.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor5Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor5MaskEq : paint FiveBand.terminal 1397138381 417742 anchor5 = anchor5Mask := by decide +kernel

private def anchor6 : List Anchor := [⟨342796751,[69,72,79,82,88]⟩,⟨342830485,[69,73,79,81,88]⟩,⟨342855057,[70,71,81,83,87]⟩,⟨342896227,[69,72,79,84,87]⟩,⟨342955915,[69,73,82,83,85]⟩,⟨343025649,[69,73,77,86,87]⟩,⟨343027321,[69,70,80,85,87]⟩,⟨343100467,[69,70,79,81,89]⟩,⟨343206099,[69,70,78,79,91]⟩,⟨343325447,[69,71,78,81,90]⟩,⟨343423885,[69,70,77,80,91]⟩,⟨343481915,[69,71,81,84,86]⟩,⟨343507283,[69,71,82,83,87]⟩,⟨343626974,[69,70,79,86,87]⟩,⟨343727230,[69,70,78,82,90]⟩,⟨343789693,[70,72,78,80,90]⟩,⟨343815156,[69,72,79,80,89]⟩,⟨343843850,[70,71,77,82,89]⟩,⟨343847868,[70,72,78,83,88]⟩,⟨343882053,[69,72,81,84,85]⟩,⟨343883698,[69,70,82,84,86]⟩,⟨343946161,[70,72,80,84,86]⟩,⟨344018531,[70,71,79,85,86]⟩,⟨344175193,[70,71,79,82,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor6OK : anchor6.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor6Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor6MaskEq : paint FiveBand.terminal 1397138381 417742 anchor6 = anchor6Mask := by decide +kernel

private def anchor7 : List Anchor := [⟨344274669,[70,71,79,84,87]⟩,⟨344282796,[70,72,78,81,89]⟩,⟨344368712,[71,72,77,85,87]⟩,⟨344475653,[69,73,78,80,90]⟩,⟨344533828,[69,73,78,83,88]⟩,⟨344543024,[69,72,77,81,90]⟩,⟨344612800,[69,70,81,85,86]⟩,⟨344632121,[69,73,80,84,86]⟩,⟨344769462,[69,70,81,82,88]⟩,⟨344803810,[69,70,78,83,89]⟩,⟨344804229,[70,73,77,85,87]⟩,⟨344809303,[70,72,78,86,87]⟩,⟨344831925,[70,72,80,81,88]⟩,⟨344868938,[69,70,81,84,87]⟩,⟨344935022,[69,72,78,82,89]⟩,⟨344968756,[69,73,78,81,89]⟩,⟨345021020,[69,71,77,84,88]⟩,⟨345155225,[71,72,81,83,86]⟩,⟨345193598,[70,71,79,80,89]⟩,⟨345236748,[69,72,77,78,92]⟩,⟨345260495,[70,71,81,84,85]⟩,⟨345327489,[69,72,80,85,86]⟩,⟨345352939,[69,70,80,83,88]⟩,⟨345484151,[69,72,80,82,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor7OK : anchor7.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor7Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor7MaskEq : paint FiveBand.terminal 1397138381 417742 anchor7 = anchor7Mask := by decide +kernel

private def anchor8 : List Anchor := [⟨345495263,[69,73,78,86,87]⟩,⟨345517885,[69,73,80,81,88]⟩,⟨345557008,[70,72,82,83,86]⟩,⟨345583627,[69,72,80,84,87]⟩,⟨345590742,[70,73,81,83,86]⟩,⟨345655997,[69,71,79,85,87]⟩,⟨345787867,[69,70,80,81,89]⟩,⟨345893499,[69,70,78,80,91]⟩,⟨345912721,[69,71,82,84,85]⟩,⟨345921466,[70,71,77,81,90]⟩,⟨345975184,[71,72,80,84,85]⟩,⟨346052561,[69,71,77,79,91]⟩,⟨346151905,[69,70,77,85,88]⟩,⟨346242968,[69,73,82,83,86]⟩,⟨346313464,[70,71,78,82,89]⟩,⟨346314374,[69,70,80,86,87]⟩,⟨346410701,[70,73,80,84,85]⟩,⟨346418369,[71,72,78,79,90]⟩,⟨346542248,[70,72,81,83,87]⟩,⟨346573692,[69,71,77,82,90]⟩,⟨346574837,[71,72,79,84,86]⟩,⟨346615190,[70,71,77,78,92]⟩,⟨346636155,[71,72,77,80,90]⟩,⟨346694330,[71,72,77,83,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor8OK : anchor8.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor8Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor8MaskEq : paint FiveBand.terminal 1397138381 417742 anchor8 = anchor8Mask := by decide +kernel

private def anchor9 : List Anchor := [⟨346705931,[70,71,80,85,86]⟩,⟨346838326,[71,72,78,85,87]⟩,⟨346853886,[70,73,78,79,90]⟩,⟨346862593,[70,71,80,82,88]⟩,⟨346962069,[70,71,80,84,87]⟩,⟨347010354,[70,73,79,84,86]⟩,⟨347012638,[69,72,78,81,90]⟩,⟨347071672,[70,73,77,80,90]⟩,⟨347129258,[71,72,77,81,89]⟩,⟨347129847,[70,73,77,83,88]⟩,⟨347169106,[69,72,81,84,86]⟩,⟨347194474,[69,72,82,83,87]⟩,⟨347228208,[69,73,81,83,87]⟩,⟨347234890,[71,72,77,78,91]⟩,⟨347273843,[70,73,78,85,87]⟩,⟨347460601,[71,72,79,81,88]⟩,⟨347490634,[69,71,78,84,88]⟩,⟨347531041,[70,72,77,82,89]⟩,⟨347564775,[70,73,77,81,89]⟩,⟨347586031,[71,72,82,83,85]⟩,⟨347650272,[69,71,77,83,89]⟩,⟨347655765,[71,72,77,86,87]⟩,⟨347670407,[70,73,77,78,91]⟩,⟨347705722,[70,72,79,85,86]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor9OK : anchor9.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor9Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor9
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor9MaskEq : paint FiveBand.terminal 1397138381 417742 anchor9 = anchor9Mask := by decide +kernel

private def anchor10 : List Anchor := [⟨347832562,[69,74,77,85,87]⟩,⟨347862384,[70,72,79,82,88]⟩,⟨347896118,[70,73,79,81,88]⟩,⟨347923440,[69,71,79,80,90]⟩,⟨347961860,[70,72,79,84,87]⟩,⟨347981615,[69,71,79,83,88]⟩,⟨348021548,[70,73,82,83,85]⟩,⟨348091282,[70,73,77,86,87]⟩,⟨348217001,[69,73,77,82,89]⟩,⟨348343397,[69,71,80,85,87]⟩,⟨348391080,[70,71,78,81,90]⟩,⟨348391682,[69,73,79,85,86]⟩,⟨348416543,[69,71,79,81,89]⟩,⟨348522175,[69,71,78,79,91]⟩,⟨348547548,[70,71,81,84,86]⟩,⟨348548344,[69,73,79,82,88]⟩,⟨348572916,[70,71,82,83,87]⟩,⟨348619075,[69,74,81,83,86]⟩,⟨348621519,[69,70,78,85,88]⟩,⟨348647820,[69,73,79,84,87]⟩,⟨348708211,[69,72,77,84,88]⟩,⟨348739961,[69,71,77,80,91]⟩,⟨348818326,[69,70,79,82,89]⟩,⟨348880789,[70,72,79,80,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor10OK : anchor10.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor10Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor10MaskEq : paint FiveBand.terminal 1397138381 417742 anchor10 = anchor10Mask := by decide +kernel

private def anchor11 : List Anchor := [⟨348943050,[69,71,79,86,87]⟩,⟨348947686,[70,72,81,84,85]⟩,⟨349043306,[69,71,78,82,90]⟩,⟨349105769,[71,72,78,80,90]⟩,⟨349120052,[69,70,77,79,92]⟩,⟨349163944,[71,72,78,83,88]⟩,⟨349189358,[69,70,77,78,93]⟩,⟨349199774,[69,71,82,84,86]⟩,⟨349262237,[71,72,80,84,86]⟩,⟨349343188,[69,72,79,85,87]⟩,⟨349438958,[69,70,77,86,88]⟩,⟨349439034,[69,74,80,84,85]⟩,⟨349468700,[69,70,83,84,85]⟩,⟨349541286,[70,73,78,80,90]⟩,⟨349566749,[69,73,79,80,89]⟩,⟨349598872,[71,72,78,81,89]⟩,⟨349599461,[70,73,78,83,88]⟩,⟨349599912,[69,72,82,84,85]⟩,⟨349608657,[70,72,77,81,90]⟩,⟨349633646,[69,73,81,84,85]⟩,⟨349697754,[70,73,80,84,86]⟩,⟨349739752,[69,72,77,79,91]⟩,⟨349882219,[69,74,78,79,90]⟩,⟨349928876,[69,71,81,85,86]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor11OK : anchor11.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor11Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor11MaskEq : paint FiveBand.terminal 1397138381 417742 anchor11 = anchor11Mask := by decide +kernel

private def anchor12 : List Anchor := [⟨350000655,[70,72,78,82,89]⟩,⟨350034389,[70,73,78,81,89]⟩,⟨350038687,[69,74,79,84,86]⟩,⟨350085538,[69,71,81,82,88]⟩,⟨350086653,[70,71,77,84,88]⟩,⟨350100005,[69,74,77,80,90]⟩,⟨350119886,[69,71,78,83,89]⟩,⟨350120305,[71,73,77,85,87]⟩,⟨350125379,[71,72,78,86,87]⟩,⟨350129671,[69,70,77,83,90]⟩,⟨350148001,[71,72,80,81,88]⟩,⟨350158180,[69,74,77,83,88]⟩,⟨350185014,[69,71,81,84,87]⟩,⟨350260883,[69,72,77,82,90]⟩,⟨350294617,[69,73,77,81,90]⟩,⟨350302176,[69,74,78,85,87]⟩,⟨350302381,[70,72,77,78,92]⟩,⟨350330659,[69,70,82,85,86]⟩,⟨350393122,[70,72,80,85,86]⟩,⟨350549784,[70,72,80,82,88]⟩,⟨350560896,[70,73,78,86,87]⟩,⟨350583518,[70,73,80,81,88]⟩,⟨350586797,[69,70,82,84,87]⟩,⟨350593108,[69,74,77,81,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor12OK : anchor12.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor12Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor12MaskEq : paint FiveBand.terminal 1397138381 417742 anchor12 = anchor12Mask := by decide +kernel

private def anchor13 : List Anchor := [⟨350649260,[70,72,80,84,87]⟩,⟨350669015,[69,71,80,83,88]⟩,⟨350686615,[69,73,78,82,89]⟩,⟨350698740,[69,74,77,78,91]⟩,⟨350721630,[70,71,79,85,87]⟩,⟨350873084,[71,72,82,83,86]⟩,⟨350895942,[69,70,79,81,90]⟩,⟨350906818,[71,73,81,83,86]⟩,⟨350924451,[69,74,79,81,88]⟩,⟨350978354,[70,71,82,84,85]⟩,⟨350988341,[69,73,77,78,92]⟩,⟨351049881,[69,74,82,83,85]⟩,⟨351079082,[69,73,80,85,86]⟩,⟨351103943,[69,71,80,81,89]⟩,⟨351118194,[70,71,77,79,91]⟩,⟨351119615,[69,74,77,86,87]⟩,⟨351177825,[69,72,78,84,88]⟩,⟨351209575,[69,71,78,80,91]⟩,⟨351235744,[69,73,80,82,88]⟩,⟨351308601,[70,73,82,83,86]⟩,⟨351315899,[69,70,81,85,87]⟩,⟨351335220,[69,73,80,84,87]⟩,⟨351337463,[69,72,77,83,89]⟩,⟨351467981,[69,71,77,85,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor13OK : anchor13.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor13Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor13MaskEq : paint FiveBand.terminal 1397138381 417742 anchor13 = anchor13Mask := by decide +kernel

private def anchor14 : List Anchor := [⟨351505726,[69,70,80,82,89]⟩,⟨351589666,[69,70,78,79,92]⟩,⟨351610631,[69,72,79,80,90]⟩,⟨351630450,[69,71,80,86,87]⟩,⟨351639325,[70,71,77,82,90]⟩,⟨351668806,[69,72,79,83,88]⟩,⟨351712463,[69,70,77,81,91]⟩,⟨351726777,[71,73,80,84,85]⟩,⟨351807452,[69,70,77,80,92]⟩,⟨351858324,[71,72,81,83,87]⟩,⟨351908572,[69,70,78,86,88]⟩,⟨352030588,[69,72,80,85,87]⟩,⟨352067415,[69,75,77,85,87]⟩,⟨352078271,[70,72,78,81,90]⟩,⟨352103734,[69,72,79,81,89]⟩,⟨352169962,[71,73,78,79,90]⟩,⟨352209366,[69,72,78,79,91]⟩,⟨352234739,[70,72,81,84,86]⟩,⟨352260107,[70,72,82,83,87]⟩,⟨352293841,[70,73,81,83,87]⟩,⟨352326430,[71,73,79,84,86]⟩,⟨352387748,[71,73,77,80,90]⟩,⟨352427152,[69,72,77,80,91]⟩,⟨352445923,[71,73,77,83,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor14OK : anchor14.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor14Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor14MaskEq : paint FiveBand.terminal 1397138381 417742 anchor14 = anchor14Mask := by decide +kernel

private def anchor15 : List Anchor := [⟨352556267,[70,71,78,84,88]⟩,⟨352569619,[69,74,78,80,90]⟩,⟨352589919,[71,73,78,85,87]⟩,⟨352599285,[69,70,78,83,90]⟩,⟨352627794,[69,74,78,83,88]⟩,⟨352630241,[69,72,79,86,87]⟩,⟨352715905,[70,71,77,83,89]⟩,⟨352726087,[69,74,80,84,86]⟩,⟨352730497,[69,72,78,82,90]⟩,⟨352755753,[69,70,83,84,86]⟩,⟨352764231,[69,73,78,81,90]⟩,⟨352847117,[71,72,77,82,89]⟩,⟨352853928,[69,75,81,83,86]⟩,⟨352880851,[71,73,77,81,89]⟩,⟨352886965,[69,72,82,84,86]⟩,⟨352898195,[70,74,77,85,87]⟩,⟨352920699,[69,73,81,84,86]⟩,⟨352946067,[69,73,82,83,87]⟩,⟨352986483,[71,73,77,78,91]⟩,⟨352989073,[70,71,79,80,90]⟩,⟨353021798,[71,72,79,85,86]⟩,⟨353047248,[70,71,79,83,88]⟩,⟨353062722,[69,74,78,81,89]⟩,⟨353178460,[71,72,79,82,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor15OK : anchor15.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor15Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor15MaskEq : paint FiveBand.terminal 1397138381 417742 anchor15 = anchor15Mask := by decide +kernel

private def anchor16 : List Anchor := [⟨353212194,[71,73,79,81,88]⟩,⟨353277936,[71,72,79,84,87]⟩,⟨353282634,[70,73,77,82,89]⟩,⟨353337624,[71,73,82,83,85]⟩,⟨353407358,[71,73,77,86,87]⟩,⟨353409030,[70,71,80,85,87]⟩,⟨353457315,[70,73,79,85,86]⟩,⟨353482176,[70,71,79,81,89]⟩,⟨353583342,[69,70,80,81,90]⟩,⟨353587808,[70,71,78,79,91]⟩,⟨353589229,[69,74,78,86,87]⟩,⟨353611851,[69,74,80,81,88]⟩,⟨353613977,[70,73,79,82,88]⟩,⟨353616067,[69,72,81,85,86]⟩,⟨353641517,[69,70,81,83,88]⟩,⟨353673887,[69,75,80,84,85]⟩,⟨353684708,[70,74,81,83,86]⟩,⟨353713453,[70,73,79,84,87]⟩,⟨353772729,[69,72,81,82,88]⟩,⟨353773844,[70,72,77,84,88]⟩,⟨353805594,[70,71,77,80,91]⟩,⟨353807077,[69,72,78,83,89]⟩,⟨353807496,[72,73,77,85,87]⟩,⟨353872205,[69,72,81,84,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor16OK : anchor16.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor16Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor16MaskEq : paint FiveBand.terminal 1397138381 417742 anchor16 = anchor16Mask := by decide +kernel

private def anchor17 : List Anchor := [⟨353937595,[69,71,78,85,88]⟩,⟨354008683,[70,71,79,86,87]⟩,⟨354108939,[70,71,78,82,90]⟩,⟨354117072,[69,75,78,79,90]⟩,⟨354134402,[69,71,79,82,89]⟩,⟨354182077,[69,70,78,81,91]⟩,⟨354196865,[71,72,79,80,89]⟩,⟨354263762,[71,72,81,84,85]⟩,⟨354265407,[70,71,82,84,86]⟩,⟨354273540,[69,75,79,84,86]⟩,⟨354277066,[69,70,78,80,92]⟩,⟨354334858,[69,75,77,80,90]⟩,⟨354336934,[69,74,82,83,86]⟩,⟨354356206,[69,72,80,83,88]⟩,⟨354393033,[69,75,77,83,88]⟩,⟨354408821,[70,72,79,85,87]⟩,⟨354436128,[69,71,77,79,92]⟩,⟨354459804,[69,73,77,84,88]⟩,⟨354504667,[70,74,80,84,85]⟩,⟨354505434,[69,71,77,78,93]⟩,⟨354537029,[69,75,78,85,87]⟩,⟨354594009,[72,73,81,83,86]⟩,⟨354602952,[69,70,81,86,87]⟩,⟨354632382,[70,73,79,80,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor17OK : anchor17.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor17Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor17MaskEq : paint FiveBand.terminal 1397138381 417742 anchor17 = anchor17Mask := by decide +kernel

private def anchor18 : List Anchor := [⟨354665545,[70,72,82,84,85]⟩,⟨354699279,[70,73,81,84,85]⟩,⟨354729786,[69,70,77,84,89]⟩,⟨354755034,[69,71,77,86,88]⟩,⟨354784776,[69,71,83,84,85]⟩,⟨354791134,[69,72,80,81,89]⟩,⟨354805385,[70,72,77,79,91]⟩,⟨354827961,[69,75,77,81,89]⟩,⟨354857362,[71,73,78,80,90]⟩,⟨354896766,[69,72,78,80,91]⟩,⟨354915537,[71,73,78,83,88]⟩,⟨354924733,[71,72,77,81,90]⟩,⟨354933593,[69,75,77,78,91]⟩,⟨354947852,[70,74,78,79,90]⟩,⟨354994509,[70,71,81,85,86]⟩,⟨355013830,[71,73,80,84,86]⟩,⟨355061129,[69,70,79,84,88]⟩,⟨355094781,[69,73,79,85,87]⟩,⟨355104320,[70,74,79,84,86]⟩,⟨355151171,[70,71,81,82,88]⟩,⟨355155172,[69,72,77,85,88]⟩,⟨355159304,[69,75,79,81,88]⟩,⟨355165638,[70,74,77,80,90]⟩,⟨355185519,[70,71,78,83,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor18OK : anchor18.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor18Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor18MaskEq : paint FiveBand.terminal 1397138381 417742 anchor18 = anchor18Mask := by decide +kernel

private def anchor19 : List Anchor := [⟨355223813,[70,74,77,83,88]⟩,⟨355250647,[70,71,81,84,87]⟩,⟨355284734,[69,75,82,83,85]⟩,⟨355316731,[71,72,78,82,89]⟩,⟨355317641,[69,72,80,86,87]⟩,⟨355322174,[69,74,81,83,87]⟩,⟨355326516,[70,72,77,82,90]⟩,⟨355350465,[71,73,78,81,89]⟩,⟨355351505,[69,73,82,84,85]⟩,⟨355354468,[69,75,77,86,87]⟩,⟨355360250,[70,73,77,81,90]⟩,⟨355367809,[70,74,78,85,87]⟩,⟨355413968,[72,73,80,84,85]⟩,⟨355445747,[69,71,77,83,90]⟩,⟨355491345,[69,73,77,79,91]⟩,⟨355618457,[71,72,77,78,92]⟩,⟨355646735,[69,71,82,85,86]⟩,⟨355658741,[70,74,77,81,89]⟩,⟨355709198,[71,72,80,85,86]⟩,⟨355734648,[70,71,80,83,88]⟩,⟨355752248,[70,73,78,82,89]⟩,⟨355764373,[70,74,77,78,91]⟩,⟨355857153,[72,73,78,79,90]⟩,⟨355865860,[71,72,80,82,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor19OK : anchor19.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor19Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor19
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor19MaskEq : paint FiveBand.terminal 1397138381 417742 anchor19 = anchor19Mask := by decide +kernel

private def anchor20 : List Anchor := [⟨355876972,[71,73,78,86,87]⟩,⟨355899594,[71,73,80,81,88]⟩,⟨355902873,[69,71,82,84,87]⟩,⟨355965336,[71,72,80,84,87]⟩,⟨355990084,[70,74,79,81,88]⟩,⟨356012476,[69,73,77,82,90]⟩,⟨356013621,[72,73,79,84,86]⟩,⟨356053974,[70,73,77,78,92]⟩,⟨356074939,[72,73,77,80,90]⟩,⟨356115514,[70,74,82,83,85]⟩,⟨356133114,[72,73,77,83,88]⟩,⟨356142057,[69,70,77,87,88]⟩,⟨356144715,[70,73,80,85,86]⟩,⟨356169576,[70,71,80,81,89]⟩,⟨356185248,[70,74,77,86,87]⟩,⟨356212018,[69,71,79,81,90]⟩,⟨356243458,[70,72,78,84,88]⟩,⟨356275208,[70,71,78,80,91]⟩,⟨356277110,[72,73,78,85,87]⟩,⟨356301377,[70,73,80,82,88]⟩,⟨356310967,[69,74,77,82,89]⟩,⟨356400853,[70,73,80,84,87]⟩,⟨356403096,[70,72,77,83,89]⟩,⟨356485648,[69,74,79,85,86]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor20OK : anchor20.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor20Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor20
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor20MaskEq : paint FiveBand.terminal 1397138381 417742 anchor20 = anchor20Mask := by decide +kernel

private def anchor21 : List Anchor := [⟨356533614,[70,71,77,85,88]⟩,⟨356568042,[72,73,77,81,89]⟩,⟨356613801,[69,70,79,82,90]⟩,⟨356624677,[71,73,82,83,86]⟩,⟨356631975,[69,71,81,85,87]⟩,⟨356642310,[69,74,79,82,88]⟩,⟨356673674,[72,73,77,78,91]⟩,⟨356676264,[70,72,79,80,90]⟩,⟨356696083,[70,71,80,86,87]⟩,⟨356734439,[70,72,79,83,88]⟩,⟨356741786,[69,74,79,84,87]⟩,⟨356804472,[69,75,78,80,90]⟩,⟨356821802,[69,71,80,82,89]⟩,⟨356862647,[69,75,78,83,88]⟩,⟨356899385,[72,73,79,81,88]⟩,⟨356905742,[69,71,78,79,92]⟩,⟨356929418,[69,73,78,84,88]⟩,⟨356960940,[69,75,80,84,86]⟩,⟨357024815,[72,73,82,83,85]⟩,⟨357028539,[69,71,77,81,91]⟩,⟨357033758,[69,70,82,85,87]⟩,⟨357089056,[69,73,77,83,89]⟩,⟨357094549,[72,73,77,86,87]⟩,⟨357096221,[70,72,80,85,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor21OK : anchor21.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor21Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor21
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor21MaskEq : paint FiveBand.terminal 1397138381 417742 anchor21 = anchor21Mask := by decide +kernel

private def anchor22 : List Anchor := [⟨357123528,[69,71,77,80,92]⟩,⟨357133048,[70,75,77,85,87]⟩,⟨357169367,[70,72,79,81,89]⟩,⟨357199400,[69,70,78,84,89]⟩,⟨357224648,[69,71,78,86,88]⟩,⟨357274999,[70,72,78,79,91]⟩,⟨357297575,[69,75,78,81,89]⟩,⟨357362224,[69,73,79,80,90]⟩,⟨357394347,[71,72,78,81,90]⟩,⟨357420399,[69,73,79,83,88]⟩,⟨357430322,[69,70,77,82,91]⟩,⟨357492785,[70,72,77,80,91]⟩,⟨357550815,[71,72,81,84,86]⟩,⟨357576183,[71,72,82,83,87]⟩,⟨357609917,[71,73,81,83,87]⟩,⟨357624786,[69,72,78,85,88]⟩,⟨357635252,[70,74,78,80,90]⟩,⟨357660715,[69,74,79,80,89]⟩,⟨357690381,[69,70,79,83,89]⟩,⟨357693427,[70,74,78,83,88]⟩,⟨357695874,[70,72,79,86,87]⟩,⟨357727612,[69,74,81,84,85]⟩,⟨357748529,[69,70,80,84,88]⟩,⟨357782181,[69,73,80,85,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor22OK : anchor22.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor22Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor22MaskEq : paint FiveBand.terminal 1397138381 417742 anchor22 = anchor22Mask := by decide +kernel

private def anchor23 : List Anchor := [⟨357791720,[70,74,80,84,86]⟩,⟨357796130,[70,72,78,82,90]⟩,⟨357821593,[69,72,79,82,89]⟩,⟨357824082,[69,75,78,86,87]⟩,⟨357829864,[70,73,78,81,90]⟩,⟨357846704,[69,75,80,81,88]⟩,⟨357855327,[69,73,79,81,89]⟩,⟨357915361,[69,71,78,83,90]⟩,⟨357919561,[70,75,81,83,86]⟩,⟨357952598,[70,72,82,84,86]⟩,⟨357960959,[69,73,78,79,91]⟩,⟨357986332,[70,73,81,84,86]⟩,⟨358011700,[70,73,82,83,87]⟩,⟨358071829,[69,71,83,84,86]⟩,⟨358123319,[69,72,77,79,92]⟩,⟨358128355,[70,74,78,81,89]⟩,⟨358178745,[69,73,77,80,91]⟩,⟨358192625,[69,72,77,78,93]⟩,⟨358214271,[71,74,77,85,87]⟩,⟨358381834,[69,73,79,86,87]⟩,⟨358388583,[69,74,77,81,90]⟩,⟨358442225,[69,72,77,86,88]⟩,⟨358471967,[69,72,83,84,85]⟩,⟨358482090,[69,73,78,82,90]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor23OK : anchor23.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor23Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor23
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor23MaskEq : paint FiveBand.terminal 1397138381 417742 anchor23 = anchor23Mask := by decide +kernel

private def anchor24 : List Anchor := [⟨358544553,[72,73,78,80,90]⟩,⟨358571787,[69,75,82,83,86]⟩,⟨358598710,[71,73,77,82,89]⟩,⟨358602728,[72,73,78,83,88]⟩,⟨358611671,[69,70,78,87,88]⟩,⟨358638558,[69,73,82,84,86]⟩,⟨358654862,[70,74,78,86,87]⟩,⟨358677484,[70,74,80,81,88]⟩,⟨358681700,[70,72,81,85,86]⟩,⟨358701021,[72,73,80,84,86]⟩,⟨358739520,[70,75,80,84,85]⟩,⟨358773391,[71,73,79,85,86]⟩,⟨358780070,[69,70,79,80,91]⟩,⟨358780581,[69,74,78,82,89]⟩,⟨358838362,[70,72,81,82,88]⟩,⟨358872710,[70,72,78,83,89]⟩,⟨358899418,[69,71,80,81,90]⟩,⟨358930053,[71,73,79,82,88]⟩,⟨358937838,[70,72,81,84,87]⟩,⟨358957593,[69,71,81,83,88]⟩,⟨359000784,[71,74,81,83,86]⟩,⟨359003228,[70,71,78,85,88]⟩,⟨359029529,[71,73,79,84,87]⟩,⟨359037656,[72,73,78,81,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor24OK : anchor24.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor24Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor24
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor24MaskEq : paint FiveBand.terminal 1397138381 417742 anchor24 = anchor24Mask := by decide +kernel

private def anchor25 : List Anchor := [⟨359082307,[69,74,77,78,92]⟩,⟨359089920,[71,72,77,84,88]⟩,⟨359132938,[69,72,77,83,90]⟩,⟨359173048,[69,74,80,85,86]⟩,⟨359182705,[70,75,78,79,90]⟩,⟨359200035,[70,71,79,82,89]⟩,⟨359202714,[69,70,83,85,86]⟩,⟨359301201,[69,70,80,82,90]⟩,⟨359329710,[69,74,80,82,88]⟩,⟨359333926,[69,72,82,85,86]⟩,⟨359339173,[70,75,79,84,86]⟩,⟨359359376,[69,70,82,83,88]⟩,⟨359367660,[69,73,81,85,86]⟩,⟨359400491,[70,75,77,80,90]⟩,⟨359402567,[70,74,82,83,86]⟩,⟨359421839,[70,72,80,83,88]⟩,⟨359429186,[69,74,80,84,87]⟩,⟨359458666,[70,75,77,83,88]⟩,⟨359458852,[69,70,83,84,87]⟩,⟨359498153,[69,71,78,81,91]⟩,⟨359501761,[70,71,77,79,92]⟩,⟨359524322,[69,73,81,82,88]⟩,⟨359525437,[70,73,77,84,88]⟩,⟨359557027,[69,75,81,83,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor25OK : anchor25.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor25Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor25
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor25MaskEq : paint FiveBand.terminal 1397138381 417742 anchor25 = anchor25Mask := by decide +kernel

private def anchor26 : List Anchor := [⟨359558670,[69,73,78,83,89]⟩,⟨359564163,[72,73,78,86,87]⟩,⟨359571067,[70,71,77,78,93]⟩,⟨359586785,[72,73,80,81,88]⟩,⟨359590064,[69,72,82,84,87]⟩,⟨359593142,[69,71,78,80,92]⟩,⟨359602662,[70,75,78,85,87]⟩,⟨359623798,[69,73,81,84,87]⟩,⟨359724897,[71,72,79,85,87]⟩,⟨359794304,[69,70,81,82,89]⟩,⟨359820667,[70,71,77,86,88]⟩,⟨359820743,[71,74,80,84,85]⟩,⟨359850409,[70,71,83,84,85]⟩,⟨359856767,[70,72,80,81,89]⟩,⟨359893594,[70,75,77,81,89]⟩,⟨359899209,[69,72,79,81,90]⟩,⟨359899936,[69,70,78,82,91]⟩,⟨359919028,[69,71,81,86,87]⟩,⟨359948458,[71,73,79,80,89]⟩,⟨359962399,[70,72,78,80,91]⟩,⟨359981621,[71,72,82,84,85]⟩,⟨359999226,[70,75,77,78,91]⟩,⟨360015355,[71,73,81,84,85]⟩,⟨360045862,[69,71,77,84,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor26OK : anchor26.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor26Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor26
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor26MaskEq : paint FiveBand.terminal 1397138381 417742 anchor26 = anchor26Mask := by decide +kernel

private def anchor27 : List Anchor := [⟨360096030,[69,70,77,81,92]⟩,⟨360107799,[69,73,80,83,88]⟩,⟨360121461,[71,72,77,79,91]⟩,⟨360160414,[70,73,79,85,87]⟩,⟨360220805,[70,72,77,85,88]⟩,⟨360224937,[70,75,79,81,88]⟩,⟨360263928,[71,74,78,79,90]⟩,⟨360311868,[72,73,82,83,86]⟩,⟨360319166,[69,72,81,85,87]⟩,⟨360320811,[69,70,82,86,87]⟩,⟨360350367,[70,75,82,83,85]⟩,⟨360377205,[69,71,79,84,88]⟩,⟨360377781,[69,70,80,83,89]⟩,⟨360383274,[70,72,80,86,87]⟩,⟨360387807,[70,74,81,83,87]⟩,⟨360417138,[70,73,82,84,85]⟩,⟨360420101,[70,75,77,86,87]⟩,⟨360420396,[71,74,79,84,86]⟩,⟨360481714,[71,74,77,80,90]⟩,⟨360508993,[69,72,80,82,89]⟩,⟨360511380,[70,71,77,83,90]⟩,⟨360539889,[71,74,77,83,88]⟩,⟨360542727,[69,73,80,81,89]⟩,⟨360545820,[69,75,77,82,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor27OK : anchor27.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor27Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor27
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor27MaskEq : paint FiveBand.terminal 1397138381 417742 anchor27 = anchor27Mask := by decide +kernel

private def anchor28 : List Anchor := [⟨360556978,[70,73,77,79,91]⟩,⟨360592933,[69,72,78,79,92]⟩,⟨360642592,[71,72,77,82,90]⟩,⟨360648359,[69,73,78,80,91]⟩,⟨360676326,[71,73,77,81,90]⟩,⟨360683885,[71,74,78,85,87]⟩,⟨360712368,[70,71,82,85,86]⟩,⟨360715730,[69,72,77,81,91]⟩,⟨360720501,[69,75,79,85,86]⟩,⟨360810719,[69,72,77,80,92]⟩,⟨360858197,[69,74,78,81,90]⟩,⟨360877163,[69,75,79,82,88]⟩,⟨360906765,[69,73,77,85,88]⟩,⟨360911839,[69,72,78,86,88]⟩,⟨360925629,[69,76,77,85,87]⟩,⟨360968506,[70,71,82,84,87]⟩,⟨360974817,[71,74,77,81,89]⟩,⟨360976639,[69,75,79,84,87]⟩,⟨361014665,[69,74,81,84,86]⟩,⟨361040033,[69,74,82,83,87]⟩,⟨361068324,[71,73,78,82,89]⟩,⟨361069234,[69,73,80,86,87]⟩,⟨361078109,[70,73,77,82,90]⟩,⟨361080449,[71,74,77,78,91]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor28OK : anchor28.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor28Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor28
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor28MaskEq : paint FiveBand.terminal 1397138381 417742 anchor28 = anchor28Mask := by decide +kernel

private def anchor29 : List Anchor := [⟨361176747,[69,70,77,85,89]⟩,⟨361277651,[70,71,79,81,90]⟩,⟨361297108,[72,73,81,83,87]⟩,⟨361306160,[71,74,79,81,88]⟩,⟨361370050,[71,73,77,78,92]⟩,⟨361376600,[70,74,77,82,89]⟩,⟨361431590,[71,74,82,83,85]⟩,⟨361458133,[69,71,77,87,88]⟩,⟨361460791,[71,73,80,85,86]⟩,⟨361501324,[71,74,77,86,87]⟩,⟨361508090,[69,70,79,85,88]⟩,⟨361551281,[70,74,79,85,86]⟩,⟨361559534,[71,72,78,84,88]⟩,⟨361602552,[69,72,78,83,90]⟩,⟨361617453,[71,73,80,82,88]⟩,⟨361697608,[70,71,81,85,87]⟩,⟨361707943,[70,74,79,82,88]⟩,⟨361712142,[69,76,81,83,86]⟩,⟨361716929,[71,73,80,84,87]⟩,⟨361719172,[71,72,77,83,89]⟩,⟨361759020,[69,72,83,84,86]⟩,⟨361807419,[70,74,79,84,87]⟩,⟨361870105,[70,75,78,80,90]⟩,⟨361887435,[70,71,80,82,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor29OK : anchor29.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor29Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor29
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor29MaskEq : paint FiveBand.terminal 1397138381 417742 anchor29 = anchor29Mask := by decide +kernel

private def anchor30 : List Anchor := [⟨361895568,[69,75,79,80,89]⟩,⟨361901462,[72,74,77,85,87]⟩,⟨361928280,[70,75,78,83,88]⟩,⟨361929877,[69,71,79,82,90]⟩,⟨361962465,[69,75,81,84,85]⟩,⟨361971375,[70,71,78,79,92]⟩,⟨361992340,[71,72,79,80,90]⟩,⟨361995051,[70,73,78,84,88]⟩,⟨362026573,[70,75,80,84,86]⟩,⟨362050515,[71,72,79,83,88]⟩,⟨362075929,[69,70,77,79,93]⟩,⟨362094172,[70,71,77,81,91]⟩,⟨362154689,[70,73,77,83,89]⟩,⟨362189161,[70,71,77,80,92]⟩,⟨362285901,[72,73,77,82,89]⟩,⟨362290281,[70,71,78,86,88]⟩,⟨362349834,[69,71,82,85,87]⟩,⟨362363208,[70,75,78,81,89]⟩,⟨362412297,[71,72,80,85,87]⟩,⟨362427857,[70,73,79,80,90]⟩,⟨362449124,[71,75,77,85,87]⟩,⟨362460582,[72,73,79,85,86]⟩,⟨362485443,[71,72,79,81,89]⟩,⟨362486032,[70,73,79,83,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor30OK : anchor30.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor30Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor30
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor30MaskEq : paint FiveBand.terminal 1397138381 417742 anchor30 = anchor30Mask := by decide +kernel

private def anchor31 : List Anchor := [⟨362515476,[69,71,78,84,89]⟩,⟨362525261,[69,70,77,84,90]⟩,⟨362532101,[69,76,80,84,85]⟩,⟨362553770,[69,74,77,84,88]⟩,⟨362565644,[69,70,78,81,92]⟩,⟨362586609,[69,72,80,81,90]⟩,⟨362591075,[71,72,78,79,91]⟩,⟨362617244,[72,73,79,82,88]⟩,⟨362623436,[69,75,77,81,90]⟩,⟨362644784,[69,72,81,83,88]⟩,⟨362687975,[72,74,81,83,86]⟩,⟨362690419,[70,72,78,85,88]⟩,⟨362716720,[72,73,79,84,87]⟩,⟨362726348,[70,74,79,80,89]⟩,⟨362746398,[69,71,77,82,91]⟩,⟨362793245,[70,74,81,84,85]⟩,⟨362808861,[71,72,77,80,91]⟩,⟨362847814,[70,73,80,85,87]⟩,⟨362887226,[70,72,79,82,89]⟩,⟨362889715,[70,75,78,86,87]⟩,⟨362912337,[70,75,80,81,88]⟩,⟨362920960,[70,73,79,81,89]⟩,⟨362951328,[71,74,78,80,90]⟩,⟨362975286,[69,76,78,79,90]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor31OK : anchor31.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor31Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor31
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor31MaskEq : paint FiveBand.terminal 1397138381 417742 anchor31 = anchor31Mask := by decide +kernel

private def anchor32 : List Anchor := [⟨363006457,[69,71,79,83,89]⟩,⟨363009503,[71,74,78,83,88]⟩,⟨363011950,[71,72,79,86,87]⟩,⟨363015434,[69,75,78,82,89]⟩,⟨363026592,[70,73,78,79,91]⟩,⟨363064605,[69,71,80,84,88]⟩,⟨363107796,[71,74,80,84,86]⟩,⟨363112206,[71,72,78,82,90]⟩,⟨363131754,[69,76,79,84,86]⟩,⟨363137462,[70,71,83,84,86]⟩,⟨363145940,[71,73,78,81,90]⟩,⟨363188747,[69,74,79,85,87]⟩,⟨363188952,[70,72,77,79,92]⟩,⟨363193072,[69,76,77,80,90]⟩,⟨363235637,[71,75,81,83,86]⟩,⟨363251247,[69,76,77,83,88]⟩,⟨363258258,[70,72,77,78,93]⟩,⟨363268674,[71,72,82,84,86]⟩,⟨363280333,[69,72,78,80,92]⟩,⟨363302408,[71,73,81,84,86]⟩,⟨363317160,[69,75,77,78,92]⟩,⟨363327776,[71,73,82,83,87]⟩,⟨363376379,[69,73,78,85,88]⟩,⟨363407901,[69,75,80,85,86]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor32OK : anchor32.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor32Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor32MaskEq : paint FiveBand.terminal 1397138381 417742 anchor32 = anchor32Mask := by decide +kernel

private def anchor33 : List Anchor := [⟨363444431,[71,74,78,81,89]⟩,⟨363445471,[69,74,82,84,85]⟩,⟨363447467,[70,73,79,86,87]⟩,⟨363454216,[70,74,77,81,90]⟩,⟨363507858,[70,72,77,86,88]⟩,⟨363507934,[72,74,80,84,85]⟩,⟨363537600,[70,72,83,84,85]⟩,⟨363547723,[70,73,78,82,90]⟩,⟨363564563,[69,75,80,82,88]⟩,⟨363573186,[69,73,79,82,89]⟩,⟨363585311,[69,74,77,79,91]⟩,⟨363606219,[69,72,81,86,87]⟩,⟨363635649,[72,73,79,80,89]⟩,⟨363637420,[70,75,82,83,86]⟩,⟨363646361,[69,70,78,85,89]⟩,⟨363664039,[69,75,80,84,87]⟩,⟨363686175,[69,76,77,81,89]⟩,⟨363702546,[72,73,81,84,85]⟩,⟨363704191,[70,73,82,84,86]⟩,⟨363733053,[69,72,77,84,89]⟩,⟨363791807,[69,76,77,78,91]⟩,⟨363846214,[70,74,78,82,89]⟩,⟨363874912,[69,73,77,79,92]⟩,⟨363927747,[69,71,78,87,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor33OK : anchor33.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor33Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor33
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor33MaskEq : paint FiveBand.terminal 1397138381 417742 anchor33 = anchor33Mask := by decide +kernel

private def anchor34 : List Anchor := [⟨363944218,[69,73,77,78,93]⟩,⟨363951119,[72,74,78,79,90]⟩,⟨363965051,[70,71,80,81,90]⟩,⟨363970938,[71,74,78,86,87]⟩,⟨363993560,[71,74,80,81,88]⟩,⟨363997776,[71,72,81,85,86]⟩,⟨364017518,[69,76,79,81,88]⟩,⟨364023226,[70,71,81,83,88]⟩,⟨364055596,[71,75,80,84,85]⟩,⟨364096146,[69,71,79,80,91]⟩,⟨364106442,[69,74,77,82,90]⟩,⟨364142948,[69,76,82,83,85]⟩,⟨364147940,[70,74,77,78,92]⟩,⟨364154438,[71,72,81,82,88]⟩,⟨364168905,[72,74,77,80,90]⟩,⟨364188786,[71,72,78,83,89]⟩,⟨364193818,[69,73,77,86,88]⟩,⟨364195490,[69,70,80,85,88]⟩,⟨364198571,[70,72,77,83,90]⟩,⟨364212682,[69,76,77,86,87]⟩,⟨364223560,[69,73,83,84,85]⟩,⟨364227080,[72,74,77,83,88]⟩,⟨364238681,[70,74,80,85,86]⟩,⟨364253914,[71,72,81,84,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor34OK : anchor34.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor34Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor34
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor34MaskEq : paint FiveBand.terminal 1397138381 417742 anchor34 = anchor34Mask := by decide +kernel

private def anchor35 : List Anchor := [⟨364363517,[72,73,77,81,90]⟩,⟨364371076,[72,74,78,85,87]⟩,⟨364395343,[70,74,80,82,88]⟩,⟨364399559,[70,72,82,85,86]⟩,⟨364433293,[70,73,81,85,86]⟩,⟨364463800,[69,70,77,86,89]⟩,⟨364494819,[70,74,80,84,87]⟩,⟨364498781,[71,75,78,79,90]⟩,⟨364518790,[69,71,83,85,86]⟩,⟨364545543,[69,70,78,79,93]⟩,⟨364563786,[70,71,78,81,91]⟩,⟨364589955,[70,73,81,82,88]⟩,⟨364617277,[69,71,80,82,90]⟩,⟨364622660,[70,75,81,83,87]⟩,⟨364624303,[70,73,78,83,89]⟩,⟨364655249,[71,75,79,84,86]⟩,⟨364655697,[70,72,82,84,87]⟩,⟨364658775,[70,71,78,80,92]⟩,⟨364662008,[72,74,77,81,89]⟩,⟨364675452,[69,71,82,83,88]⟩,⟨364689431,[70,73,81,84,87]⟩,⟨364716567,[71,75,77,80,90]⟩,⟨364718643,[71,74,82,83,86]⟩,⟨364737915,[71,72,80,83,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor35OK : anchor35.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor35Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor35
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor35MaskEq : paint FiveBand.terminal 1397138381 417742 anchor35 = anchor35Mask := by decide +kernel

private def anchor36 : List Anchor := [⟨364755515,[72,73,78,82,89]⟩,⟨364763329,[69,70,77,80,93]⟩,⟨364767640,[72,74,77,78,91]⟩,⟨364774742,[71,75,77,83,88]⟩,⟨364774928,[69,71,83,84,87]⟩,⟨364795143,[69,70,79,86,88]⟩,⟨364841513,[71,73,77,84,88]⟩,⟨364884531,[69,73,77,83,90]⟩,⟨364918738,[71,75,78,85,87]⟩,⟨364964842,[70,72,79,81,90]⟩,⟨364984661,[70,71,81,86,87]⟩,⟨364993351,[72,74,79,81,88]⟩,⟨364994875,[69,70,78,84,90]⟩,⟨365023384,[69,74,78,84,88]⟩,⟨365057241,[72,73,77,78,92]⟩,⟨365085519,[69,73,82,85,86]⟩,⟨365093050,[69,75,78,81,90]⟩,⟨365110380,[69,71,81,82,89]⟩,⟨365111495,[70,71,77,84,89]⟩,⟨365118781,[72,74,82,83,85]⟩,⟨365145324,[69,72,77,87,88]⟩,⟨365147982,[72,73,80,85,86]⟩,⟨365172843,[71,72,80,81,89]⟩,⟨365173432,[70,73,80,83,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor36OK : anchor36.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor36Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor36MaskEq : paint FiveBand.terminal 1397138381 417742 anchor36 = anchor36Mask := by decide +kernel

private def anchor37 : List Anchor := [⟨365183022,[69,74,77,83,89]⟩,⟨365188515,[72,74,77,86,87]⟩,⟨365209670,[71,75,77,81,89]⟩,⟨365216012,[69,71,78,82,91]⟩,⟨365249518,[69,75,81,84,86]⟩,⟨365274886,[69,75,82,83,87]⟩,⟨365278475,[71,72,78,80,91]⟩,⟨365304644,[72,73,80,82,88]⟩,⟨365315302,[71,75,77,78,91]⟩,⟨365341657,[69,73,82,84,87]⟩,⟨365384799,[70,72,81,85,87]⟩,⟨365404120,[72,73,80,84,87]⟩,⟨365412106,[69,71,77,81,92]⟩,⟨365442838,[70,71,79,84,88]⟩,⟨365456190,[69,74,79,80,90]⟩,⟨365476490,[71,73,79,85,87]⟩,⟨365485856,[69,70,79,83,90]⟩,⟨365514365,[69,74,79,83,88]⟩,⟨365536881,[71,72,77,85,88]⟩,⟨365541013,[71,75,79,81,88]⟩,⟨365574626,[70,72,80,82,89]⟩,⟨365608360,[70,73,80,81,89]⟩,⟨365611453,[70,75,77,82,89]⟩,⟨365617068,[69,72,79,82,90]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor37OK : anchor37.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor37Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor37
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor37MaskEq : paint FiveBand.terminal 1397138381 417742 anchor37 = anchor37Mask := by decide +kernel

private def anchor38 : List Anchor := [⟨365636887,[69,71,82,86,87]⟩,⟨365650802,[69,73,79,81,90]⟩,⟨365658566,[70,72,78,79,92]⟩,⟨365662686,[69,76,78,80,90]⟩,⟨365693857,[69,71,80,83,89]⟩,⟨365699350,[71,72,80,86,87]⟩,⟨365703883,[71,74,81,83,87]⟩,⟨365713992,[70,73,78,80,91]⟩,⟨365720861,[69,76,78,83,88]⟩,⟨365733214,[71,73,82,84,85]⟩,⟨365781363,[70,72,77,81,91]⟩,⟨365786134,[70,75,79,85,86]⟩,⟨365819154,[69,76,80,84,86]⟩,⟨365873054,[71,73,77,79,91]⟩,⟨365876147,[69,74,80,85,87]⟩,⟨365876352,[70,72,77,80,92]⟩,⟨365905813,[69,70,83,85,87]⟩,⟨365923830,[70,74,78,81,90]⟩,⟨365942796,[70,75,79,82,88]⟩,⟨365949293,[69,74,79,81,89]⟩,⟨365972398,[70,73,77,85,88]⟩,⟨365977472,[70,72,78,86,88]⟩,⟨365991262,[70,76,77,85,87]⟩,⟨366037025,[69,72,82,85,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor38OK : anchor38.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor38Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor38
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor38MaskEq : paint FiveBand.terminal 1397138381 417742 anchor38 = anchor38Mask := by decide +kernel

private def anchor39 : List Anchor := [⟨366037107,[69,70,81,84,88]⟩,⟨366042272,[70,75,79,84,87]⟩,⟨366054925,[69,74,78,79,91]⟩,⟨366070759,[69,73,81,85,87]⟩,⟨366080298,[70,74,81,84,86]⟩,⟨366105666,[70,74,82,83,87]⟩,⟨366134867,[70,73,80,86,87]⟩,⟨366136315,[72,75,77,85,87]⟩,⟨366260586,[69,73,80,82,89]⟩,⟨366272711,[69,74,77,80,91]⟩,⟨366302377,[69,70,77,83,91]⟩,⟨366344526,[69,73,78,79,92]⟩,⟨366394185,[71,73,77,82,90]⟩,⟨366433589,[69,72,77,82,91]⟩,⟨366467323,[69,73,77,81,91]⟩,⟨366475800,[69,74,79,86,87]⟩,⟨366492823,[69,71,77,85,89]⟩,⟨366523766,[70,71,77,87,88]⟩,⟨366562312,[69,73,77,80,92]⟩,⟨366576056,[69,74,78,82,90]⟩,⟨366638519,[72,74,78,80,90]⟩,⟨366663432,[69,73,78,86,88]⟩,⟨366668185,[70,72,78,83,90]⟩,⟨366682296,[69,76,78,86,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor39OK : anchor39.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor39Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor39MaskEq : paint FiveBand.terminal 1397138381 417742 anchor39 = anchor39Mask := by decide +kernel

private def anchor40 : List Anchor := [⟨366692676,[71,74,77,82,89]⟩,⟨366693648,[69,72,79,83,89]⟩,⟨366696694,[72,74,78,83,88]⟩,⟨366704918,[69,76,80,81,88]⟩,⟨366732524,[69,74,82,84,86]⟩,⟨366751796,[69,72,80,84,88]⟩,⟨366777775,[70,76,81,83,86]⟩,⟨366788623,[69,75,77,84,88]⟩,⟨366824166,[69,71,79,85,88]⟩,⟨366833131,[72,73,78,81,90]⟩,⟨366867357,[71,74,79,85,86]⟩,⟨366933414,[69,70,78,86,89]⟩,⟨366961201,[70,75,79,80,89]⟩,⟨366989599,[72,73,81,84,86]⟩,⟨366995510,[70,71,79,82,90]⟩,⟨367014967,[72,73,82,83,87]⟩,⟨367024019,[71,74,79,82,88]⟩,⟨367028098,[70,75,81,84,85]⟩,⟨367068648,[69,70,79,81,91]⟩,⟨367123495,[71,74,79,84,87]⟩,⟨367131622,[72,74,78,81,89]⟩,⟨367163637,[69,70,79,80,92]⟩,⟨367186181,[71,75,78,80,90]⟩,⟨367232943,[69,70,78,80,93]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor40OK : anchor40.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor40Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor40
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor40MaskEq : paint FiveBand.terminal 1397138381 417742 anchor40 = anchor40Mask := by decide +kernel

private def anchor41 : List Anchor := [⟨367244356,[71,75,78,83,88]⟩,⟨367311127,[71,73,78,84,88]⟩,⟨367342649,[71,75,80,84,86]⟩,⟨367354145,[69,73,78,83,90]⟩,⟨367392005,[69,71,77,79,93]⟩,⟨367423600,[69,75,79,85,87]⟩,⟨367430001,[69,76,82,83,86]⟩,⟨367470765,[71,73,77,83,89]⟩,⟨367482543,[69,70,80,86,88]⟩,⟨367510613,[69,73,83,84,86]⟩,⟨367581109,[70,71,78,84,89]⟩,⟨367589779,[69,70,81,82,90]⟩,⟨367614938,[69,72,78,87,88]⟩,⟨367618288,[69,74,81,82,88]⟩,⟨367619403,[70,74,77,84,88]⟩,⟨367652242,[70,72,80,81,90]⟩,⟨367653055,[73,74,77,85,87]⟩,⟨367680324,[69,75,82,84,85]⟩,⟨367680751,[72,74,80,81,88]⟩,⟨367689069,[70,75,77,81,90]⟩,⟨367710417,[70,72,81,83,88]⟩,⟨367742787,[72,75,80,84,85]⟩,⟨367802108,[71,73,79,83,88]⟩,⟨367812031,[70,71,77,82,91]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor41OK : anchor41.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor41Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor41
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor41MaskEq : paint FiveBand.terminal 1397138381 417742 anchor41 = anchor41Mask := by decide +kernel

private def anchor42 : List Anchor := [⟨367820164,[69,75,77,79,91]⟩,⟨367841337,[69,71,77,84,90]⟩,⟨367881720,[69,71,78,81,92]⟩,⟨368040919,[70,76,78,79,90]⟩,⟨368042424,[71,74,79,80,89]⟩,⟨368072090,[70,71,79,83,89]⟩,⟨368081067,[70,75,78,82,89]⟩,⟨368109321,[71,74,81,84,85]⟩,⟨368130238,[70,71,80,84,88]⟩,⟨368163890,[71,73,80,85,87]⟩,⟨368173256,[69,70,80,83,90]⟩,⟨368197387,[70,76,79,84,86]⟩,⟨368201765,[69,74,80,83,88]⟩,⟨368203302,[71,72,79,82,89]⟩,⟨368205981,[69,72,83,85,86]⟩,⟨368228413,[71,75,80,81,88]⟩,⟨368254380,[70,74,79,85,87]⟩,⟨368258705,[70,76,77,80,90]⟩,⟨368283503,[69,70,78,82,92]⟩,⟨368304468,[69,72,80,82,90]⟩,⟨368316880,[70,76,77,83,88]⟩,⟨368338202,[69,73,80,81,90]⟩,⟨368341295,[69,75,77,82,90]⟩,⟨368342440,[72,75,79,84,86]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor42OK : anchor42.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor42Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor42
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor42MaskEq : paint FiveBand.terminal 1397138381 417742 anchor42 = anchor42Mask := by decide +kernel

private def anchor43 : List Anchor := [⟨368342668,[71,73,78,79,91]⟩,⟨368345966,[70,72,78,80,92]⟩,⟨368362643,[69,72,82,83,88]⟩,⟨368382793,[70,75,77,78,92]⟩,⟨368396377,[69,73,81,83,88]⟩,⟨368403758,[72,75,77,80,90]⟩,⟨368405834,[72,74,82,83,86]⟩,⟨368415241,[69,76,81,83,87]⟩,⟨368439568,[73,74,81,83,86]⟩,⟨368442012,[70,73,78,85,88]⟩,⟨368460876,[70,76,78,85,87]⟩,⟨368461933,[72,75,77,83,88]⟩,⟨368462119,[69,72,83,84,87]⟩,⟨368473534,[70,75,80,85,86]⟩,⟨368505028,[71,72,77,79,92]⟩,⟨368528704,[72,73,77,84,88]⟩,⟨368560454,[71,73,77,80,91]⟩,⟨368574334,[71,72,77,78,93]⟩,⟨368630196,[70,75,80,82,88]⟩,⟨368636693,[69,74,80,81,89]⟩,⟨368638819,[70,73,79,82,89]⟩,⟨368650944,[70,74,77,79,91]⟩,⟨368666359,[69,70,81,83,89]⟩,⟨368671852,[70,72,81,86,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor43OK : anchor43.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor43Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor43MaskEq : paint FiveBand.terminal 1397138381 417742 anchor43 = anchor43Mask := by decide +kernel

private def anchor44 : List Anchor := [⟨368751808,[70,76,77,81,89]⟩,⟨368770292,[71,74,77,81,90]⟩,⟨368771991,[69,70,78,83,91]⟩,⟨368797571,[69,72,81,82,89]⟩,⟨368853676,[71,72,83,84,85]⟩,⟨368857440,[70,76,77,78,91]⟩,⟨368863799,[71,73,78,82,90]⟩,⟨368903203,[69,72,78,82,91]⟩,⟨368936937,[69,73,78,81,91]⟩,⟨368940545,[70,73,77,79,92]⟩,⟨368953496,[71,75,82,83,86]⟩,⟨368962437,[69,71,78,85,89]⟩,⟨368993380,[70,71,78,87,88]⟩,⟨369000731,[69,74,77,85,88]⟩,⟨369002493,[72,75,77,78,91]⟩,⟨369009851,[70,73,77,78,93]⟩,⟨369020267,[71,73,82,84,86]⟩,⟨369031926,[69,73,78,80,92]⟩,⟨369083151,[70,76,79,81,88]⟩,⟨369099297,[69,72,77,81,92]⟩,⟨369163681,[72,73,79,85,87]⟩,⟨369192866,[69,70,83,86,87]⟩,⟨369208581,[70,76,82,83,85]⟩,⟨369228204,[72,75,79,81,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor44OK : anchor44.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor44Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor44
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor44MaskEq : paint FiveBand.terminal 1397138381 417742 anchor44 = anchor44Mask := by decide +kernel

private def anchor45 : List Anchor := [⟨369258237,[69,75,78,84,88]⟩,⟨369259527,[73,74,80,84,85]⟩,⟨369278315,[70,76,77,86,87]⟩,⟨369289193,[70,73,83,84,85]⟩,⟨369324078,[69,72,82,86,87]⟩,⟨369353634,[72,75,82,83,85]⟩,⟨369404034,[69,76,77,82,89]⟩,⟨369417875,[69,75,77,83,89]⟩,⟨369420405,[72,73,82,84,85]⟩,⟨369423368,[72,75,77,86,87]⟩,⟨369464016,[71,74,77,78,92]⟩,⟨369484646,[69,73,77,84,89]⟩,⟨369511566,[69,71,80,85,88]⟩,⟨369514647,[71,72,77,83,90]⟩,⟨369554757,[71,74,80,85,86]⟩,⟨369682910,[70,71,80,82,90]⟩,⟨369691043,[69,75,79,80,90]⟩,⟨369702712,[73,74,78,79,90]⟩,⟨369711419,[71,74,80,82,88]⟩,⟨369715635,[71,72,82,85,86]⟩,⟨369735377,[69,76,79,82,88]⟩,⟨369741085,[70,71,82,83,88]⟩,⟨369749218,[69,75,79,83,88]⟩,⟨369749369,[71,73,81,85,86]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor45OK : anchor45.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor45Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor45
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor45MaskEq : paint FiveBand.terminal 1397138381 417742 anchor45 = anchor45Mask := by decide +kernel

private def anchor46 : List Anchor := [⟨369840561,[70,71,83,84,87]⟩,⟨369859180,[73,74,79,84,86]⟩,⟨369861619,[69,71,78,79,93]⟩,⟨369906031,[71,73,81,82,88]⟩,⟨369920498,[73,74,77,80,90]⟩,⟨369938736,[71,75,81,83,87]⟩,⟨369971773,[71,72,82,84,87]⟩,⟨370005507,[71,73,81,84,87]⟩,⟨370079405,[69,71,77,80,93]⟩,⟨370081376,[72,73,77,82,90]⟩,⟨370085971,[69,70,79,84,89]⟩,⟨370111000,[69,75,80,85,87]⟩,⟨370122669,[73,74,78,85,87]⟩,⟨370151152,[70,73,82,85,86]⟩,⟨370158683,[70,75,78,81,90]⟩,⟨370176013,[70,71,81,82,89]⟩,⟨370180014,[69,72,77,85,89]⟩,⟨370184146,[69,75,79,81,89]⟩,⟨370210957,[70,72,77,87,88]⟩,⟨370248655,[70,74,77,83,89]⟩,⟨370280918,[71,72,79,81,90]⟩,⟨370281645,[70,71,78,82,91]⟩,⟨370289778,[69,75,78,79,91]⟩,⟨370310951,[69,71,78,84,90]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor46OK : anchor46.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor46Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor46
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor46MaskEq : paint FiveBand.terminal 1397138381 417742 anchor46 = anchor46Mask := by decide +kernel

private def anchor47 : List Anchor := [⟨370315151,[70,75,81,84,86]⟩,⟨370340519,[70,75,82,83,87]⟩,⟨370379867,[72,74,77,82,89]⟩,⟨370407290,[70,73,82,84,87]⟩,⟨370413601,[73,74,77,81,89]⟩,⟨370507564,[69,75,77,80,91]⟩,⟨370511357,[69,72,79,85,88]⟩,⟨370519233,[73,74,77,78,91]⟩,⟨370521823,[70,74,79,80,90]⟩,⟨370554548,[72,74,79,85,86]⟩,⟨370700875,[71,72,81,85,87]⟩,⟨370702520,[70,71,82,86,87]⟩,⟨370710653,[69,75,79,86,87]⟩,⟨370728319,[70,76,78,80,90]⟩,⟨370744944,[73,74,79,81,88]⟩,⟨370753782,[69,76,79,80,89]⟩,⟨370759490,[70,71,80,83,89]⟩,⟨370786494,[70,76,78,83,88]⟩,⟨370810686,[72,74,79,84,87]⟩,⟨370810909,[69,75,78,82,90]⟩,⟨370870374,[73,74,82,83,85]⟩,⟨370873372,[72,75,78,80,90]⟩,⟨370884787,[70,76,80,84,86]⟩,⟨370890702,[71,72,80,82,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor47OK : anchor47.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor47Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor47
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor47MaskEq : paint FiveBand.terminal 1397138381 417742 anchor47 = anchor47Mask := by decide +kernel

private def anchor48 : List Anchor := [⟨370896917,[69,73,77,87,88]⟩,⟨370924436,[71,73,80,81,89]⟩,⟨370927529,[71,75,77,82,89]⟩,⟨370931547,[72,75,78,83,88]⟩,⟨370940108,[73,74,77,86,87]⟩,⟨370941780,[70,74,80,85,87]⟩,⟨370967377,[69,75,82,84,86]⟩,⟨370998318,[72,73,78,84,88]⟩,⟨371014926,[70,74,79,81,89]⟩,⟨371029840,[72,75,80,84,86]⟩,⟨371030068,[71,73,78,80,91]⟩,⟨371079196,[69,72,77,79,93]⟩,⟨371102210,[71,75,79,85,86]⟩,⟨371102658,[70,72,82,85,87]⟩,⟨371129965,[69,71,77,82,92]⟩,⟨371157956,[72,73,77,83,89]⟩,⟨371166899,[69,70,77,87,89]⟩,⟨371221422,[70,76,78,81,89]⟩,⟨371221889,[69,71,83,85,87]⟩,⟨371239906,[71,74,78,81,90]⟩,⟨371268300,[70,72,78,84,89]⟩,⟨371293548,[71,72,78,86,88]⟩,⟨371326219,[70,73,80,82,89]⟩,⟨371358348,[71,75,79,84,87]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor48OK : anchor48.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor48Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor48
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor48MaskEq : paint FiveBand.terminal 1397138381 417742 anchor48 = anchor48Mask := by decide +kernel

private def anchor49 : List Anchor := [⟨371396374,[71,74,81,84,86]⟩,⟨371410159,[70,73,78,79,92]⟩,⟨371421742,[71,74,82,83,87]⟩,⟨371431124,[72,73,79,80,90]⟩,⟨371441836,[69,70,78,85,90]⟩,⟨371481650,[69,76,77,81,90]⟩,⟨371499222,[70,72,77,82,91]⟩,⟨371528528,[69,72,77,84,90]⟩,⟨371532956,[70,73,77,81,91]⟩,⟨371558456,[70,71,77,85,89]⟩,⟨371618453,[69,71,77,83,91]⟩,⟨371696479,[69,75,81,85,86]⟩,⟨371729065,[70,73,78,86,88]⟩,⟨371729615,[72,74,79,80,89]⟩,⟨371747929,[70,76,78,86,87]⟩,⟨371754966,[69,70,82,84,88]⟩,⟨371796512,[72,74,81,84,85]⟩,⟨371798157,[70,74,82,84,86]⟩,⟨371851081,[72,73,80,85,87]⟩,⟨371853141,[69,75,81,82,88]⟩,⟨371854256,[70,75,77,84,88]⟩,⟨371873648,[69,76,78,82,89]⟩,⟨371887908,[73,75,77,85,87]⟩,⟨371915604,[72,75,80,81,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor49OK : anchor49.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor49Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor49
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor49MaskEq : paint FiveBand.terminal 1397138381 417742 anchor49 = anchor49Mask := by decide +kernel

private def anchor50 : List Anchor := [⟨371952617,[69,75,81,84,87]⟩,⟨371968878,[69,74,77,79,92]⟩,⟨371984261,[71,72,78,83,90]⟩,⟨372038184,[69,74,77,78,93]⟩,⟨372247645,[72,73,77,80,91]⟩,⟨372266115,[69,76,80,85,86]⟩,⟨372277277,[71,75,79,80,89]⟩,⟨372317526,[69,74,83,84,85]⟩,⟨372344174,[71,75,81,84,85]⟩,⟨372384724,[69,71,79,81,91]⟩,⟨372419778,[70,73,78,83,90]⟩,⟨372422777,[69,76,80,82,88]⟩,⟨372450734,[72,73,79,86,87]⟩,⟨372457483,[72,74,77,81,90]⟩,⟨372457638,[70,71,77,79,93]⟩,⟨372495634,[70,76,82,83,86]⟩,⟨372503389,[69,73,80,84,88]⟩,⟨372527259,[70,74,81,85,86]⟩,⟨372549019,[69,71,78,80,93]⟩,⟨372550990,[72,73,78,82,90]⟩,⟨372674421,[73,75,81,83,86]⟩,⟨372680571,[70,72,78,87,88]⟩,⟨372707458,[72,73,82,84,86]⟩,⟨372718269,[70,74,78,83,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor50OK : anchor50.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor50Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor50
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor50MaskEq : paint FiveBand.terminal 1397138381 417742 anchor50 = anchor50Mask := by decide +kernel

private def anchor51 : List Anchor := [⟨372783397,[70,74,81,84,87]⟩,⟨372786507,[69,70,79,82,91]⟩,⟨372849481,[72,74,78,82,89]⟩,⟨372871546,[69,75,80,81,89]⟩,⟨372883215,[73,74,78,81,89]⟩,⟨372905855,[69,71,81,82,90]⟩,⟨372906970,[70,71,77,84,90]⟩,⟨372913810,[71,76,80,84,85]⟩,⟨372968318,[71,72,80,81,90]⟩,⟨372977178,[69,75,78,80,91]⟩,⟨372978497,[69,74,77,83,90]⟩,⟨373005145,[71,75,77,81,90]⟩,⟨373026493,[71,72,81,83,88]⟩,⟨373151207,[72,74,77,78,92]⟩,⟨373235584,[69,75,77,85,88]⟩,⟨373241948,[72,74,80,85,86]⟩,⟨373366531,[69,73,78,87,88]⟩,⟨373397143,[71,75,78,82,89]⟩,⟨373398053,[69,75,80,86,87]⟩,⟨373403835,[70,73,80,81,90]⟩,⟨373428276,[70,72,82,83,88]⟩,⟨373432344,[73,74,80,81,88]⟩,⟨373436560,[72,73,81,85,86]⟩,⟨373494380,[73,75,80,84,85]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor51OK : anchor51.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor51Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor51
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor51MaskEq : paint FiveBand.terminal 1397138381 417742 anchor51 = anchor51Mask := by decide +kernel

private def anchor52 : List Anchor := [⟨373498086,[72,74,80,84,87]⟩,⟨373513463,[71,76,79,84,86]⟩,⟨373534930,[69,73,79,80,91]⟩,⟨373548810,[69,72,78,79,93]⟩,⟨373570456,[71,74,79,85,87]⟩,⟨373574781,[71,76,77,80,90]⟩,⟨373627570,[72,73,78,83,89]⟩,⟨373632956,[71,76,77,83,88]⟩,⟨373702326,[70,74,80,81,89]⟩,⟨373744768,[69,74,79,81,90]⟩,⟨373758088,[71,73,78,85,88]⟩,⟨373766596,[69,72,77,80,93]⟩,⟨373776952,[71,76,78,85,87]⟩,⟨373789610,[71,75,80,85,86]⟩,⟨373807958,[70,74,78,80,91]⟩,⟨373827180,[71,74,82,84,85]⟩,⟨373937565,[73,75,78,79,90]⟩,⟨373946272,[71,75,80,82,88]⟩,⟨373951264,[69,76,78,81,90]⟩,⟨373967020,[71,74,77,79,91]⟩,⟨374002570,[70,73,78,81,91]⟩,⟨374056061,[69,73,80,82,90]⟩,⟨374088067,[69,71,78,83,91]⟩,⟨374094033,[73,75,79,84,86]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor52OK : anchor52.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor52Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor52
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor52MaskEq : paint FiveBand.terminal 1397138381 417742 anchor52 = anchor52Mask := by decide +kernel

private def anchor53 : List Anchor := [⟨374107732,[69,76,81,84,86]⟩,⟨374133100,[69,76,82,83,87]⟩,⟨374155351,[73,75,77,80,90]⟩,⟨374164930,[70,72,77,81,92]⟩,⟨374228833,[70,74,80,86,87]⟩,⟨374256621,[71,73,77,79,92]⟩,⟨374288298,[69,71,77,85,90]⟩,⟨374354552,[69,74,80,82,89]⟩,⟨374357522,[73,75,78,85,87]⟩,⟨374384218,[69,70,82,83,89]⟩,⟨374389711,[70,72,82,86,87]⟩,⟨374423445,[70,73,81,86,87]⟩,⟨374438492,[69,74,78,79,92]⟩,⟨374469667,[70,76,77,82,89]⟩,⟨374483508,[70,75,77,83,89]⟩,⟨374489123,[69,72,79,83,90]⟩,⟨374575527,[71,73,77,86,88]⟩,⟨374577199,[70,71,80,85,88]⟩,⟨374605269,[71,73,83,84,85]⟩,⟨374611627,[72,73,80,81,89]⟩,⟨374656278,[69,74,77,80,92]⟩,⟨374757398,[69,74,78,86,88]⟩,⟨374801010,[70,76,79,82,88]⟩,⟨374845509,[70,71,77,86,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor53OK : anchor53.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor53Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor53
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor53MaskEq : paint FiveBand.terminal 1397138381 417742 anchor53 = anchor53Mask := by decide +kernel

private def anchor54 : List Anchor := [⟨374850890,[69,73,77,81,92]⟩,⟨374927252,[70,71,78,79,93]⟩,⟨374979797,[73,75,79,81,88]⟩,⟨375075671,[69,73,82,86,87]⟩,⟨375132641,[69,73,80,83,89]⟩,⟨375138134,[72,73,80,86,87]⟩,⟨375245647,[70,72,77,85,89]⟩,⟨375448111,[69,74,78,83,90]⟩,⟨375474759,[71,75,78,81,90]⟩,⟨375527033,[71,72,77,87,88]⟩,⟨375573197,[70,75,77,80,91]⟩,⟨375656595,[71,75,82,83,87]⟩,⟨375723366,[71,73,82,84,87]⟩,⟨375771121,[69,70,81,86,88]⟩,⟨375781042,[72,76,81,83,86]⟩,⟨375837899,[71,74,79,80,90]⟩,⟨375867565,[70,71,79,83,90]⟩,⟨375902005,[69,75,79,82,89]⟩,⟨375962550,[70,73,77,87,88]⟩,⟨376032511,[71,73,79,81,90]⟩,⟨376033010,[70,75,82,84,86]⟩,⟨376044395,[71,76,78,80,90]⟩,⟨376166904,[69,72,79,80,92]⟩,⟨376195598,[70,71,77,82,92]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor54OK : anchor54.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor54Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor54
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor54MaskEq : paint FiveBand.terminal 1397138381 417742 anchor54 = anchor54Mask := by decide +kernel

private def anchor55 : List Anchor := [⟨376200863,[71,76,80,84,86]⟩,⟨376203731,[69,75,77,79,92]⟩,⟨376262950,[69,73,79,85,88]⟩,⟨376287522,[70,71,83,85,87]⟩,⟨376418734,[71,72,82,85,87]⟩,⟨376434294,[70,73,79,82,90]⟩,⟨376538538,[69,76,82,84,85]⟩,⟨376622670,[72,74,77,84,88]⟩,⟨376654420,[71,74,77,80,91]⟩,⟨376678378,[69,76,77,79,91]⟩,⟨376762112,[70,75,81,85,86]⟩,⟨376814318,[69,71,79,87,88]⟩,⟨376830789,[69,73,77,79,93]⟩,⟨377075357,[71,72,79,83,89]⟩,⟨377176523,[69,72,80,83,90]⟩,⟨377200654,[72,76,79,84,86]⟩,⟨377320504,[69,73,78,81,92]⟩,⟨377476801,[72,75,80,85,86]⟩,⟨377510874,[70,73,79,83,89]⟩,⟨377569022,[70,73,80,84,88]⟩,⟨377732939,[72,75,80,84,87]⟩,⟨377775258,[69,72,78,83,91]⟩,⟨377811710,[71,76,82,83,86]⟩,⟨377860707,[72,76,77,78,91]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor55OK : anchor55.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor55Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor55
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor55MaskEq : paint FiveBand.terminal 1397138381 417742 anchor55 = anchor55Mask := by decide +kernel

private def anchor56 : List Anchor := [⟨377881446,[69,70,79,84,90]⟩,⟨377892322,[71,73,83,84,86]⟩,⟨377943812,[72,73,77,79,92]⟩,⟨377971488,[70,71,81,82,90]⟩,⟨377975489,[69,72,77,85,90]⟩,⟨377979621,[69,75,79,81,90]⟩,⟨378013118,[72,73,77,78,93]⟩,⟨378089447,[69,71,80,84,89]⟩,⟨378099473,[71,74,81,84,87]⟩,⟨378211848,[72,76,82,83,85]⟩,⟨378264390,[70,72,80,85,88]⟩,⟨378392280,[73,75,82,83,86]⟩,⟨378549257,[69,76,79,80,90]⟩,⟨378600563,[70,73,79,80,91]⟩,⟨378665212,[70,71,78,82,92]⟩,⟨378719911,[71,73,80,81,90]⟩,⟨378902800,[73,74,77,78,92]⟩,⟨378992251,[69,75,78,86,88]⟩,⟨379150203,[73,74,80,82,88]⟩,⟨379501718,[69,71,80,87,88]⟩,⟨379504125,[70,74,78,79,92]⟩,⟨379525090,[72,74,79,80,90]⟩,⟨379550003,[69,73,79,86,88]⟩,⟨379626922,[70,74,77,81,91]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor56OK : anchor56.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor56Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor56
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor56MaskEq : paint FiveBand.terminal 1397138381 417742 anchor56 = anchor56Mask := by decide +kernel

private def anchor57 : List Anchor := [⟨379739521,[71,73,81,86,87]⟩,⟨379785743,[71,76,77,82,89]⟩,⟨379789761,[72,76,78,83,88]⟩,⟨379823031,[70,74,78,86,88]⟩,⟨379839432,[69,75,83,84,86]⟩,⟨379866355,[71,73,77,84,89]⟩,⟨380130927,[71,75,79,83,88]⟩,⟨380137757,[70,71,80,81,91]⟩,⟨380170166,[69,72,77,87,89]⟩,⟨380197698,[71,73,79,84,88]⟩,⟨380224689,[72,76,78,81,89]⟩,⟨380467680,[70,71,79,84,89]⟩,⟨380540994,[73,75,79,85,86]⟩,⟨380667021,[69,75,80,81,90]⟩,⟨380758233,[69,72,82,84,88]⟩,⟨380835158,[73,74,81,84,86]⟩,⟨380837597,[69,71,78,81,93]⟩,⟨381087197,[69,71,81,86,88]⟩,⟨381252480,[69,70,77,78,95]⟩,⟨381269364,[70,75,77,79,92]⟩,⟨381301843,[70,72,78,80,93]⟩,⟨381349086,[71,75,82,84,86]⟩,⟨381487335,[69,72,81,85,88]⟩,⟨381687188,[72,74,81,82,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor57OK : anchor57.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor57Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor57
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor57MaskEq : paint FiveBand.terminal 1397138381 417742 anchor57 = anchor57Mask := by decide +kernel

private def anchor58 : List Anchor := [⟨381749224,[72,75,82,84,85]⟩,⟨381786664,[72,74,81,84,87]⟩,⟨381813465,[69,75,77,84,89]⟩,⟨381835392,[69,76,78,80,91]⟩,⟨381987803,[69,73,78,80,93]⟩,⟨382170327,[71,73,82,85,87]⟩,⟨382255357,[71,76,78,82,89]⟩,⟨382278983,[70,75,77,83,90]⟩,⟨382350587,[71,74,77,79,92]⟩,⟨382479971,[70,75,82,85,86]⟩,⟨382848052,[74,75,77,78,91]⟩,⟨383100826,[72,73,78,80,92]⟩,⟨383526851,[69,73,78,83,91]⟩,⟨383617293,[71,75,77,85,88]⟩,⟨383748240,[71,73,78,87,88]⟩,⟨384107993,[70,76,79,81,89]⟩,⟨384154871,[70,72,79,84,89]⟩,⟨384284293,[70,73,77,86,89]⟩,⟨384345962,[69,70,80,83,91]⟩,⟨384495945,[71,73,82,83,88]⟩,⟨384615636,[70,73,79,86,88]⟩,⟨385037987,[71,74,77,80,92]⟩,⟨385604840,[70,74,79,83,89]⟩,⟨385823866,[70,72,82,84,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor58OK : anchor58.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor58Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor58
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor58MaskEq : paint FiveBand.terminal 1397138381 417742 anchor58 = anchor58Mask := by decide +kernel

private def anchor59 : List Anchor := [⟨385875418,[73,74,78,79,91]⟩,⟨385921759,[69,73,77,87,89]⟩,⟨386158825,[69,72,78,83,92]⟩,⟨386453624,[71,72,79,81,91]⟩,⟨386495187,[69,74,78,85,89]⟩,⟨386514141,[72,73,79,83,89]⟩,⟨386914641,[70,71,79,85,89]⟩,⟨387053436,[70,73,78,80,93]⟩,⟨387708763,[70,74,81,82,89]⟩,⟨388202000,[72,76,82,83,87]⟩,⟨388453118,[70,72,82,83,89]⟩,⟨388657798,[71,76,77,83,89]⟩,⟨388940502,[69,73,80,87,88]⟩,⟨389655346,[73,76,79,84,87]⟩,⟨390000507,[72,73,77,85,89]⟩,⟨390621279,[72,75,83,84,85]⟩,⟨391477487,[69,72,81,87,88]⟩,⟨391516972,[73,75,81,85,86]⟩,⟨392078554,[69,75,78,84,90]⟩,⟨392158347,[71,72,80,84,89]⟩,⟨392208515,[70,72,80,81,92]⟩,⟨392475507,[71,76,77,85,88]⟩,⟨392677788,[70,74,77,80,93]⟩,⟨392709602,[70,74,79,86,88]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor59OK : anchor59.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor59Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor59
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor59MaskEq : paint FiveBand.terminal 1397138381 417742 anchor59 = anchor59Mask := by decide +kernel

private def anchor60 : List Anchor := [⟨394113865,[71,72,78,86,90]⟩,⟨394152327,[69,75,79,81,91]⟩,⟨394526560,[69,71,80,87,89]⟩,⟨394637649,[72,73,77,82,92]⟩,⟨394780255,[72,76,81,82,88]⟩,⟨395284592,[70,76,78,80,92]⟩,⟨395397002,[70,74,80,86,88]⟩,⟨396245458,[71,75,79,80,91]⟩,⟨397426025,[71,74,80,85,88]⟩,⟨397795982,[72,73,77,85,90]⟩,⟨398022420,[70,73,82,85,88]⟩,⟨398094473,[72,74,77,85,89]⟩,⟨398322733,[69,74,80,82,91]⟩,⟨399267642,[71,74,81,84,88]⟩,⟨399579313,[75,76,82,83,86]⟩,⟨399767600,[74,75,81,82,88]⟩,⟨401113216,[72,74,80,85,88]⟩,⟨401280990,[73,74,78,87,88]⟩,⟨401732796,[69,72,80,83,92]⟩,⟨402515616,[70,76,79,85,88]⟩,⟨404700268,[70,71,79,87,90]⟩,⟨405134759,[69,76,83,86,87]⟩,⟨406009226,[69,72,80,87,90]⟩,⟨407940940,[70,76,78,86,89]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor60OK : anchor60.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor60Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor60
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor60MaskEq : paint FiveBand.terminal 1397138381 417742 anchor60 = anchor60Mask := by decide +kernel

private def anchor61 : List Anchor := [⟨409910729,[72,76,78,82,91]⟩,⟨410124801,[72,75,77,85,90]⟩,⟨410326111,[69,76,82,83,89]⟩,⟨412449362,[70,76,78,85,90]⟩,⟨415153387,[73,74,81,85,88]⟩,⟨415676246,[70,71,81,87,90]⟩,⟨421745234,[71,73,78,79,95]⟩,⟨423839393,[73,74,79,82,92]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor61OK : anchor61.all soundAnchor=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def anchor61Mask : ℕ := eval% paint FiveBand.terminal 1397138381 417742 anchor61
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor61MaskEq : paint FiveBand.terminal 1397138381 417742 anchor61 = anchor61Mask := by decide +kernel

private theorem pairAll {as bs : List Anchor}
    (left : as.all soundAnchor = true) (right : bs.all soundAnchor = true) :
    (as ++ bs).all soundAnchor = true := by
  simp [List.all_append, left, right]

private theorem pairPaint {as bs : List Anchor} {left right : ℕ}
    (h₁ : paint FiveBand.terminal 1397138381 417742 as = left)
    (h₂ : paint FiveBand.terminal 1397138381 417742 bs = right) :
    paint FiveBand.terminal 1397138381 417742 (as ++ bs) = left ||| right := by
  rw [paint_append, h₁, h₂]

private def patch : List ℕ := ([2135,12409,65375,69274,70669,84472,152178,200627,275740,278216] : List ℕ)

private def agg1_3 : List Anchor := anchor1 ++ anchor2
private def agg1_3Mask : ℕ := anchor1Mask ||| anchor2Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg1_3OK : agg1_3.all soundAnchor = true :=
  pairAll (as := anchor1) (bs := anchor2) anchor1OK anchor2OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg1_3MaskEq : paint FiveBand.terminal 1397138381 417742 agg1_3 = agg1_3Mask :=
  pairPaint (as := anchor1) (bs := anchor2) (left := anchor1Mask) (right := anchor2Mask) anchor1MaskEq anchor2MaskEq

private def agg0_3 : List Anchor := anchor0 ++ agg1_3
private def agg0_3Mask : ℕ := anchor0Mask ||| agg1_3Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_3OK : agg0_3.all soundAnchor = true :=
  pairAll (as := anchor0) (bs := agg1_3) anchor0OK agg1_3OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_3MaskEq : paint FiveBand.terminal 1397138381 417742 agg0_3 = agg0_3Mask :=
  pairPaint (as := anchor0) (bs := agg1_3) (left := anchor0Mask) (right := agg1_3Mask) anchor0MaskEq agg1_3MaskEq

private def agg3_5 : List Anchor := anchor3 ++ anchor4
private def agg3_5Mask : ℕ := anchor3Mask ||| anchor4Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg3_5OK : agg3_5.all soundAnchor = true :=
  pairAll (as := anchor3) (bs := anchor4) anchor3OK anchor4OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg3_5MaskEq : paint FiveBand.terminal 1397138381 417742 agg3_5 = agg3_5Mask :=
  pairPaint (as := anchor3) (bs := anchor4) (left := anchor3Mask) (right := anchor4Mask) anchor3MaskEq anchor4MaskEq

private def agg5_7 : List Anchor := anchor5 ++ anchor6
private def agg5_7Mask : ℕ := anchor5Mask ||| anchor6Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg5_7OK : agg5_7.all soundAnchor = true :=
  pairAll (as := anchor5) (bs := anchor6) anchor5OK anchor6OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg5_7MaskEq : paint FiveBand.terminal 1397138381 417742 agg5_7 = agg5_7Mask :=
  pairPaint (as := anchor5) (bs := anchor6) (left := anchor5Mask) (right := anchor6Mask) anchor5MaskEq anchor6MaskEq

private def agg3_7 : List Anchor := agg3_5 ++ agg5_7
private def agg3_7Mask : ℕ := agg3_5Mask ||| agg5_7Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg3_7OK : agg3_7.all soundAnchor = true :=
  pairAll (as := agg3_5) (bs := agg5_7) agg3_5OK agg5_7OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg3_7MaskEq : paint FiveBand.terminal 1397138381 417742 agg3_7 = agg3_7Mask :=
  pairPaint (as := agg3_5) (bs := agg5_7) (left := agg3_5Mask) (right := agg5_7Mask) agg3_5MaskEq agg5_7MaskEq

private def agg0_7 : List Anchor := agg0_3 ++ agg3_7
private def agg0_7Mask : ℕ := agg0_3Mask ||| agg3_7Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_7OK : agg0_7.all soundAnchor = true :=
  pairAll (as := agg0_3) (bs := agg3_7) agg0_3OK agg3_7OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_7MaskEq : paint FiveBand.terminal 1397138381 417742 agg0_7 = agg0_7Mask :=
  pairPaint (as := agg0_3) (bs := agg3_7) (left := agg0_3Mask) (right := agg3_7Mask) agg0_3MaskEq agg3_7MaskEq

private def agg7_9 : List Anchor := anchor7 ++ anchor8
private def agg7_9Mask : ℕ := anchor7Mask ||| anchor8Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg7_9OK : agg7_9.all soundAnchor = true :=
  pairAll (as := anchor7) (bs := anchor8) anchor7OK anchor8OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg7_9MaskEq : paint FiveBand.terminal 1397138381 417742 agg7_9 = agg7_9Mask :=
  pairPaint (as := anchor7) (bs := anchor8) (left := anchor7Mask) (right := anchor8Mask) anchor7MaskEq anchor8MaskEq

private def agg9_11 : List Anchor := anchor9 ++ anchor10
private def agg9_11Mask : ℕ := anchor9Mask ||| anchor10Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg9_11OK : agg9_11.all soundAnchor = true :=
  pairAll (as := anchor9) (bs := anchor10) anchor9OK anchor10OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg9_11MaskEq : paint FiveBand.terminal 1397138381 417742 agg9_11 = agg9_11Mask :=
  pairPaint (as := anchor9) (bs := anchor10) (left := anchor9Mask) (right := anchor10Mask) anchor9MaskEq anchor10MaskEq

private def agg7_11 : List Anchor := agg7_9 ++ agg9_11
private def agg7_11Mask : ℕ := agg7_9Mask ||| agg9_11Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg7_11OK : agg7_11.all soundAnchor = true :=
  pairAll (as := agg7_9) (bs := agg9_11) agg7_9OK agg9_11OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg7_11MaskEq : paint FiveBand.terminal 1397138381 417742 agg7_11 = agg7_11Mask :=
  pairPaint (as := agg7_9) (bs := agg9_11) (left := agg7_9Mask) (right := agg9_11Mask) agg7_9MaskEq agg9_11MaskEq

private def agg11_13 : List Anchor := anchor11 ++ anchor12
private def agg11_13Mask : ℕ := anchor11Mask ||| anchor12Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg11_13OK : agg11_13.all soundAnchor = true :=
  pairAll (as := anchor11) (bs := anchor12) anchor11OK anchor12OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg11_13MaskEq : paint FiveBand.terminal 1397138381 417742 agg11_13 = agg11_13Mask :=
  pairPaint (as := anchor11) (bs := anchor12) (left := anchor11Mask) (right := anchor12Mask) anchor11MaskEq anchor12MaskEq

private def agg13_15 : List Anchor := anchor13 ++ anchor14
private def agg13_15Mask : ℕ := anchor13Mask ||| anchor14Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg13_15OK : agg13_15.all soundAnchor = true :=
  pairAll (as := anchor13) (bs := anchor14) anchor13OK anchor14OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg13_15MaskEq : paint FiveBand.terminal 1397138381 417742 agg13_15 = agg13_15Mask :=
  pairPaint (as := anchor13) (bs := anchor14) (left := anchor13Mask) (right := anchor14Mask) anchor13MaskEq anchor14MaskEq

private def agg11_15 : List Anchor := agg11_13 ++ agg13_15
private def agg11_15Mask : ℕ := agg11_13Mask ||| agg13_15Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg11_15OK : agg11_15.all soundAnchor = true :=
  pairAll (as := agg11_13) (bs := agg13_15) agg11_13OK agg13_15OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg11_15MaskEq : paint FiveBand.terminal 1397138381 417742 agg11_15 = agg11_15Mask :=
  pairPaint (as := agg11_13) (bs := agg13_15) (left := agg11_13Mask) (right := agg13_15Mask) agg11_13MaskEq agg13_15MaskEq

private def agg7_15 : List Anchor := agg7_11 ++ agg11_15
private def agg7_15Mask : ℕ := agg7_11Mask ||| agg11_15Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg7_15OK : agg7_15.all soundAnchor = true :=
  pairAll (as := agg7_11) (bs := agg11_15) agg7_11OK agg11_15OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg7_15MaskEq : paint FiveBand.terminal 1397138381 417742 agg7_15 = agg7_15Mask :=
  pairPaint (as := agg7_11) (bs := agg11_15) (left := agg7_11Mask) (right := agg11_15Mask) agg7_11MaskEq agg11_15MaskEq

private def agg0_15 : List Anchor := agg0_7 ++ agg7_15
private def agg0_15Mask : ℕ := agg0_7Mask ||| agg7_15Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_15OK : agg0_15.all soundAnchor = true :=
  pairAll (as := agg0_7) (bs := agg7_15) agg0_7OK agg7_15OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_15MaskEq : paint FiveBand.terminal 1397138381 417742 agg0_15 = agg0_15Mask :=
  pairPaint (as := agg0_7) (bs := agg7_15) (left := agg0_7Mask) (right := agg7_15Mask) agg0_7MaskEq agg7_15MaskEq

private def agg15_17 : List Anchor := anchor15 ++ anchor16
private def agg15_17Mask : ℕ := anchor15Mask ||| anchor16Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_17OK : agg15_17.all soundAnchor = true :=
  pairAll (as := anchor15) (bs := anchor16) anchor15OK anchor16OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_17MaskEq : paint FiveBand.terminal 1397138381 417742 agg15_17 = agg15_17Mask :=
  pairPaint (as := anchor15) (bs := anchor16) (left := anchor15Mask) (right := anchor16Mask) anchor15MaskEq anchor16MaskEq

private def agg17_19 : List Anchor := anchor17 ++ anchor18
private def agg17_19Mask : ℕ := anchor17Mask ||| anchor18Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg17_19OK : agg17_19.all soundAnchor = true :=
  pairAll (as := anchor17) (bs := anchor18) anchor17OK anchor18OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg17_19MaskEq : paint FiveBand.terminal 1397138381 417742 agg17_19 = agg17_19Mask :=
  pairPaint (as := anchor17) (bs := anchor18) (left := anchor17Mask) (right := anchor18Mask) anchor17MaskEq anchor18MaskEq

private def agg15_19 : List Anchor := agg15_17 ++ agg17_19
private def agg15_19Mask : ℕ := agg15_17Mask ||| agg17_19Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_19OK : agg15_19.all soundAnchor = true :=
  pairAll (as := agg15_17) (bs := agg17_19) agg15_17OK agg17_19OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_19MaskEq : paint FiveBand.terminal 1397138381 417742 agg15_19 = agg15_19Mask :=
  pairPaint (as := agg15_17) (bs := agg17_19) (left := agg15_17Mask) (right := agg17_19Mask) agg15_17MaskEq agg17_19MaskEq

private def agg19_21 : List Anchor := anchor19 ++ anchor20
private def agg19_21Mask : ℕ := anchor19Mask ||| anchor20Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg19_21OK : agg19_21.all soundAnchor = true :=
  pairAll (as := anchor19) (bs := anchor20) anchor19OK anchor20OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg19_21MaskEq : paint FiveBand.terminal 1397138381 417742 agg19_21 = agg19_21Mask :=
  pairPaint (as := anchor19) (bs := anchor20) (left := anchor19Mask) (right := anchor20Mask) anchor19MaskEq anchor20MaskEq

private def agg21_23 : List Anchor := anchor21 ++ anchor22
private def agg21_23Mask : ℕ := anchor21Mask ||| anchor22Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg21_23OK : agg21_23.all soundAnchor = true :=
  pairAll (as := anchor21) (bs := anchor22) anchor21OK anchor22OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg21_23MaskEq : paint FiveBand.terminal 1397138381 417742 agg21_23 = agg21_23Mask :=
  pairPaint (as := anchor21) (bs := anchor22) (left := anchor21Mask) (right := anchor22Mask) anchor21MaskEq anchor22MaskEq

private def agg19_23 : List Anchor := agg19_21 ++ agg21_23
private def agg19_23Mask : ℕ := agg19_21Mask ||| agg21_23Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg19_23OK : agg19_23.all soundAnchor = true :=
  pairAll (as := agg19_21) (bs := agg21_23) agg19_21OK agg21_23OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg19_23MaskEq : paint FiveBand.terminal 1397138381 417742 agg19_23 = agg19_23Mask :=
  pairPaint (as := agg19_21) (bs := agg21_23) (left := agg19_21Mask) (right := agg21_23Mask) agg19_21MaskEq agg21_23MaskEq

private def agg15_23 : List Anchor := agg15_19 ++ agg19_23
private def agg15_23Mask : ℕ := agg15_19Mask ||| agg19_23Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_23OK : agg15_23.all soundAnchor = true :=
  pairAll (as := agg15_19) (bs := agg19_23) agg15_19OK agg19_23OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_23MaskEq : paint FiveBand.terminal 1397138381 417742 agg15_23 = agg15_23Mask :=
  pairPaint (as := agg15_19) (bs := agg19_23) (left := agg15_19Mask) (right := agg19_23Mask) agg15_19MaskEq agg19_23MaskEq

private def agg23_25 : List Anchor := anchor23 ++ anchor24
private def agg23_25Mask : ℕ := anchor23Mask ||| anchor24Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg23_25OK : agg23_25.all soundAnchor = true :=
  pairAll (as := anchor23) (bs := anchor24) anchor23OK anchor24OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg23_25MaskEq : paint FiveBand.terminal 1397138381 417742 agg23_25 = agg23_25Mask :=
  pairPaint (as := anchor23) (bs := anchor24) (left := anchor23Mask) (right := anchor24Mask) anchor23MaskEq anchor24MaskEq

private def agg25_27 : List Anchor := anchor25 ++ anchor26
private def agg25_27Mask : ℕ := anchor25Mask ||| anchor26Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg25_27OK : agg25_27.all soundAnchor = true :=
  pairAll (as := anchor25) (bs := anchor26) anchor25OK anchor26OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg25_27MaskEq : paint FiveBand.terminal 1397138381 417742 agg25_27 = agg25_27Mask :=
  pairPaint (as := anchor25) (bs := anchor26) (left := anchor25Mask) (right := anchor26Mask) anchor25MaskEq anchor26MaskEq

private def agg23_27 : List Anchor := agg23_25 ++ agg25_27
private def agg23_27Mask : ℕ := agg23_25Mask ||| agg25_27Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg23_27OK : agg23_27.all soundAnchor = true :=
  pairAll (as := agg23_25) (bs := agg25_27) agg23_25OK agg25_27OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg23_27MaskEq : paint FiveBand.terminal 1397138381 417742 agg23_27 = agg23_27Mask :=
  pairPaint (as := agg23_25) (bs := agg25_27) (left := agg23_25Mask) (right := agg25_27Mask) agg23_25MaskEq agg25_27MaskEq

private def agg27_29 : List Anchor := anchor27 ++ anchor28
private def agg27_29Mask : ℕ := anchor27Mask ||| anchor28Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg27_29OK : agg27_29.all soundAnchor = true :=
  pairAll (as := anchor27) (bs := anchor28) anchor27OK anchor28OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg27_29MaskEq : paint FiveBand.terminal 1397138381 417742 agg27_29 = agg27_29Mask :=
  pairPaint (as := anchor27) (bs := anchor28) (left := anchor27Mask) (right := anchor28Mask) anchor27MaskEq anchor28MaskEq

private def agg29_31 : List Anchor := anchor29 ++ anchor30
private def agg29_31Mask : ℕ := anchor29Mask ||| anchor30Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg29_31OK : agg29_31.all soundAnchor = true :=
  pairAll (as := anchor29) (bs := anchor30) anchor29OK anchor30OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg29_31MaskEq : paint FiveBand.terminal 1397138381 417742 agg29_31 = agg29_31Mask :=
  pairPaint (as := anchor29) (bs := anchor30) (left := anchor29Mask) (right := anchor30Mask) anchor29MaskEq anchor30MaskEq

private def agg27_31 : List Anchor := agg27_29 ++ agg29_31
private def agg27_31Mask : ℕ := agg27_29Mask ||| agg29_31Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg27_31OK : agg27_31.all soundAnchor = true :=
  pairAll (as := agg27_29) (bs := agg29_31) agg27_29OK agg29_31OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg27_31MaskEq : paint FiveBand.terminal 1397138381 417742 agg27_31 = agg27_31Mask :=
  pairPaint (as := agg27_29) (bs := agg29_31) (left := agg27_29Mask) (right := agg29_31Mask) agg27_29MaskEq agg29_31MaskEq

private def agg23_31 : List Anchor := agg23_27 ++ agg27_31
private def agg23_31Mask : ℕ := agg23_27Mask ||| agg27_31Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg23_31OK : agg23_31.all soundAnchor = true :=
  pairAll (as := agg23_27) (bs := agg27_31) agg23_27OK agg27_31OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg23_31MaskEq : paint FiveBand.terminal 1397138381 417742 agg23_31 = agg23_31Mask :=
  pairPaint (as := agg23_27) (bs := agg27_31) (left := agg23_27Mask) (right := agg27_31Mask) agg23_27MaskEq agg27_31MaskEq

private def agg15_31 : List Anchor := agg15_23 ++ agg23_31
private def agg15_31Mask : ℕ := agg15_23Mask ||| agg23_31Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_31OK : agg15_31.all soundAnchor = true :=
  pairAll (as := agg15_23) (bs := agg23_31) agg15_23OK agg23_31OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg15_31MaskEq : paint FiveBand.terminal 1397138381 417742 agg15_31 = agg15_31Mask :=
  pairPaint (as := agg15_23) (bs := agg23_31) (left := agg15_23Mask) (right := agg23_31Mask) agg15_23MaskEq agg23_31MaskEq

private def agg0_31 : List Anchor := agg0_15 ++ agg15_31
private def agg0_31Mask : ℕ := agg0_15Mask ||| agg15_31Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_31OK : agg0_31.all soundAnchor = true :=
  pairAll (as := agg0_15) (bs := agg15_31) agg0_15OK agg15_31OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg0_31MaskEq : paint FiveBand.terminal 1397138381 417742 agg0_31 = agg0_31Mask :=
  pairPaint (as := agg0_15) (bs := agg15_31) (left := agg0_15Mask) (right := agg15_31Mask) agg0_15MaskEq agg15_31MaskEq

private def agg32_34 : List Anchor := anchor32 ++ anchor33
private def agg32_34Mask : ℕ := anchor32Mask ||| anchor33Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg32_34OK : agg32_34.all soundAnchor = true :=
  pairAll (as := anchor32) (bs := anchor33) anchor32OK anchor33OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg32_34MaskEq : paint FiveBand.terminal 1397138381 417742 agg32_34 = agg32_34Mask :=
  pairPaint (as := anchor32) (bs := anchor33) (left := anchor32Mask) (right := anchor33Mask) anchor32MaskEq anchor33MaskEq

private def agg31_34 : List Anchor := anchor31 ++ agg32_34
private def agg31_34Mask : ℕ := anchor31Mask ||| agg32_34Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_34OK : agg31_34.all soundAnchor = true :=
  pairAll (as := anchor31) (bs := agg32_34) anchor31OK agg32_34OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_34MaskEq : paint FiveBand.terminal 1397138381 417742 agg31_34 = agg31_34Mask :=
  pairPaint (as := anchor31) (bs := agg32_34) (left := anchor31Mask) (right := agg32_34Mask) anchor31MaskEq agg32_34MaskEq

private def agg34_36 : List Anchor := anchor34 ++ anchor35
private def agg34_36Mask : ℕ := anchor34Mask ||| anchor35Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg34_36OK : agg34_36.all soundAnchor = true :=
  pairAll (as := anchor34) (bs := anchor35) anchor34OK anchor35OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg34_36MaskEq : paint FiveBand.terminal 1397138381 417742 agg34_36 = agg34_36Mask :=
  pairPaint (as := anchor34) (bs := anchor35) (left := anchor34Mask) (right := anchor35Mask) anchor34MaskEq anchor35MaskEq

private def agg36_38 : List Anchor := anchor36 ++ anchor37
private def agg36_38Mask : ℕ := anchor36Mask ||| anchor37Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg36_38OK : agg36_38.all soundAnchor = true :=
  pairAll (as := anchor36) (bs := anchor37) anchor36OK anchor37OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg36_38MaskEq : paint FiveBand.terminal 1397138381 417742 agg36_38 = agg36_38Mask :=
  pairPaint (as := anchor36) (bs := anchor37) (left := anchor36Mask) (right := anchor37Mask) anchor36MaskEq anchor37MaskEq

private def agg34_38 : List Anchor := agg34_36 ++ agg36_38
private def agg34_38Mask : ℕ := agg34_36Mask ||| agg36_38Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg34_38OK : agg34_38.all soundAnchor = true :=
  pairAll (as := agg34_36) (bs := agg36_38) agg34_36OK agg36_38OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg34_38MaskEq : paint FiveBand.terminal 1397138381 417742 agg34_38 = agg34_38Mask :=
  pairPaint (as := agg34_36) (bs := agg36_38) (left := agg34_36Mask) (right := agg36_38Mask) agg34_36MaskEq agg36_38MaskEq

private def agg31_38 : List Anchor := agg31_34 ++ agg34_38
private def agg31_38Mask : ℕ := agg31_34Mask ||| agg34_38Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_38OK : agg31_38.all soundAnchor = true :=
  pairAll (as := agg31_34) (bs := agg34_38) agg31_34OK agg34_38OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_38MaskEq : paint FiveBand.terminal 1397138381 417742 agg31_38 = agg31_38Mask :=
  pairPaint (as := agg31_34) (bs := agg34_38) (left := agg31_34Mask) (right := agg34_38Mask) agg31_34MaskEq agg34_38MaskEq

private def agg38_40 : List Anchor := anchor38 ++ anchor39
private def agg38_40Mask : ℕ := anchor38Mask ||| anchor39Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg38_40OK : agg38_40.all soundAnchor = true :=
  pairAll (as := anchor38) (bs := anchor39) anchor38OK anchor39OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg38_40MaskEq : paint FiveBand.terminal 1397138381 417742 agg38_40 = agg38_40Mask :=
  pairPaint (as := anchor38) (bs := anchor39) (left := anchor38Mask) (right := anchor39Mask) anchor38MaskEq anchor39MaskEq

private def agg40_42 : List Anchor := anchor40 ++ anchor41
private def agg40_42Mask : ℕ := anchor40Mask ||| anchor41Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg40_42OK : agg40_42.all soundAnchor = true :=
  pairAll (as := anchor40) (bs := anchor41) anchor40OK anchor41OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg40_42MaskEq : paint FiveBand.terminal 1397138381 417742 agg40_42 = agg40_42Mask :=
  pairPaint (as := anchor40) (bs := anchor41) (left := anchor40Mask) (right := anchor41Mask) anchor40MaskEq anchor41MaskEq

private def agg38_42 : List Anchor := agg38_40 ++ agg40_42
private def agg38_42Mask : ℕ := agg38_40Mask ||| agg40_42Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg38_42OK : agg38_42.all soundAnchor = true :=
  pairAll (as := agg38_40) (bs := agg40_42) agg38_40OK agg40_42OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg38_42MaskEq : paint FiveBand.terminal 1397138381 417742 agg38_42 = agg38_42Mask :=
  pairPaint (as := agg38_40) (bs := agg40_42) (left := agg38_40Mask) (right := agg40_42Mask) agg38_40MaskEq agg40_42MaskEq

private def agg42_44 : List Anchor := anchor42 ++ anchor43
private def agg42_44Mask : ℕ := anchor42Mask ||| anchor43Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg42_44OK : agg42_44.all soundAnchor = true :=
  pairAll (as := anchor42) (bs := anchor43) anchor42OK anchor43OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg42_44MaskEq : paint FiveBand.terminal 1397138381 417742 agg42_44 = agg42_44Mask :=
  pairPaint (as := anchor42) (bs := anchor43) (left := anchor42Mask) (right := anchor43Mask) anchor42MaskEq anchor43MaskEq

private def agg44_46 : List Anchor := anchor44 ++ anchor45
private def agg44_46Mask : ℕ := anchor44Mask ||| anchor45Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg44_46OK : agg44_46.all soundAnchor = true :=
  pairAll (as := anchor44) (bs := anchor45) anchor44OK anchor45OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg44_46MaskEq : paint FiveBand.terminal 1397138381 417742 agg44_46 = agg44_46Mask :=
  pairPaint (as := anchor44) (bs := anchor45) (left := anchor44Mask) (right := anchor45Mask) anchor44MaskEq anchor45MaskEq

private def agg42_46 : List Anchor := agg42_44 ++ agg44_46
private def agg42_46Mask : ℕ := agg42_44Mask ||| agg44_46Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg42_46OK : agg42_46.all soundAnchor = true :=
  pairAll (as := agg42_44) (bs := agg44_46) agg42_44OK agg44_46OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg42_46MaskEq : paint FiveBand.terminal 1397138381 417742 agg42_46 = agg42_46Mask :=
  pairPaint (as := agg42_44) (bs := agg44_46) (left := agg42_44Mask) (right := agg44_46Mask) agg42_44MaskEq agg44_46MaskEq

private def agg38_46 : List Anchor := agg38_42 ++ agg42_46
private def agg38_46Mask : ℕ := agg38_42Mask ||| agg42_46Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg38_46OK : agg38_46.all soundAnchor = true :=
  pairAll (as := agg38_42) (bs := agg42_46) agg38_42OK agg42_46OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg38_46MaskEq : paint FiveBand.terminal 1397138381 417742 agg38_46 = agg38_46Mask :=
  pairPaint (as := agg38_42) (bs := agg42_46) (left := agg38_42Mask) (right := agg42_46Mask) agg38_42MaskEq agg42_46MaskEq

private def agg31_46 : List Anchor := agg31_38 ++ agg38_46
private def agg31_46Mask : ℕ := agg31_38Mask ||| agg38_46Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_46OK : agg31_46.all soundAnchor = true :=
  pairAll (as := agg31_38) (bs := agg38_46) agg31_38OK agg38_46OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_46MaskEq : paint FiveBand.terminal 1397138381 417742 agg31_46 = agg31_46Mask :=
  pairPaint (as := agg31_38) (bs := agg38_46) (left := agg31_38Mask) (right := agg38_46Mask) agg31_38MaskEq agg38_46MaskEq

private def agg46_48 : List Anchor := anchor46 ++ anchor47
private def agg46_48Mask : ℕ := anchor46Mask ||| anchor47Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_48OK : agg46_48.all soundAnchor = true :=
  pairAll (as := anchor46) (bs := anchor47) anchor46OK anchor47OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_48MaskEq : paint FiveBand.terminal 1397138381 417742 agg46_48 = agg46_48Mask :=
  pairPaint (as := anchor46) (bs := anchor47) (left := anchor46Mask) (right := anchor47Mask) anchor46MaskEq anchor47MaskEq

private def agg48_50 : List Anchor := anchor48 ++ anchor49
private def agg48_50Mask : ℕ := anchor48Mask ||| anchor49Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg48_50OK : agg48_50.all soundAnchor = true :=
  pairAll (as := anchor48) (bs := anchor49) anchor48OK anchor49OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg48_50MaskEq : paint FiveBand.terminal 1397138381 417742 agg48_50 = agg48_50Mask :=
  pairPaint (as := anchor48) (bs := anchor49) (left := anchor48Mask) (right := anchor49Mask) anchor48MaskEq anchor49MaskEq

private def agg46_50 : List Anchor := agg46_48 ++ agg48_50
private def agg46_50Mask : ℕ := agg46_48Mask ||| agg48_50Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_50OK : agg46_50.all soundAnchor = true :=
  pairAll (as := agg46_48) (bs := agg48_50) agg46_48OK agg48_50OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_50MaskEq : paint FiveBand.terminal 1397138381 417742 agg46_50 = agg46_50Mask :=
  pairPaint (as := agg46_48) (bs := agg48_50) (left := agg46_48Mask) (right := agg48_50Mask) agg46_48MaskEq agg48_50MaskEq

private def agg50_52 : List Anchor := anchor50 ++ anchor51
private def agg50_52Mask : ℕ := anchor50Mask ||| anchor51Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg50_52OK : agg50_52.all soundAnchor = true :=
  pairAll (as := anchor50) (bs := anchor51) anchor50OK anchor51OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg50_52MaskEq : paint FiveBand.terminal 1397138381 417742 agg50_52 = agg50_52Mask :=
  pairPaint (as := anchor50) (bs := anchor51) (left := anchor50Mask) (right := anchor51Mask) anchor50MaskEq anchor51MaskEq

private def agg52_54 : List Anchor := anchor52 ++ anchor53
private def agg52_54Mask : ℕ := anchor52Mask ||| anchor53Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg52_54OK : agg52_54.all soundAnchor = true :=
  pairAll (as := anchor52) (bs := anchor53) anchor52OK anchor53OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg52_54MaskEq : paint FiveBand.terminal 1397138381 417742 agg52_54 = agg52_54Mask :=
  pairPaint (as := anchor52) (bs := anchor53) (left := anchor52Mask) (right := anchor53Mask) anchor52MaskEq anchor53MaskEq

private def agg50_54 : List Anchor := agg50_52 ++ agg52_54
private def agg50_54Mask : ℕ := agg50_52Mask ||| agg52_54Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg50_54OK : agg50_54.all soundAnchor = true :=
  pairAll (as := agg50_52) (bs := agg52_54) agg50_52OK agg52_54OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg50_54MaskEq : paint FiveBand.terminal 1397138381 417742 agg50_54 = agg50_54Mask :=
  pairPaint (as := agg50_52) (bs := agg52_54) (left := agg50_52Mask) (right := agg52_54Mask) agg50_52MaskEq agg52_54MaskEq

private def agg46_54 : List Anchor := agg46_50 ++ agg50_54
private def agg46_54Mask : ℕ := agg46_50Mask ||| agg50_54Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_54OK : agg46_54.all soundAnchor = true :=
  pairAll (as := agg46_50) (bs := agg50_54) agg46_50OK agg50_54OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_54MaskEq : paint FiveBand.terminal 1397138381 417742 agg46_54 = agg46_54Mask :=
  pairPaint (as := agg46_50) (bs := agg50_54) (left := agg46_50Mask) (right := agg50_54Mask) agg46_50MaskEq agg50_54MaskEq

private def agg54_56 : List Anchor := anchor54 ++ anchor55
private def agg54_56Mask : ℕ := anchor54Mask ||| anchor55Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg54_56OK : agg54_56.all soundAnchor = true :=
  pairAll (as := anchor54) (bs := anchor55) anchor54OK anchor55OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg54_56MaskEq : paint FiveBand.terminal 1397138381 417742 agg54_56 = agg54_56Mask :=
  pairPaint (as := anchor54) (bs := anchor55) (left := anchor54Mask) (right := anchor55Mask) anchor54MaskEq anchor55MaskEq

private def agg56_58 : List Anchor := anchor56 ++ anchor57
private def agg56_58Mask : ℕ := anchor56Mask ||| anchor57Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg56_58OK : agg56_58.all soundAnchor = true :=
  pairAll (as := anchor56) (bs := anchor57) anchor56OK anchor57OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg56_58MaskEq : paint FiveBand.terminal 1397138381 417742 agg56_58 = agg56_58Mask :=
  pairPaint (as := anchor56) (bs := anchor57) (left := anchor56Mask) (right := anchor57Mask) anchor56MaskEq anchor57MaskEq

private def agg54_58 : List Anchor := agg54_56 ++ agg56_58
private def agg54_58Mask : ℕ := agg54_56Mask ||| agg56_58Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg54_58OK : agg54_58.all soundAnchor = true :=
  pairAll (as := agg54_56) (bs := agg56_58) agg54_56OK agg56_58OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg54_58MaskEq : paint FiveBand.terminal 1397138381 417742 agg54_58 = agg54_58Mask :=
  pairPaint (as := agg54_56) (bs := agg56_58) (left := agg54_56Mask) (right := agg56_58Mask) agg54_56MaskEq agg56_58MaskEq

private def agg58_60 : List Anchor := anchor58 ++ anchor59
private def agg58_60Mask : ℕ := anchor58Mask ||| anchor59Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg58_60OK : agg58_60.all soundAnchor = true :=
  pairAll (as := anchor58) (bs := anchor59) anchor58OK anchor59OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg58_60MaskEq : paint FiveBand.terminal 1397138381 417742 agg58_60 = agg58_60Mask :=
  pairPaint (as := anchor58) (bs := anchor59) (left := anchor58Mask) (right := anchor59Mask) anchor58MaskEq anchor59MaskEq

private def agg60_62 : List Anchor := anchor60 ++ anchor61
private def agg60_62Mask : ℕ := anchor60Mask ||| anchor61Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg60_62OK : agg60_62.all soundAnchor = true :=
  pairAll (as := anchor60) (bs := anchor61) anchor60OK anchor61OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg60_62MaskEq : paint FiveBand.terminal 1397138381 417742 agg60_62 = agg60_62Mask :=
  pairPaint (as := anchor60) (bs := anchor61) (left := anchor60Mask) (right := anchor61Mask) anchor60MaskEq anchor61MaskEq

private def agg58_62 : List Anchor := agg58_60 ++ agg60_62
private def agg58_62Mask : ℕ := agg58_60Mask ||| agg60_62Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg58_62OK : agg58_62.all soundAnchor = true :=
  pairAll (as := agg58_60) (bs := agg60_62) agg58_60OK agg60_62OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg58_62MaskEq : paint FiveBand.terminal 1397138381 417742 agg58_62 = agg58_62Mask :=
  pairPaint (as := agg58_60) (bs := agg60_62) (left := agg58_60Mask) (right := agg60_62Mask) agg58_60MaskEq agg60_62MaskEq

private def agg54_62 : List Anchor := agg54_58 ++ agg58_62
private def agg54_62Mask : ℕ := agg54_58Mask ||| agg58_62Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg54_62OK : agg54_62.all soundAnchor = true :=
  pairAll (as := agg54_58) (bs := agg58_62) agg54_58OK agg58_62OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg54_62MaskEq : paint FiveBand.terminal 1397138381 417742 agg54_62 = agg54_62Mask :=
  pairPaint (as := agg54_58) (bs := agg58_62) (left := agg54_58Mask) (right := agg58_62Mask) agg54_58MaskEq agg58_62MaskEq

private def agg46_62 : List Anchor := agg46_54 ++ agg54_62
private def agg46_62Mask : ℕ := agg46_54Mask ||| agg54_62Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_62OK : agg46_62.all soundAnchor = true :=
  pairAll (as := agg46_54) (bs := agg54_62) agg46_54OK agg54_62OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg46_62MaskEq : paint FiveBand.terminal 1397138381 417742 agg46_62 = agg46_62Mask :=
  pairPaint (as := agg46_54) (bs := agg54_62) (left := agg46_54Mask) (right := agg54_62Mask) agg46_54MaskEq agg54_62MaskEq

private def agg31_62 : List Anchor := agg31_46 ++ agg46_62
private def agg31_62Mask : ℕ := agg31_46Mask ||| agg46_62Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_62OK : agg31_62.all soundAnchor = true :=
  pairAll (as := agg31_46) (bs := agg46_62) agg31_46OK agg46_62OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem agg31_62MaskEq : paint FiveBand.terminal 1397138381 417742 agg31_62 = agg31_62Mask :=
  pairPaint (as := agg31_46) (bs := agg46_62) (left := agg31_46Mask) (right := agg46_62Mask) agg31_46MaskEq agg46_62MaskEq

private def anchors : List Anchor := agg0_31 ++ agg31_62
private def unionMask : ℕ := agg0_31Mask ||| agg31_62Mask
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem allOK : anchors.all soundAnchor = true :=
  pairAll (as := agg0_31) (bs := agg31_62) agg0_31OK agg31_62OK
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem unionEq : paint FiveBand.terminal 1397138381 417742 anchors = unionMask :=
  pairPaint (as := agg0_31) (bs := agg31_62) (left := agg0_31Mask) (right := agg31_62Mask) agg0_31MaskEq agg31_62MaskEq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem unionFull : unionMask ||| mark patch=2^417742-1 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem patchOK :
    patch.all (fun j => ([5564,9049,36464,71705,120377,141507,153753,160978,174436,205217,265710,298928,312935,316273,336491,415707,419876,430150,483116,487015,488410,502213,569919,618368,693481,695957,866404,866500,867305,880412,883959,892036,908400,929060,987937,1019263,1065424,1131978,1145788,1156713,1188538,1191699,1212649,1221681,1287137,1319171,1322708,1494775,1521822,1526043,1528078,1548189,1554915,1569552,1581720,1631506,1684614,1718138,1752536,1765568,1776085,1794990,1804532,1826122,1887220,1941263,2075706,2089401,2089418,2092920,2123832,2168202,2171297,2317649,2321434,2344599,2462024,2465696,2483114,2487276,2623042,2633979,2662896,2664239,2724707,2733066,2763785,2810898,2813420,2813459,2821999,2830006,2834194,2857462,2857581,2864210,2889343,2989637,3006976,3047004,3064606,3090531,3134153,3134402,3134517,3140919,3155799,3189980,3195217,3200641,3244772,3282383,3296604,3314880] : List ℕ).contains (417741+j)) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro q lower upper outside
  let i := q-1397138381
  have inside : i<417742 := by dsimp [i]; omega
  have covered : (paint FiveBand.terminal 1397138381 417742 anchors ||| mark patch).testBit i=true := by
    rw [unionEq,unionFull,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true inside
  rw [Nat.testBit_or,Bool.or_eq_true] at covered
  have core : (paint FiveBand.terminal 1397138381 417742 anchors).testBit i=true := by
    refine covered.resolve_right (fun flag => outside ?_)
    have selected := List.contains_iff_mem.mp (List.all_eq_true.mp patchOK i ((mark_mem patch i).mp flag))
    have shift : 417741+i=q-1396720640 := by dsimp [i]; omega
    exact shift ▸ selected
  obtain ⟨entry,member,bit⟩ := locate FiveBand.terminal 1397138381 417742 i anchors core
  exact positive q lower upper entry (List.all_eq_true.mp allOK entry member) bit

end R85AnchorCoverage
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := R85AnchorCoverage.result
