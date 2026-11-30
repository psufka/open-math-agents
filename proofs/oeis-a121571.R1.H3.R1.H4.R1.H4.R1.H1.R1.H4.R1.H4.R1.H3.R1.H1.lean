import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace Index83
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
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
theorem index_iff (k q : ℕ) :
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

end Index83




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

theorem row69 : checkBounds 69 10 1400062573=true := by decide +kernel
theorem row70 : checkBounds 70 9 1417710523=true := by decide +kernel
theorem row71 : checkBounds 71 8 1417710523=true := by decide +kernel
theorem row72 : checkBounds 72 7 1417710523=true := by decide +kernel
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
  rw [Index83.index_iff,Limits.bounded k c cap q check bound,row]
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

namespace Balanced
open FourthQuotientCount
def reverseRows (c : ℕ) (rows : List ℕ) := (List.range (c+1)).map (fun j => lookup rows (c-j))

def runRows (w : ℕ → ℕ) (c d : ℕ) (seed : List ℕ) (ids : List ℕ) :=
  (ids.map w).foldr (FourthQuotientCount.advance c d) seed

theorem runRows_cons (w : ℕ → ℕ) (c d : ℕ) (seed : List ℕ) (i : ℕ) (xs : List ℕ) :
    runRows w c d seed (i::xs)=FourthQuotientCount.advance c d (w i) (runRows w c d seed xs) := rfl
end Balanced

namespace BalancedWindows
open FourthWindow
def reverseTable (c : ℕ) (table : List Window) := (List.range (c+1)).map fun i => row table (c-i)
def reverseLimits (c : ℕ) (bounds : List ℕ) := (List.range (c+1)).map fun i => limit bounds (c-i)
end BalancedWindows

namespace FourthWindowCheckpoint
open FourthWindow
def reverseSaved (c : ℕ) (s : Saved) : Saved :=
  pack (BalancedWindows.reverseTable c (unpack s))
end FourthWindowCheckpoint

namespace Low151
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint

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

abbrev cap : ℕ := 343932925

def Corr (s : Saved) (dense lo hi : List ℕ) : Prop :=
  ∀ k q, k ≤ 6 → q ≤ cap → limit lo k ≤ q → q < limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup dense k).testBit q

def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 7).all fun k => decide (
    (limit t.lo k < limit t.hi k →
        limit lo k ≤ limit t.lo k ∧ limit t.hi k ≤ limit hi k) ∧
    (k < 6 → limit t.lo (k+1) < limit t.hi (k+1) →
        t.weight < limit t.hi (k+1) →
        limit lo k ≤ limit t.lo (k+1) - t.weight ∧
        limit t.hi (k+1) - t.weight ≤ limit hi k))

theorem one (s : Saved) (dense lo hi : List ℕ) (t : Step)
    (legal : fitsOne lo hi t = true) (prior : Corr s dense lo hi) :
    Corr (runOne s t) (FourthQuotientCount.advance 6 cap t.weight dense) t.lo t.hi := by
  intro k q hk hq lower upper
  have demand (i : ℕ) (bound : i ≤ 6) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have bounds := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have old := prior k q hk hq (bounds.1.trans lower) (lt_of_lt_of_le upper bounds.2)
  have ix : k < 7 := by omega
  rw [at_row _ _ _ hk]
  simp only [FourthQuotientCount.advance,lookup,List.getElem?_map,List.getElem?_range ix,
    Option.map_some,Option.getD_some]
  cases k with
  | zero => rw [next,clip_bit _ lower upper]; exact old
  | succ j =>
    rw [next,expand_union,Nat.testBit_lor,clip_bit _ lower upper,clip_bit _ lower upper,expand_shift]
    by_cases fits : t.weight ≤ cap
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Nat.testBit_shiftLeft,old]
      by_cases reaches : t.weight ≤ q
      · have jr : j ≤ 6 := by omega
        have prev := (demand j jr).2 (by omega) (lt_of_le_of_lt lower upper) (by omega)
        have prevLo : limit lo j ≤ q-t.weight := prev.1.trans (Nat.sub_le_sub_right lower _)
        have prevHi : q-t.weight < limit hi j := lt_of_lt_of_le (by omega) prev.2
        have smaller := prior j (q-t.weight) jr (by omega) prevLo prevHi
        rw [FourthQuotientCount.trim_bit _ _ _ (show q-t.weight ≤ cap-t.weight by omega),smaller]
      · simp [reaches]
    · simp [newCell,fits,Nat.testBit_shiftLeft,show ¬ t.weight ≤ q by omega,old]

def legal : List ℕ → List ℕ → List Step → Bool
  | _, _, [] => true
  | lo, hi, t::ts => fitsOne lo hi t && legal t.lo t.hi ts

def lastLo (lo : List ℕ) : List Step → List ℕ
  | [] => lo
  | t::ts => lastLo t.lo ts

def lastHi (hi : List ℕ) : List Step → List ℕ
  | [] => hi
  | t::ts => lastHi t.hi ts

theorem append_dense (cost : ℕ → ℕ) (old newer : List ℕ) (dense : List ℕ) :
    _root_.Balanced.runRows cost 6 cap dense (newer ++ old) =
      _root_.Balanced.runRows cost 6 cap (_root_.Balanced.runRows cost 6 cap dense old) newer := by
  induction newer with
  | nil => rfl
  | cons i more ih => simp only [List.cons_append, _root_.Balanced.runRows_cons, ih]

theorem check_run (cost : ℕ → ℕ) (ids : List ℕ) (steps : List Step)
    (s : Saved) (dense lo hi : List ℕ)
    (weights : ids.map cost = steps.map Step.weight)
    (valid : legal lo hi steps=true) (prior : Corr s dense lo hi) :
    Corr (run s steps) (_root_.Balanced.runRows cost 6 cap dense ids.reverse)
      (lastLo lo steps) (lastHi hi steps) := by
  induction steps generalizing ids s dense lo hi with
  | nil =>
    cases ids with
    | nil => exact prior
    | cons i is => simp at weights
  | cons t ts ih =>
    cases ids with
    | nil => simp at weights
    | cons i is =>
      have pair := List.cons.inj (show cost i :: is.map cost=t.weight :: ts.map Step.weight from weights)
      have ok := Bool.and_eq_true_iff.mp valid
      have start := one s dense lo hi t ok.1 prior
      have single : _root_.Balanced.runRows cost 6 cap dense [i] =
          FourthQuotientCount.advance 6 cap (cost i) dense := rfl
      rw [List.reverse_cons,append_dense,single,pair.1]
      exact ih is (runOne s t) _ t.lo t.hi pair.2 ok.2 start

theorem start (lo hi : List ℕ) : Corr seed [1] lo hi := by
  intro k q _ _ _ _
  cases k with
  | zero => simp [seed,row,unpack,expanded,lookup]
  | succ k => simp [seed,row,unpack,expanded,empty,lookup]

theorem flip (s : Saved) (dense lo hi : List ℕ) (prior : Corr s dense
    (_root_.BalancedWindows.reverseLimits 6 lo) (_root_.BalancedWindows.reverseLimits 6 hi)) :
    Corr (reverseSaved 6 s) (_root_.Balanced.reverseRows 6 dense) lo hi := by
  intro k q hk hq lower upper
  have ix : k<7 := by omega
  have rk : 6-k<7 := by omega
  have again : 6-(6-k)=k := by omega
  have reverse_limit (xs : List ℕ) : limit (_root_.BalancedWindows.reverseLimits 6 xs) (6-k)=limit xs k := by
    simp [limit,_root_.BalancedWindows.reverseLimits,List.getElem?_range rk,again]
  have hit := prior (6-k) q (by omega) hq
    (by rw [reverse_limit]; exact lower) (by rw [reverse_limit]; exact upper)
  rw [reverseSaved, unpack_pack]
  simpa [_root_.BalancedWindows.reverseTable,_root_.Balanced.reverseRows,row,lookup,List.getElem?_range ix] using hit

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

private theorem transfer_rows {s t : Saved} {dense lo hi : List ℕ}
    (same : ∀ k≤6, row (unpack s) k = row (unpack t) k)
    (corr : Corr t dense lo hi) : Corr s dense lo hi := by
  intro k q hk hq lower upper
  rw [same k hk]
  exact corr k q hk hq lower upper

end Low151

namespace Low151
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint
open FourthExchange
open scoped Classical
private def initialLo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def initialHi : List ℕ := [343930679,343931845,343932388,343932736,343932855,343932916,343932926]
private theorem initialGood : Corr seed [1] initialLo initialHi := start _ _
private def down01Steps : List Step := [⟨10,[0,0,0,0,0,23802177,335544318],[343927742,343930689,343931855,343932398,343932746,343932865,343932926]⟩,⟨61,[0,0,0,0,0,23802177,335544318],[343923955,343927803,343930750,343931916,343932459,343932807,343932926]⟩,⟨119,[0,0,0,0,0,23802177,335544318],[343916265,343924074,343927922,343930869,343932035,343932578,343932926]⟩,⟨348,[0,0,0,0,0,23802177,335544318],[343904839,343916613,343924422,343928270,343931217,343932383,343932926]⟩,⟨543,[0,0,0,0,0,23802177,335544318],[343891137,343905382,343917156,343924965,343928813,343931760,343932926]⟩,⟨1166,[0,0,0,0,0,23802177,335544318],[343871971,343892303,343906548,343918322,343926131,343929979,343932926]⟩]
private def down01Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down01Hi : List ℕ := [343871971,343892303,343906548,343918322,343926131,343929979,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down01State : Saved := eval% run seed down01Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down01Edge : run seed down01Steps = down01State := by decide +kernel
private def down01Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 [1] [1166,543,348,119,61,10]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down01Good : Corr down01State down01Dense down01Lo down01Hi := by
  have weights : ([10,61,119,348,543,1166] : List ℕ).map id = down01Steps.map Step.weight := by decide +kernel
  have demand : legal initialLo initialHi down01Steps = true := by decide +kernel
  have proof := check_run id [10,61,119,348,543,1166] down01Steps seed [1] initialLo initialHi weights demand initialGood
  rw [down01Edge] at proof
  exact proof

private def down02Steps : List Step := [⟨2947,[0,0,0,0,0,23802177,335544318],[343842041,343874918,343895250,343909495,343921269,343929078,343932926]⟩,⟨3848,[0,0,0,0,0,23802177,335544318],[343795400,343845889,343878766,343899098,343913343,343925117,343932926]⟩,⟨7809,[0,0,0,0,0,23802177,335544318],[343745518,343803209,343853698,343886575,343906907,343921152,343932926]⟩,⟨11774,[0,0,0,0,0,23802177,335544318],[343673329,343757292,343814983,343865472,343898349,343918681,343932926]⟩,⟨14245,[0,0,0,0,0,23802177,335544318],[343581692,343687574,343771537,343829228,343879717,343912594,343932926]⟩,⟨20332,[0,0,0,0,0,23802177,335544318],[343483698,343602024,343707906,343791869,343849560,343900049,343932926]⟩,⟨32877,[0,0,0,0,0,23802177,335544318],[343354283,343516575,343634901,343740783,343824746,343882437,343932926]⟩,⟨50489,[0,0,0,0,0,23802177,335544318],[343207029,343404772,343567064,343685390,343791272,343875235,343932926]⟩,⟨57691,[0,0,0,0,0,23802177,335544318],[343003294,343264720,343462463,343624755,343743081,343848963,343932926]⟩,⟨83963,[0,0,0,0,0,23802177,335544318],[342718385,343087257,343348683,343546426,343708718,343827044,343932926]⟩]
private def down02Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down02Hi : List ℕ := [342718385,343087257,343348683,343546426,343708718,343827044,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down02State : Saved := eval% run down01State down02Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down02Edge : run down01State down02Steps = down02State := by decide +kernel
private def down02Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down01Dense [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down02Good : Corr down02State down02Dense down02Lo down02Hi := by
  have weights : ([2947,3848,7809,11774,14245,20332,32877,50489,57691,83963] : List ℕ).map id = down02Steps.map Step.weight := by decide +kernel
  have demand : legal down01Lo down01Hi down02Steps = true := by decide +kernel
  have proof := check_run id [2947,3848,7809,11774,14245,20332,32877,50489,57691,83963] down02Steps down01State down01Dense down01Lo down01Hi weights demand down01Good
  rw [down02Edge] at proof
  exact proof

private def down03Steps : List Step := [⟨105882,[0,0,0,0,0,23802177,335544318],[342390682,342824267,343193139,343454565,343652308,343814600,343932926]⟩,⟨118326,[0,0,0,0,0,23802177,335544318],[342040046,342509008,342942593,343311465,343572891,343770634,343932926]⟩,⟨162292,[0,0,0,0,0,23802177,335544318],[341656173,342202338,342671300,343104885,343473757,343735183,343932926]⟩,⟨197743,[0,0,0,0,0,23802177,335544318],[341265757,341853916,342400081,342869043,343302628,343671500,343932926]⟩,⟨261426,[0,0,0,0,0,23802177,335544318],[340847819,341527183,342115342,342661507,343130469,343564054,343932926]⟩,⟨368872,[0,0,0,0,0,23802177,335544318],[340132755,341216691,341896055,342484214,343030379,343499341,343932926]⟩,⟨433585,[0,0,0,0,0,23802177,335544318],[339339257,340566340,341650276,342329640,342917799,343463964,343932926]⟩,⟨468962,[0,0,0,0,0,23802177,335544318],[338340405,339808219,341035302,342119238,342798602,343386761,343932926]⟩,⟨546165,[0,0,0,0,0,23802177,335544318],[337331149,338886570,340354384,341581467,342665403,343344767,343932926]⟩,⟨588159,[0,0,0,0,0,23802177,335544318],[335865623,337919308,339474729,340942543,342169626,343253562,343932926]⟩]
private def down03Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down03Hi : List ℕ := [335865623,337919308,339474729,340942543,342169626,343253562,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down03State : Saved := eval% run down02State down03Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down03Edge : run down02State down03Steps = down03State := by decide +kernel
private def down03Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down02Dense [588159,546165,468962,433585,368872,261426,197743,162292,118326,105882]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down03Good : Corr down03State down03Dense down03Lo down03Hi := by
  have weights : ([105882,118326,162292,197743,261426,368872,433585,468962,546165,588159] : List ℕ).map id = down03Steps.map Step.weight := by decide +kernel
  have demand : legal down02Lo down02Hi down03Steps = true := by decide +kernel
  have proof := check_run id [105882,118326,162292,197743,261426,368872,433585,468962,546165,588159] down03Steps down02State down02Dense down02Lo down02Hi weights demand down02Good
  rw [down03Edge] at proof
  exact proof

private def down04Steps : List Step := [⟨679364,[0,0,0,0,0,23802177,335544318],[334378797,336544987,338598672,340154093,341621907,342848990,343932926]⟩,⟨1083936,[0,0,0,0,0,23802177,335544318],[332931178,335462733,337628923,339682608,341238029,342705843,343932926]⟩,⟨1227083,[0,0,0,0,0,23802177,335544318],[331216962,334158261,336689816,338856006,340909691,342465112,343932926]⟩,⟨1467814,[0,0,0,0,0,23802177,335544318],[329443958,332684776,335626075,338157630,340323820,342377505,343932926]⟩,⟨1555421,[0,0,0,0,0,23802177,335544318],[327267108,330999379,334240197,337181496,339713051,341879241,343932926]⟩,⟨2053685,[0,0,0,0,0,23802177,335544318],[325043186,329320793,333053064,336293882,339235181,341766736,343932926]⟩,⟨2166190,[0,0,0,0,0,23802177,335544318],[322737363,327209376,331486983,335219254,338460072,341401371,343932926]⟩,⟨2531555,[0,0,0,0,0,23802177,335544318],[319723654,325268918,329740931,334018538,337750809,340991627,343932926]⟩,⟨2941299,[0,0,0,0,0,23802177,335544318],[316883753,322664953,328210217,332682230,336959837,340692108,343932926]⟩,⟨3240818,[0,0,0,0,0,23802177,335544318],[313848994,320124571,325905771,331451035,335923048,340200655,343932926]⟩]
private def down04Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down04Hi : List ℕ := [313848994,320124571,325905771,331451035,335923048,340200655,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down04State : Saved := eval% run down03State down04Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down04Edge : run down03State down04Steps = down04State := by decide +kernel
private def down04Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down03Dense [3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down04Good : Corr down04State down04Dense down04Lo down04Hi := by
  have weights : ([679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818] : List ℕ).map id = down04Steps.map Step.weight := by decide +kernel
  have demand : legal down03Lo down03Hi down04Steps = true := by decide +kernel
  have proof := check_run id [679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818] down04Steps down03State down03Dense down03Lo down03Hi weights demand down03Good
  rw [down04Edge] at proof
  exact proof

private def down05Steps : List Step := [⟨3732271,[0,0,0,0,0,23802177,335544318],[311046935,317581265,323856842,329638042,335183306,339655319,343932926]⟩,⟨4277607,[0,0,0,0,0,23802177,335544318],[307065711,315324542,321858872,328134449,333915649,339460913,343932926]⟩,⟨4472013,[0,0,0,0,0,23802177,335544318],[301233668,311537724,319796555,326330885,332606462,338387662,343932926]⟩,⟨5545264,[0,0,0,0,0,23802177,335544318],[295715441,306778932,317082988,325341819,331876149,338151726,343932926]⟩,⟨5781200,[0,0,0,0,0,23802177,335544318],[290038064,301496641,312560132,322864188,331123019,337657349,343932926]⟩,⟨6275577,[0,0,0,0,0,23802177,335544318],[284033243,296313641,307772218,318835709,329139765,337398596,343932926]⟩,⟨6534330,[0,0,0,0,0,23802177,335544318],[276972537,290567573,302847971,314306548,325370039,335674095,343932926]⟩,⟨8258831,[0,0,0,0,0,23802177,335544318],[271175524,285231368,298826404,311106802,322565379,333628870,343932926]⟩,⟨10304056,[0,0,0,0,0,23802177,335544318],[264941555,281479580,295535424,309130460,321410858,332869435,343932926]⟩,⟨11063491,[0,0,0,0,0,23802177,335544318],[257828086,276005046,292543071,306598915,320193951,332474349,343932926]⟩]
private def down05Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down05Hi : List ℕ := [257828086,276005046,292543071,306598915,320193951,332474349,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down05State : Saved := eval% run down04State down05Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down05Edge : run down04State down05Steps = down05State := by decide +kernel
private def down05Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down04Dense [11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down05Good : Corr down05State down05Dense down05Lo down05Hi := by
  have weights : ([3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491] : List ℕ).map id = down05Steps.map Step.weight := by decide +kernel
  have demand : legal down04Lo down04Hi down05Steps = true := by decide +kernel
  have proof := check_run id [3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491] down05Steps down04State down04Dense down04Lo down04Hi weights demand down04Good
  rw [down05Edge] at proof
  exact proof

private def down06Steps : List Step := [⟨11458577,[0,0,0,0,0,23802177,335544318],[249351869,269286663,287463623,304001648,318057492,331652528,343932926]⟩,⟨12280398,[0,0,0,0,0,23802177,335544318],[239815124,261632267,281567061,299744021,316282046,330337890,343932926]⟩,⟨13595036,[0,0,0,0,0,23802177,335544318],[230936908,253410160,275227303,295162097,313339057,329877082,343932926]⟩,⟨14055844,[0,0,0,0,0,23802177,335544318],[220462171,244992752,267466004,289283147,309217941,327394901,343932926]⟩,⟨16538025,[0,0,0,0,0,23802177,335544318],[211021698,237000196,261530777,284004029,305821172,325755966,343932926]⟩]
private def down06Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down06Hi : List ℕ := [211021698,237000196,261530777,284004029,305821172,325755966,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down06State : Saved := eval% run down05State down06Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down06Edge : run down05State down06Steps = down06State := by decide +kernel
private def down06Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down05Dense [16538025,14055844,13595036,12280398,11458577]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down06Good : Corr down06State down06Dense down06Lo down06Hi := by
  have weights : ([11458577,12280398,13595036,14055844,16538025] : List ℕ).map id = down06Steps.map Step.weight := by decide +kernel
  have demand : legal down05Lo down05Hi down06Steps = true := by decide +kernel
  have proof := check_run id [11458577,12280398,13595036,14055844,16538025] down06Steps down05State down05Dense down05Lo down05Hi weights demand down05Good
  rw [down06Edge] at proof
  exact proof

private def down07Steps : List Step := [⟨18176960,[0,0,0,0,0,23802177,335544318],[202472625,229198658,255177156,279707737,302180989,323998132,343932926]⟩,⟨19934794,[0,0,0,0,0,23802177,335544318],[191698874,222407419,249133452,275111950,299642531,322115783,343932926]⟩,⟨21817143,[0,0,0,0,0,23802177,335544318],[176504042,213516017,244224562,270950595,296929093,321459674,343932926]⟩,⟨22473252,[0,0,0,0,0,23802177,335544318],[159998328,198977294,235989269,266697814,293423847,319402345,343932926]⟩,⟨24530581,[0,0,0,0,0,23802177,335544318],[144537555,184528909,223507875,260519850,291228395,317954428,343932926]⟩]
private def down07Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down07Hi : List ℕ := [144537555,184528909,223507875,260519850,291228395,317954428,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07State : Saved := eval% run down06State down07Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Edge : run down06State down07Steps = down07State := by decide +kernel
private def down07Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down06Dense [24530581,22473252,21817143,19934794,18176960]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Good : Corr down07State down07Dense down07Lo down07Hi := by
  have weights : ([18176960,19934794,21817143,22473252,24530581] : List ℕ).map id = down07Steps.map Step.weight := by decide +kernel
  have demand : legal down06Lo down06Hi down07Steps = true := by decide +kernel
  have proof := check_run id [18176960,19934794,21817143,22473252,24530581] down07Steps down06State down06Dense down06Lo down06Hi weights demand down06Good
  rw [down07Edge] at proof
  exact proof

private def down08Steps : List Step := [⟨25978498,[0,0,0,0,0,23802177,335544318],[128440890,170516053,210507407,249486373,286498348,317206893,343932926]⟩,⟨26726033,[0,0,0,0,0,23802177,335544318],[105151870,155166923,197242086,237233440,276212406,313224381,343932926]⟩,⟨30708545,[0,0,0,0,0,23802177,335544318],[82119091,135860415,185875468,227950631,267941985,306920951,343932926]⟩]
private def down08Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down08Hi : List ℕ := [82119091,135860415,185875468,227950631,267941985,306920951,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08State : Saved := eval% run down07State down08Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Edge : run down07State down08Steps = down08State := by decide +kernel
private def down08Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down07Dense [30708545,26726033,25978498]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Good : Corr down08State down08Dense down08Lo down08Hi := by
  have weights : ([25978498,26726033,30708545] : List ℕ).map id = down08Steps.map Step.weight := by decide +kernel
  have demand : legal down07Lo down07Hi down08Steps = true := by decide +kernel
  have proof := check_run id [25978498,26726033,30708545] down08Steps down07State down07Dense down07Lo down07Hi weights demand down07Good
  rw [down08Edge] at proof
  exact proof

private def down09Steps : List Step := [⟨37011975,[0,0,0,0,0,23802177,335544318],[58721369,119131066,172872390,222887443,264962606,304953960,343932926]⟩,⟨38978966,[0,0,0,0,0,23802177,335544318],[35885820,97700335,158110032,211851356,261866409,303941572,343932926]⟩,⟨39991354,[0,0,0,0,0,23802177,335544318],[11179662,75877174,137691689,198101386,251842710,301857763,343932926]⟩]
private def down09Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down09Hi : List ℕ := [11179662,75877174,137691689,198101386,251842710,301857763,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank0 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank0Edge : rankPair (rankAfter down08State down09Steps.reverse 0) = down09Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank1 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank1Edge : rankPair (rankAfter down08State down09Steps.reverse 1) = down09Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank2 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank2Edge : rankPair (rankAfter down08State down09Steps.reverse 2) = down09Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank3 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank3Edge : rankPair (rankAfter down08State down09Steps.reverse 3) = down09Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank4 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank4Edge : rankPair (rankAfter down08State down09Steps.reverse 4) = down09Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank5 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank5Edge : rankPair (rankAfter down08State down09Steps.reverse 5) = down09Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank6 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank6Edge : rankPair (rankAfter down08State down09Steps.reverse 6) = down09Rank6 := by decide +kernel
private def down09State : Saved := [down09Rank0,down09Rank1,down09Rank2,down09Rank3,down09Rank4,down09Rank5,down09Rank6]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rows (k : ℕ) (hk : k≤6) :
    row (unpack down09State) k = row (unpack (run down08State down09Steps)) k := by
  have point : row (unpack down09State) k = rankAfter down08State down09Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨down09Rank0.1,down09Rank0.2⟩ : Window) = rankAfter down08State down09Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank1.1,down09Rank1.2⟩ : Window) = rankAfter down08State down09Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank2.1,down09Rank2.2⟩ : Window) = rankAfter down08State down09Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank3.1,down09Rank3.2⟩ : Window) = rankAfter down08State down09Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank4.1,down09Rank4.2⟩ : Window) = rankAfter down08State down09Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank5.1,down09Rank5.2⟩ : Window) = rankAfter down08State down09Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank6.1,down09Rank6.2⟩ : Window) = rankAfter down08State down09Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank6Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down08State down09Steps k hk)
private def down09Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down08Dense [39991354,38978966,37011975]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Good : Corr down09State down09Dense down09Lo down09Hi := by
  have weights : ([37011975,38978966,39991354] : List ℕ).map id = down09Steps.map Step.weight := by decide +kernel
  have demand : legal down08Lo down08Hi down09Steps = true := by decide +kernel
  have proof := check_run id [37011975,38978966,39991354] down09Steps down08State down08Dense down08Lo down08Hi weights demand down08Good
  exact transfer_rows down09Rows proof

private def down10Steps : List Step := [⟨42075163,[0,0,0,0,0,23802177,335544318],[0,53254825,117952337,179766852,240176549,293917873,343932926]⟩,⟨50015053,[0,0,0,0,0,23802177,335544318],[0,34060244,103269878,167967390,229781905,290191602,343932926]⟩,⟨53741324,[0,0,0,0,0,23802177,335544318],[0,12213540,87801568,157011202,221708714,283523229,343932926]⟩]
private def down10Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down10Hi : List ℕ := [0,12213540,87801568,157011202,221708714,283523229,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank0 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank0Edge : rankPair (rankAfter down09State down10Steps.reverse 0) = down10Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank1 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank1Edge : rankPair (rankAfter down09State down10Steps.reverse 1) = down10Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank2 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank2Edge : rankPair (rankAfter down09State down10Steps.reverse 2) = down10Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank3 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank3Edge : rankPair (rankAfter down09State down10Steps.reverse 3) = down10Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank4 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank4Edge : rankPair (rankAfter down09State down10Steps.reverse 4) = down10Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank5 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank5Edge : rankPair (rankAfter down09State down10Steps.reverse 5) = down10Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank6 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank6Edge : rankPair (rankAfter down09State down10Steps.reverse 6) = down10Rank6 := by decide +kernel
private def down10State : Saved := [down10Rank0,down10Rank1,down10Rank2,down10Rank3,down10Rank4,down10Rank5,down10Rank6]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rows (k : ℕ) (hk : k≤6) :
    row (unpack down10State) k = row (unpack (run down09State down10Steps)) k := by
  have point : row (unpack down10State) k = rankAfter down09State down10Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨down10Rank0.1,down10Rank0.2⟩ : Window) = rankAfter down09State down10Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank1.1,down10Rank1.2⟩ : Window) = rankAfter down09State down10Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank2.1,down10Rank2.2⟩ : Window) = rankAfter down09State down10Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank3.1,down10Rank3.2⟩ : Window) = rankAfter down09State down10Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank4.1,down10Rank4.2⟩ : Window) = rankAfter down09State down10Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank5.1,down10Rank5.2⟩ : Window) = rankAfter down09State down10Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank6.1,down10Rank6.2⟩ : Window) = rankAfter down09State down10Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank6Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down09State down10Steps k hk)
private def down10Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down09Dense [53741324,50015053,42075163]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Good : Corr down10State down10Dense down10Lo down10Hi := by
  have weights : ([42075163,50015053,53741324] : List ℕ).map id = down10Steps.map Step.weight := by decide +kernel
  have demand : legal down09Lo down09Hi down10Steps = true := by decide +kernel
  have proof := check_run id [42075163,50015053,53741324] down10Steps down09State down09Dense down09Lo down09Hi weights demand down09Good
  exact transfer_rows down10Rows proof

private def down11Steps : List Step := [⟨60409697,[0,0,0,0,0,23802177,335544318],[0,0,72623237,148211265,217420899,282118411,343932926]⟩,⟨61814515,[0,0,0,0,0,23802177,335544318],[0,0,53784091,134437752,210025780,279235414,343932926]⟩,⟨64697512,[0,0,0,0,0,23802177,335544318],[0,0,32511866,118481603,199135264,274723292,343932926]⟩]
private def down11Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down11Hi : List ℕ := [0,0,32511866,118481603,199135264,274723292,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down11Rank0 : ℕ × ℕ := eval% rankPair (rankAfter down10State down11Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rank0Edge : rankPair (rankAfter down10State down11Steps.reverse 0) = down11Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down11Rank1 : ℕ × ℕ := eval% rankPair (rankAfter down10State down11Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rank1Edge : rankPair (rankAfter down10State down11Steps.reverse 1) = down11Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down11Rank2 : ℕ × ℕ := eval% rankPair (rankAfter down10State down11Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rank2Edge : rankPair (rankAfter down10State down11Steps.reverse 2) = down11Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down11Rank3 : ℕ × ℕ := eval% rankPair (rankAfter down10State down11Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rank3Edge : rankPair (rankAfter down10State down11Steps.reverse 3) = down11Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down11Rank4 : ℕ × ℕ := eval% rankPair (rankAfter down10State down11Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rank4Edge : rankPair (rankAfter down10State down11Steps.reverse 4) = down11Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down11Rank5 : ℕ × ℕ := eval% rankPair (rankAfter down10State down11Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rank5Edge : rankPair (rankAfter down10State down11Steps.reverse 5) = down11Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down11Rank6 : ℕ × ℕ := eval% rankPair (rankAfter down10State down11Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rank6Edge : rankPair (rankAfter down10State down11Steps.reverse 6) = down11Rank6 := by decide +kernel
private def down11State : Saved := [down11Rank0,down11Rank1,down11Rank2,down11Rank3,down11Rank4,down11Rank5,down11Rank6]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Rows (k : ℕ) (hk : k≤6) :
    row (unpack down11State) k = row (unpack (run down10State down11Steps)) k := by
  have point : row (unpack down11State) k = rankAfter down10State down11Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨down11Rank0.1,down11Rank0.2⟩ : Window) = rankAfter down10State down11Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down11Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨down11Rank1.1,down11Rank1.2⟩ : Window) = rankAfter down10State down11Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down11Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨down11Rank2.1,down11Rank2.2⟩ : Window) = rankAfter down10State down11Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down11Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨down11Rank3.1,down11Rank3.2⟩ : Window) = rankAfter down10State down11Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down11Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨down11Rank4.1,down11Rank4.2⟩ : Window) = rankAfter down10State down11Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down11Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨down11Rank5.1,down11Rank5.2⟩ : Window) = rankAfter down10State down11Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down11Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨down11Rank6.1,down11Rank6.2⟩ : Window) = rankAfter down10State down11Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down11Rank6Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down10State down11Steps k hk)
private def down11Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down10Dense [64697512,61814515,60409697]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down11Good : Corr down11State down11Dense down11Lo down11Hi := by
  have weights : ([60409697,61814515,64697512] : List ℕ).map id = down11Steps.map Step.weight := by decide +kernel
  have demand : legal down10Lo down10Hi down11Steps = true := by decide +kernel
  have proof := check_run id [60409697,61814515,64697512] down11Steps down10State down10Dense down10Lo down10Hi weights demand down10Good
  exact transfer_rows down11Rows proof

private def down12Steps : List Step := [⟨69209634,[0,0,0,0,0,23802177,335544318],[0,0,12064572,101721500,187691237,268344898,343932926]⟩,⟨75588028,[0,0,0,0,0,23802177,335544318],[0,0,0,87652600,177309528,263279265,343932926]⟩,⟨80653661,[0,0,0,0,0,23802177,335544318],[0,0,0,72897740,168306261,257963189,343932926]⟩]
private def down12Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down12Hi : List ℕ := [0,0,0,72897740,168306261,257963189,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down12Rank0 : ℕ × ℕ := eval% rankPair (rankAfter down11State down12Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rank0Edge : rankPair (rankAfter down11State down12Steps.reverse 0) = down12Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down12Rank1 : ℕ × ℕ := eval% rankPair (rankAfter down11State down12Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rank1Edge : rankPair (rankAfter down11State down12Steps.reverse 1) = down12Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down12Rank2 : ℕ × ℕ := eval% rankPair (rankAfter down11State down12Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rank2Edge : rankPair (rankAfter down11State down12Steps.reverse 2) = down12Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down12Rank3 : ℕ × ℕ := eval% rankPair (rankAfter down11State down12Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rank3Edge : rankPair (rankAfter down11State down12Steps.reverse 3) = down12Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down12Rank4 : ℕ × ℕ := eval% rankPair (rankAfter down11State down12Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rank4Edge : rankPair (rankAfter down11State down12Steps.reverse 4) = down12Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down12Rank5 : ℕ × ℕ := eval% rankPair (rankAfter down11State down12Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rank5Edge : rankPair (rankAfter down11State down12Steps.reverse 5) = down12Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down12Rank6 : ℕ × ℕ := eval% rankPair (rankAfter down11State down12Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rank6Edge : rankPair (rankAfter down11State down12Steps.reverse 6) = down12Rank6 := by decide +kernel
private def down12State : Saved := [down12Rank0,down12Rank1,down12Rank2,down12Rank3,down12Rank4,down12Rank5,down12Rank6]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Rows (k : ℕ) (hk : k≤6) :
    row (unpack down12State) k = row (unpack (run down11State down12Steps)) k := by
  have point : row (unpack down12State) k = rankAfter down11State down12Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨down12Rank0.1,down12Rank0.2⟩ : Window) = rankAfter down11State down12Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down12Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨down12Rank1.1,down12Rank1.2⟩ : Window) = rankAfter down11State down12Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down12Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨down12Rank2.1,down12Rank2.2⟩ : Window) = rankAfter down11State down12Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down12Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨down12Rank3.1,down12Rank3.2⟩ : Window) = rankAfter down11State down12Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down12Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨down12Rank4.1,down12Rank4.2⟩ : Window) = rankAfter down11State down12Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down12Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨down12Rank5.1,down12Rank5.2⟩ : Window) = rankAfter down11State down12Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down12Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨down12Rank6.1,down12Rank6.2⟩ : Window) = rankAfter down11State down12Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down12Rank6Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down11State down12Steps k hk)
private def down12Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down11Dense [80653661,75588028,69209634]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down12Good : Corr down12State down12Dense down12Lo down12Hi := by
  have weights : ([69209634,75588028,80653661] : List ℕ).map id = down12Steps.map Step.weight := by decide +kernel
  have demand : legal down11Lo down11Hi down12Steps = true := by decide +kernel
  have proof := check_run id [69209634,75588028,80653661] down12Steps down11State down11Dense down11Lo down11Hi weights demand down11Good
  exact transfer_rows down12Rows proof

private def down13Steps : List Step := [⟨85969737,[0,0,0,0,0,23802177,335544318],[0,0,0,55364990,158867477,254275998,343932926]⟩,⟨89656928,[0,0,0,0,0,23802177,335544318],[0,0,0,37284578,145021918,248524405,343932926]⟩,⟨95408521,[0,0,0,0,0,23802177,335544318],[0,0,0,16097545,132693099,240430439,343932926]⟩]
private def down13Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down13Hi : List ℕ := [0,0,0,16097545,132693099,240430439,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down13Rank0 : ℕ × ℕ := eval% rankPair (rankAfter down12State down13Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rank0Edge : rankPair (rankAfter down12State down13Steps.reverse 0) = down13Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down13Rank1 : ℕ × ℕ := eval% rankPair (rankAfter down12State down13Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rank1Edge : rankPair (rankAfter down12State down13Steps.reverse 1) = down13Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down13Rank2 : ℕ × ℕ := eval% rankPair (rankAfter down12State down13Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rank2Edge : rankPair (rankAfter down12State down13Steps.reverse 2) = down13Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down13Rank3 : ℕ × ℕ := eval% rankPair (rankAfter down12State down13Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rank3Edge : rankPair (rankAfter down12State down13Steps.reverse 3) = down13Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down13Rank4 : ℕ × ℕ := eval% rankPair (rankAfter down12State down13Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rank4Edge : rankPair (rankAfter down12State down13Steps.reverse 4) = down13Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down13Rank5 : ℕ × ℕ := eval% rankPair (rankAfter down12State down13Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rank5Edge : rankPair (rankAfter down12State down13Steps.reverse 5) = down13Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down13Rank6 : ℕ × ℕ := eval% rankPair (rankAfter down12State down13Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rank6Edge : rankPair (rankAfter down12State down13Steps.reverse 6) = down13Rank6 := by decide +kernel
private def down13State : Saved := [down13Rank0,down13Rank1,down13Rank2,down13Rank3,down13Rank4,down13Rank5,down13Rank6]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Rows (k : ℕ) (hk : k≤6) :
    row (unpack down13State) k = row (unpack (run down12State down13Steps)) k := by
  have point : row (unpack down13State) k = rankAfter down12State down13Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨down13Rank0.1,down13Rank0.2⟩ : Window) = rankAfter down12State down13Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down13Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨down13Rank1.1,down13Rank1.2⟩ : Window) = rankAfter down12State down13Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down13Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨down13Rank2.1,down13Rank2.2⟩ : Window) = rankAfter down12State down13Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down13Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨down13Rank3.1,down13Rank3.2⟩ : Window) = rankAfter down12State down13Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down13Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨down13Rank4.1,down13Rank4.2⟩ : Window) = rankAfter down12State down13Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down13Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨down13Rank5.1,down13Rank5.2⟩ : Window) = rankAfter down12State down13Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down13Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨down13Rank6.1,down13Rank6.2⟩ : Window) = rankAfter down12State down13Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down13Rank6Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down12State down13Steps k hk)
private def down13Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down12Dense [95408521,89656928,85969737]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down13Good : Corr down13State down13Dense down13Lo down13Hi := by
  have weights : ([85969737,89656928,95408521] : List ℕ).map id = down13Steps.map Step.weight := by decide +kernel
  have demand : legal down12Lo down12Hi down13Steps = true := by decide +kernel
  have proof := check_run id [85969737,89656928,95408521] down13Steps down12State down12Dense down12Lo down12Hi weights demand down12Good
  exact transfer_rows down13Rows proof

private def down14Steps : List Step := [⟨103502487,[0,0,0,0,0,23802177,335544318],[0,0,0,0,119600032,236195586,343932926]⟩,⟨107737340,[0,0,0,0,0,23802177,335544318],[0,0,0,0,98913769,227337372,343932926]⟩,⟨116595554,[0,0,0,0,0,23802177,335544318],[0,0,0,0,84616106,215509323,343932926]⟩]
private def down14Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down14Hi : List ℕ := [0,0,0,0,84616106,215509323,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down14State : Saved := eval% run down13State down14Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down14Edge : run down13State down14Steps = down14State := by decide +kernel
private def down14Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down13Dense [116595554,107737340,103502487]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down14Good : Corr down14State down14Dense down14Lo down14Hi := by
  have weights : ([103502487,107737340,116595554] : List ℕ).map id = down14Steps.map Step.weight := by decide +kernel
  have demand : legal down13Lo down13Hi down14Steps = true := by decide +kernel
  have proof := check_run id [103502487,107737340,116595554] down14Steps down13State down13Dense down13Lo down13Hi weights demand down13Good
  rw [down14Edge] at proof
  exact proof

private def down15Steps : List Step := [⟨128423603,[0,0,0,0,0,23802177,335544318],[0,0,0,0,69259921,213039709,343932926]⟩,⟨130893217,[0,0,0,0,0,23802177,335544318],[0,0,0,0,53685950,200153138,343932926]⟩,⟨143779788,[0,0,0,0,0,23802177,335544318],[0,0,0,0,42709972,197465738,343932926]⟩]
private def down15Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down15Hi : List ℕ := [0,0,0,0,42709972,197465738,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down15State : Saved := eval% run down14State down15Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down15Edge : run down14State down15Steps = down15State := by decide +kernel
private def down15Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down14Dense [143779788,130893217,128423603]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down15Good : Corr down15State down15Dense down15Lo down15Hi := by
  have weights : ([128423603,130893217,143779788] : List ℕ).map id = down15Steps.map Step.weight := by decide +kernel
  have demand : legal down14Lo down14Hi down15Steps = true := by decide +kernel
  have proof := check_run id [128423603,130893217,143779788] down15Steps down14State down14Dense down14Lo down14Hi weights demand down14Good
  rw [down15Edge] at proof
  exact proof

private def down16Steps : List Step := [⟨146467188,[0,0,0,0,0,23802177,335544318],[0,0,0,0,28703535,189177160,343932926]⟩,⟨154755766,[0,0,0,0,0,23802177,335544318],[0,0,0,0,14113621,183459301,343932926]⟩,⟨160473625,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,174587246,343932926]⟩]
private def down16Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down16Hi : List ℕ := [0,0,0,0,0,174587246,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down16State : Saved := eval% run down15State down16Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down16Edge : run down15State down16Steps = down16State := by decide +kernel
private def down16Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down15Dense [160473625,154755766,146467188]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down16Good : Corr down16State down16Dense down16Lo down16Hi := by
  have weights : ([146467188,154755766,160473625] : List ℕ).map id = down16Steps.map Step.weight := by decide +kernel
  have demand : legal down15Lo down15Hi down16Steps = true := by decide +kernel
  have proof := check_run id [146467188,154755766,160473625] down16Steps down15State down15Dense down15Lo down15Hi weights demand down15Good
  rw [down16Edge] at proof
  exact proof

private def down17Steps : List Step := [⟨169345680,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,162191656,343932926]⟩,⟨181741270,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,155744695,343932926]⟩,⟨188188231,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,152457642,343932926]⟩]
private def down17Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down17Hi : List ℕ := [0,0,0,0,0,152457642,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down17State : Saved := eval% run down16State down17Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down17Edge : run down16State down17Steps = down17State := by decide +kernel
private def down17Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down16Dense [188188231,181741270,169345680]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down17Good : Corr down17State down17Dense down17Lo down17Hi := by
  have weights : ([169345680,181741270,188188231] : List ℕ).map id = down17Steps.map Step.weight := by decide +kernel
  have demand : legal down16Lo down16Hi down17Steps = true := by decide +kernel
  have proof := check_run id [169345680,181741270,188188231] down17Steps down16State down16Dense down16Lo down16Hi weights demand down16Good
  rw [down17Edge] at proof
  exact proof

private def down18Steps : List Step := [⟨191475284,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,145754543,343932926]⟩,⟨198178383,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,124586374,343932926]⟩]
private def down18Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down18Hi : List ℕ := [0,0,0,0,0,124586374,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down18State : Saved := eval% run down17State down18Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down18Edge : run down17State down18Steps = down18State := by decide +kernel
private def down18Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down17Dense [198178383,191475284]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down18Good : Corr down18State down18Dense down18Lo down18Hi := by
  have weights : ([191475284,198178383] : List ℕ).map id = down18Steps.map Step.weight := by decide +kernel
  have demand : legal down17Lo down17Hi down18Steps = true := by decide +kernel
  have proof := check_run id [191475284,198178383] down18Steps down17State down17Dense down17Lo down17Hi weights demand down17Good
  rw [down18Edge] at proof
  exact proof

private def down19Steps : List Step := [⟨219346552,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,109561532,343932926]⟩,⟨234371394,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,101766057,343932926]⟩]
private def down19Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down19Hi : List ℕ := [0,0,0,0,0,101766057,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down19State : Saved := eval% run down18State down19Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down19Edge : run down18State down19Steps = down19State := by decide +kernel
private def down19Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down18Dense [234371394,219346552]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down19Good : Corr down19State down19Dense down19Lo down19Hi := by
  have weights : ([219346552,234371394] : List ℕ).map id = down19Steps.map Step.weight := by decide +kernel
  have demand : legal down18Lo down18Hi down19Steps = true := by decide +kernel
  have proof := check_run id [219346552,234371394] down19Steps down18State down18Dense down18Lo down18Hi weights demand down18Good
  rw [down19Edge] at proof
  exact proof

private def down20Steps : List Step := [⟨242166869,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,85593351,343932926]⟩,⟨258339575,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,77209784,343932926]⟩]
private def down20Lo : List ℕ := [0,0,0,0,0,23802177,335544318]
private def down20Hi : List ℕ := [0,0,0,0,0,77209784,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down20State : Saved := eval% run down19State down20Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down20Edge : run down19State down20Steps = down20State := by decide +kernel
private def down20Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down19Dense [258339575,242166869]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down20Good : Corr down20State down20Dense down20Lo down20Hi := by
  have weights : ([242166869,258339575] : List ℕ).map id = down20Steps.map Step.weight := by decide +kernel
  have demand : legal down19Lo down19Hi down20Steps = true := by decide +kernel
  have proof := check_run id [242166869,258339575] down20Steps down19State down19Dense down19Lo down19Hi weights demand down19Good
  rw [down20Edge] at proof
  exact proof

private def down21Steps : List Step := [⟨266723142,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,64253907,343932926]⟩,⟨279679019,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,36932024,343932926]⟩,⟨307000902,[0,0,0,0,0,23802177,335544318],[0,0,0,0,0,32190785,343932926]⟩,⟨311742141,[0,0,0,0,0,0,335544318],[0,0,0,0,0,0,343932926]⟩]
private def down21Lo : List ℕ := [0,0,0,0,0,0,335544318]
private def down21Hi : List ℕ := [0,0,0,0,0,0,343932926]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down21State : Saved := eval% run down20State down21Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down21Edge : run down20State down21Steps = down21State := by decide +kernel
private def down21Dense : List ℕ := _root_.Balanced.runRows id 6 343932925 down20Dense [311742141,307000902,279679019,266723142]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down21Good : Corr down21State down21Dense down21Lo down21Hi := by
  have weights : ([266723142,279679019,307000902,311742141] : List ℕ).map id = down21Steps.map Step.weight := by decide +kernel
  have demand : legal down20Lo down20Hi down21Steps = true := by decide +kernel
  have proof := check_run id [266723142,279679019,307000902,311742141] down21Steps down20State down20Dense down20Lo down20Hi weights demand down20Good
  rw [down21Edge] at proof
  exact proof
private theorem run_eq (f : ℕ → ℕ) (c cap : ℕ) (s xs : List ℕ) :
    FourthExchange.Balanced.runRows f c cap s xs = _root_.Balanced.runRows f c cap s xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [FourthExchange.Balanced.runRows,FourthQuotientCount.strictRows_eq,
        _root_.Balanced.runRows_cons,ih]

private theorem map_run (w : ℕ → ℕ) (c cap : ℕ) (s xs : List ℕ) :
    _root_.Balanced.runRows w c cap s xs = _root_.Balanced.runRows id c cap s (xs.map w) := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons,_root_.Balanced.runRows_cons,id_eq,ih]

private theorem modelRows (k c b : ℕ) :
    PureReverse.denseRows k c b =
    _root_.Balanced.runRows id c (b-Limits.initial k)
      (_root_.Balanced.reverseRows c
        (_root_.Balanced.runRows id c (b-Limits.initial k) [1] (PureReverse.lowWs k)))
      (PureReverse.highWs k) := by
  unfold PureReverse.denseRows PureReverse.lowWs PureReverse.highWs
  rw [run_eq,run_eq,map_run (Limits.up k),map_run (Limits.down k)] <;> rfl


private theorem narrow_index (w : ℕ → ℕ) (n cap q : ℕ)
    (le : n≤132) (bounded : q≤cap)
    (wide : ∀ i ∈ range 132 \ range n, cap<w i) :
    FourthQuotientCount.Reach w (range n) 6 q ↔ FourthQuotientCount.Reach w (range 132) 6 q := by
  constructor
  · rintro ⟨s,inside,card,exactSum⟩
    exact ⟨s,inside.trans (Finset.range_mono le),card,exactSum⟩
  · rintro ⟨s,inside,card,exactSum⟩
    refine ⟨s,?_,card,exactSum⟩
    intro i hi
    by_cases member : i ∈ range n
    · exact member
    · have large := wide i (mem_sdiff.mpr ⟨inside hi,member⟩)
      have small : w i ≤ ∑ j ∈ s, w j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      exact (Nat.not_lt_of_ge (small.trans (exactSum.le.trans bounded)) large).elim

open FourthQuotientCount.DAG.Audit.Data
private def selectedCosts : List ℕ := [311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def selectedEq :
    (List.range 96).reverse.map weight=selectedCosts := by decide +kernel
private def excludedCosts :
    ∀ i ∈ range 132 \ range 96, 343932925<weight i := by decide +kernel

set_option maxRecDepth 10000 in
private theorem low_shape : down21Dense = _root_.Balanced.runRows id 6 343932925 [1] selectedCosts := by
  unfold down21Dense down20Dense down19Dense down18Dense down17Dense down16Dense down15Dense down14Dense down13Dense down12Dense down11Dense down10Dense down09Dense down08Dense down07Dense down06Dense down05Dense down04Dense down03Dense down02Dense down01Dense selectedCosts
  simp only [← append_dense] <;> rfl

abbrev terminal : Window := row (unpack down21State) 6

set_option maxRecDepth 10000 in
theorem low_iff (q : ℕ) (lo : 335544318 ≤ q) (hi : q < 343932926) :
    FourthRep.Reach 6 q ↔ (expanded terminal).testBit q=true := by
  have proof := FourthExchange.Balanced.high_exact weight 6 343932925 ((List.range 96).reverse)
    (List.nodup_reverse.mpr List.nodup_range)
  rw [run_eq,map_run weight,selectedEq,← low_shape,List.toFinset_reverse,List.toFinset_range] at proof
  have which := proof 6 q (le_refl _) (by omega)
  have clipped := down21Good 6 q (le_refl _) (by change q≤343932925; omega) lo hi
  rw [Index83.index_iff,← narrow_index weight 96 343932925 q (by decide) (by omega) excludedCosts]
  exact which.symm.trans (by
    change ((lookup down21Dense 6).testBit q=true) ↔ (expanded terminal).testBit q=true
    rw [clipped])
end Low151
namespace High151
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint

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
  forceWindows ((List.range 9).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤8) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<9 by omega),Option.map_some,Option.getD_some]

abbrev cap : ℕ := 127344711

def Corr (s : Saved) (dense lo hi : List ℕ) : Prop :=
  ∀ k q, k ≤ 8 → q ≤ cap → limit lo k ≤ q → q < limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup dense k).testBit q

def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 9).all fun k => decide (
    (limit t.lo k < limit t.hi k →
        limit lo k ≤ limit t.lo k ∧ limit t.hi k ≤ limit hi k) ∧
    (k < 8 → limit t.lo (k+1) < limit t.hi (k+1) →
        t.weight < limit t.hi (k+1) →
        limit lo k ≤ limit t.lo (k+1) - t.weight ∧
        limit t.hi (k+1) - t.weight ≤ limit hi k))

theorem one (s : Saved) (dense lo hi : List ℕ) (t : Step)
    (legal : fitsOne lo hi t = true) (prior : Corr s dense lo hi) :
    Corr (runOne s t) (FourthQuotientCount.advance 8 cap t.weight dense) t.lo t.hi := by
  intro k q hk hq lower upper
  have demand (i : ℕ) (bound : i ≤ 8) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have bounds := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have old := prior k q hk hq (bounds.1.trans lower) (lt_of_lt_of_le upper bounds.2)
  have ix : k < 9 := by omega
  rw [at_row _ _ _ hk]
  simp only [FourthQuotientCount.advance,lookup,List.getElem?_map,List.getElem?_range ix,
    Option.map_some,Option.getD_some]
  cases k with
  | zero => rw [next,clip_bit _ lower upper]; exact old
  | succ j =>
    rw [next,expand_union,Nat.testBit_lor,clip_bit _ lower upper,clip_bit _ lower upper,expand_shift]
    by_cases fits : t.weight ≤ cap
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Nat.testBit_shiftLeft,old]
      by_cases reaches : t.weight ≤ q
      · have jr : j ≤ 8 := by omega
        have prev := (demand j jr).2 (by omega) (lt_of_le_of_lt lower upper) (by omega)
        have prevLo : limit lo j ≤ q-t.weight := prev.1.trans (Nat.sub_le_sub_right lower _)
        have prevHi : q-t.weight < limit hi j := lt_of_lt_of_le (by omega) prev.2
        have smaller := prior j (q-t.weight) jr (by omega) prevLo prevHi
        rw [FourthQuotientCount.trim_bit _ _ _ (show q-t.weight ≤ cap-t.weight by omega),smaller]
      · simp [reaches]
    · simp [newCell,fits,Nat.testBit_shiftLeft,show ¬ t.weight ≤ q by omega,old]

def legal : List ℕ → List ℕ → List Step → Bool
  | _, _, [] => true
  | lo, hi, t::ts => fitsOne lo hi t && legal t.lo t.hi ts

def lastLo (lo : List ℕ) : List Step → List ℕ
  | [] => lo
  | t::ts => lastLo t.lo ts

def lastHi (hi : List ℕ) : List Step → List ℕ
  | [] => hi
  | t::ts => lastHi t.hi ts

theorem append_dense (cost : ℕ → ℕ) (old newer : List ℕ) (dense : List ℕ) :
    _root_.Balanced.runRows cost 8 cap dense (newer ++ old) =
      _root_.Balanced.runRows cost 8 cap (_root_.Balanced.runRows cost 8 cap dense old) newer := by
  induction newer with
  | nil => rfl
  | cons i more ih => simp only [List.cons_append, _root_.Balanced.runRows_cons, ih]

theorem check_run (cost : ℕ → ℕ) (ids : List ℕ) (steps : List Step)
    (s : Saved) (dense lo hi : List ℕ)
    (weights : ids.map cost = steps.map Step.weight)
    (valid : legal lo hi steps=true) (prior : Corr s dense lo hi) :
    Corr (run s steps) (_root_.Balanced.runRows cost 8 cap dense ids.reverse)
      (lastLo lo steps) (lastHi hi steps) := by
  induction steps generalizing ids s dense lo hi with
  | nil =>
    cases ids with
    | nil => exact prior
    | cons i is => simp at weights
  | cons t ts ih =>
    cases ids with
    | nil => simp at weights
    | cons i is =>
      have pair := List.cons.inj (show cost i :: is.map cost=t.weight :: ts.map Step.weight from weights)
      have ok := Bool.and_eq_true_iff.mp valid
      have start := one s dense lo hi t ok.1 prior
      have single : _root_.Balanced.runRows cost 8 cap dense [i] =
          FourthQuotientCount.advance 8 cap (cost i) dense := rfl
      rw [List.reverse_cons,append_dense,single,pair.1]
      exact ih is (runOne s t) _ t.lo t.hi pair.2 ok.2 start

theorem start (lo hi : List ℕ) : Corr seed [1] lo hi := by
  intro k q _ _ _ _
  cases k with
  | zero => simp [seed,row,unpack,expanded,lookup]
  | succ k => simp [seed,row,unpack,expanded,empty,lookup]

theorem flip (s : Saved) (dense lo hi : List ℕ) (prior : Corr s dense
    (_root_.BalancedWindows.reverseLimits 8 lo) (_root_.BalancedWindows.reverseLimits 8 hi)) :
    Corr (reverseSaved 8 s) (_root_.Balanced.reverseRows 8 dense) lo hi := by
  intro k q hk hq lower upper
  have ix : k<9 := by omega
  have rk : 8-k<9 := by omega
  have again : 8-(8-k)=k := by omega
  have reverse_limit (xs : List ℕ) : limit (_root_.BalancedWindows.reverseLimits 8 xs) (8-k)=limit xs k := by
    simp [limit,_root_.BalancedWindows.reverseLimits,List.getElem?_range rk,again]
  have hit := prior (8-k) q (by omega) hq
    (by rw [reverse_limit]; exact lower) (by rw [reverse_limit]; exact upper)
  rw [reverseSaved, unpack_pack]
  simpa [_root_.BalancedWindows.reverseTable,_root_.Balanced.reverseRows,row,lookup,List.getElem?_range ix] using hit

private def around (load : ℕ → Window) (t : Step) : ℕ → Window
  | 0 => clip (load 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (load (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (load i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def rankAfter (s : Saved) : List Step → ℕ → Window
  | [], k => row (unpack s) k
  | t::ts, k => around (fun i => rankAfter s ts i) t k

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤8) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤8 := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤8) :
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

private theorem transfer_rows {s t : Saved} {dense lo hi : List ℕ}
    (same : ∀ k≤8, row (unpack s) k = row (unpack t) k)
    (corr : Corr t dense lo hi) : Corr s dense lo hi := by
  intro k q hk hq lower upper
  rw [same k hk]
  exact corr k q hk hq lower upper

end High151

namespace High151
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint
open FourthExchange
open scoped Classical
private def initialLo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def initialHi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
private theorem initialGood : Corr seed [1] initialLo initialHi := start _ _
private def down01Steps : List Step := [⟨21817133,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down01Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def down01Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down01State : Saved := eval% run seed down01Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down01Edge : run seed down01Steps = down01State := by decide +kernel
private def down01Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 [1] [21817133]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down01Good : Corr down01State down01Dense down01Lo down01Hi := by
  have weights : ([21817133] : List ℕ).map id = down01Steps.map Step.weight := by decide +kernel
  have demand : legal initialLo initialHi down01Steps = true := by decide +kernel
  have proof := check_run id [21817133] down01Steps seed [1] initialLo initialHi weights demand initialGood
  rw [down01Edge] at proof
  exact proof

private def down02Steps : List Step := [⟨21817082,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21817024,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21816795,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21816600,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21815977,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21814196,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21813295,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21809334,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21805369,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21802898,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down02Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def down02Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down02State : Saved := eval% run down01State down02Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down02Edge : run down01State down02Steps = down02State := by decide +kernel
private def down02Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 down01Dense [21802898,21805369,21809334,21813295,21814196,21815977,21816600,21816795,21817024,21817082]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down02Good : Corr down02State down02Dense down02Lo down02Hi := by
  have weights : ([21817082,21817024,21816795,21816600,21815977,21814196,21813295,21809334,21805369,21802898] : List ℕ).map id = down02Steps.map Step.weight := by decide +kernel
  have demand : legal down01Lo down01Hi down02Steps = true := by decide +kernel
  have proof := check_run id [21817082,21817024,21816795,21816600,21815977,21814196,21813295,21809334,21805369,21802898] down02Steps down01State down01Dense down01Lo down01Hi weights demand down01Good
  rw [down02Edge] at proof
  exact proof

private def down03Steps : List Step := [⟨21796811,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21784266,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21766654,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21759452,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21733180,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21711261,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21698817,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21654851,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21619400,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21555717,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down03Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def down03Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down03State : Saved := eval% run down02State down03Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down03Edge : run down02State down03Steps = down03State := by decide +kernel
private def down03Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 down02Dense [21555717,21619400,21654851,21698817,21711261,21733180,21759452,21766654,21784266,21796811]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down03Good : Corr down03State down03Dense down03Lo down03Hi := by
  have weights : ([21796811,21784266,21766654,21759452,21733180,21711261,21698817,21654851,21619400,21555717] : List ℕ).map id = down03Steps.map Step.weight := by decide +kernel
  have demand : legal down02Lo down02Hi down03Steps = true := by decide +kernel
  have proof := check_run id [21796811,21784266,21766654,21759452,21733180,21711261,21698817,21654851,21619400,21555717] down03Steps down02State down02Dense down02Lo down02Hi weights demand down02Good
  rw [down03Edge] at proof
  exact proof

private def down04Steps : List Step := [⟨21448271,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21383558,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21348181,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21270978,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21228984,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨21137779,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨20733207,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨20590060,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨20349329,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨20261722,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down04Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def down04Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down04State : Saved := eval% run down03State down04Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down04Edge : run down03State down04Steps = down04State := by decide +kernel
private def down04Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 down03Dense [20261722,20349329,20590060,20733207,21137779,21228984,21270978,21348181,21383558,21448271]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down04Good : Corr down04State down04Dense down04Lo down04Hi := by
  have weights : ([21448271,21383558,21348181,21270978,21228984,21137779,20733207,20590060,20349329,20261722] : List ℕ).map id = down04Steps.map Step.weight := by decide +kernel
  have demand : legal down03Lo down03Hi down04Steps = true := by decide +kernel
  have proof := check_run id [21448271,21383558,21348181,21270978,21228984,21137779,20733207,20590060,20349329,20261722] down04Steps down03State down03Dense down03Lo down03Hi weights demand down03Good
  rw [down04Edge] at proof
  exact proof

private def down05Steps : List Step := [⟨19763458,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨19650953,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨19285588,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨18875844,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨18576325,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨18084872,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨17539536,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨17345130,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨16271879,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨16035943,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down05Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def down05Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down05State : Saved := eval% run down04State down05Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down05Edge : run down04State down05Steps = down05State := by decide +kernel
private def down05Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 down04Dense [16035943,16271879,17345130,17539536,18084872,18576325,18875844,19285588,19650953,19763458]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down05Good : Corr down05State down05Dense down05Lo down05Hi := by
  have weights : ([19763458,19650953,19285588,18875844,18576325,18084872,17539536,17345130,16271879,16035943] : List ℕ).map id = down05Steps.map Step.weight := by decide +kernel
  have demand : legal down04Lo down04Hi down05Steps = true := by decide +kernel
  have proof := check_run id [19763458,19650953,19285588,18875844,18576325,18084872,17539536,17345130,16271879,16035943] down05Steps down04State down04Dense down04Lo down04Hi weights demand down04Good
  rw [down05Edge] at proof
  exact proof

private def down06Steps : List Step := [⟨15541566,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨15282813,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨13558312,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨11513087,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨10753652,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down06Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def down06Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down06State : Saved := eval% run down05State down06Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down06Edge : run down05State down06Steps = down06State := by decide +kernel
private def down06Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 down05Dense [10753652,11513087,13558312,15282813,15541566]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down06Good : Corr down06State down06Dense down06Lo down06Hi := by
  have weights : ([15541566,15282813,13558312,11513087,10753652] : List ℕ).map id = down06Steps.map Step.weight := by decide +kernel
  have demand : legal down05Lo down05Hi down06Steps = true := by decide +kernel
  have proof := check_run id [15541566,15282813,13558312,11513087,10753652] down06Steps down05State down05Dense down05Lo down05Hi weights demand down05Good
  rw [down06Edge] at proof
  exact proof

private def down07Steps : List Step := [⟨10358566,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨9536745,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨8222107,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨7761299,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨5279118,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down07Lo : List ℕ := [0,0,0,0,0,0,0,0,0]
private def down07Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07State : Saved := eval% run down06State down07Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Edge : run down06State down07Steps = down07State := by decide +kernel
private def down07Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 down06Dense [5279118,7761299,8222107,9536745,10358566]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Good : Corr down07State down07Dense down07Lo down07Hi := by
  have weights : ([10358566,9536745,8222107,7761299,5279118] : List ℕ).map id = down07Steps.map Step.weight := by decide +kernel
  have demand : legal down06Lo down06Hi down07Steps = true := by decide +kernel
  have proof := check_run id [10358566,9536745,8222107,7761299,5279118] down07Steps down06State down06Dense down06Lo down06Hi weights demand down06Good
  rw [down07Edge] at proof
  exact proof

private def down08Steps : List Step := [⟨3640183,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨1882349,[0,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩,⟨0,[118956104,0,0,0,0,0,0,0,0],[127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]⟩]
private def down08Lo : List ℕ := [118956104,0,0,0,0,0,0,0,0]
private def down08Hi : List ℕ := [127344712,126688603,123975165,119813810,114904920,106013518,90818686,73656863,55482652]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08State : Saved := eval% run down07State down08Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Edge : run down07State down08Steps = down08State := by decide +kernel
private def down08Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 down07Dense [0,1882349,3640183]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Good : Corr down08State down08Dense down08Lo down08Hi := by
  have weights : ([3640183,1882349,0] : List ℕ).map id = down08Steps.map Step.weight := by decide +kernel
  have demand : legal down07Lo down07Hi down08Steps = true := by decide +kernel
  have proof := check_run id [3640183,1882349,0] down08Steps down07State down07Dense down07Lo down07Hi weights demand down07Good
  rw [down08Edge] at proof
  exact proof

private def pivotLo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def pivotHi : List ℕ := [55482652,73656863,90818686,106013518,114904920,119813810,123975165,126688603,127344712]
private def pivotState : Saved := reverseSaved 8 down08State
private def pivotDense : List ℕ := _root_.Balanced.reverseRows 8 down08Dense
private theorem pivotGood : Corr pivotState pivotDense pivotLo pivotHi := flip _ _ _ _ down08Good
private def up01Steps : List Step := [⟨656109,[0,0,0,0,0,0,0,0,118956104],[35880741,56138761,74312972,91474795,106669627,115561029,120469919,124631274,127344712]⟩,⟨2713438,[0,0,0,0,0,0,0,0,118956104],[10396269,38594179,58852199,77026410,94188233,109383065,118274467,123183357,127344712]⟩,⟨4161355,[0,0,0,0,0,0,0,0,118956104],[0,14557624,42755534,63013554,81187765,98349588,113544420,122435822,127344712]⟩]
private def up01Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up01Hi : List ℕ := [0,14557624,42755534,63013554,81187765,98349588,113544420,122435822,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank0 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank0Edge : rankPair (rankAfter pivotState up01Steps.reverse 0) = up01Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank1 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank1Edge : rankPair (rankAfter pivotState up01Steps.reverse 1) = up01Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank2 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank2Edge : rankPair (rankAfter pivotState up01Steps.reverse 2) = up01Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank3 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank3Edge : rankPair (rankAfter pivotState up01Steps.reverse 3) = up01Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank4 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank4Edge : rankPair (rankAfter pivotState up01Steps.reverse 4) = up01Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank5 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank5Edge : rankPair (rankAfter pivotState up01Steps.reverse 5) = up01Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank6 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank6Edge : rankPair (rankAfter pivotState up01Steps.reverse 6) = up01Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank7 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank7Edge : rankPair (rankAfter pivotState up01Steps.reverse 7) = up01Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank8 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank8Edge : rankPair (rankAfter pivotState up01Steps.reverse 8) = up01Rank8 := by decide +kernel
private def up01State : Saved := [up01Rank0,up01Rank1,up01Rank2,up01Rank3,up01Rank4,up01Rank5,up01Rank6,up01Rank7,up01Rank8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rows (k : ℕ) (hk : k≤8) :
    row (unpack up01State) k = row (unpack (run pivotState up01Steps)) k := by
  have point : row (unpack up01State) k = rankAfter pivotState up01Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨up01Rank0.1,up01Rank0.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank1.1,up01Rank1.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank2.1,up01Rank2.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank3.1,up01Rank3.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank4.1,up01Rank4.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank5.1,up01Rank5.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank6.1,up01Rank6.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank7.1,up01Rank7.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨up01Rank8.1,up01Rank8.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match pivotState up01Steps k hk)
private def up01Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 pivotDense [4161355,2713438,656109]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Good : Corr up01State up01Dense up01Lo up01Hi := by
  have weights : ([656109,2713438,4161355] : List ℕ).map id = up01Steps.map Step.weight := by decide +kernel
  have demand : legal pivotLo pivotHi up01Steps = true := by decide +kernel
  have proof := check_run id [656109,2713438,4161355] up01Steps pivotState pivotDense pivotLo pivotHi weights demand pivotGood
  exact transfer_rows up01Rows proof

private def up02Steps : List Step := [⟨4908890,[0,0,0,0,0,0,0,0,118956104],[0,0,19466514,47664424,67922444,86096655,103258478,118453310,127344712]⟩,⟨8891402,[0,0,0,0,0,0,0,0,118956104],[0,0,0,28357916,56555826,76813846,94988057,112149880,127344712]⟩,⟨15194832,[0,0,0,0,0,0,0,0,118956104],[0,0,0,11628567,43552748,71750658,92008678,110182889,127344712]⟩]
private def up02Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up02Hi : List ℕ := [0,0,0,11628567,43552748,71750658,92008678,110182889,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank0 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank0Edge : rankPair (rankAfter up01State up02Steps.reverse 0) = up02Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank1 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank1Edge : rankPair (rankAfter up01State up02Steps.reverse 1) = up02Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank2 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank2Edge : rankPair (rankAfter up01State up02Steps.reverse 2) = up02Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank3 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank3Edge : rankPair (rankAfter up01State up02Steps.reverse 3) = up02Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank4 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank4Edge : rankPair (rankAfter up01State up02Steps.reverse 4) = up02Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank5 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank5Edge : rankPair (rankAfter up01State up02Steps.reverse 5) = up02Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank6 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank6Edge : rankPair (rankAfter up01State up02Steps.reverse 6) = up02Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank7 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank7Edge : rankPair (rankAfter up01State up02Steps.reverse 7) = up02Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank8 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank8Edge : rankPair (rankAfter up01State up02Steps.reverse 8) = up02Rank8 := by decide +kernel
private def up02State : Saved := [up02Rank0,up02Rank1,up02Rank2,up02Rank3,up02Rank4,up02Rank5,up02Rank6,up02Rank7,up02Rank8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rows (k : ℕ) (hk : k≤8) :
    row (unpack up02State) k = row (unpack (run up01State up02Steps)) k := by
  have point : row (unpack up02State) k = rankAfter up01State up02Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨up02Rank0.1,up02Rank0.2⟩ : Window) = rankAfter up01State up02Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank1.1,up02Rank1.2⟩ : Window) = rankAfter up01State up02Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank2.1,up02Rank2.2⟩ : Window) = rankAfter up01State up02Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank3.1,up02Rank3.2⟩ : Window) = rankAfter up01State up02Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank4.1,up02Rank4.2⟩ : Window) = rankAfter up01State up02Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank5.1,up02Rank5.2⟩ : Window) = rankAfter up01State up02Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank6.1,up02Rank6.2⟩ : Window) = rankAfter up01State up02Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank7.1,up02Rank7.2⟩ : Window) = rankAfter up01State up02Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨up02Rank8.1,up02Rank8.2⟩ : Window) = rankAfter up01State up02Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank8Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match up01State up02Steps k hk)
private def up02Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up01Dense [15194832,8891402,4908890]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Good : Corr up02State up02Dense up02Lo up02Hi := by
  have weights : ([4908890,8891402,15194832] : List ℕ).map id = up02Steps.map Step.weight := by decide +kernel
  have demand : legal up01Lo up01Hi up02Steps = true := by decide +kernel
  have proof := check_run id [4908890,8891402,15194832] up02Steps up01State up01Dense up01Lo up01Hi weights demand up01Good
  exact transfer_rows up02Rows proof

private def up03Steps : List Step := [⟨17161823,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,28790390,60714571,88912481,109170501,127344712]⟩,⟨18174211,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,8372047,46964601,78888782,107086692,127344712]⟩,⟨20258020,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,28630067,67222621,99146802,127344712]⟩]
private def up03Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up03Hi : List ℕ := [0,0,0,0,0,28630067,67222621,99146802,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03State : Saved := eval% run up02State up03Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Edge : run up02State up03Steps = up03State := by decide +kernel
private def up03Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up02Dense [20258020,18174211,17161823]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Good : Corr up03State up03Dense up03Lo up03Hi := by
  have weights : ([17161823,18174211,20258020] : List ℕ).map id = up03Steps.map Step.weight := by decide +kernel
  have demand : legal up02Lo up02Hi up03Steps = true := by decide +kernel
  have proof := check_run id [17161823,18174211,20258020] up03Steps up02State up02Dense up02Lo up02Hi weights demand up02Good
  rw [up03Edge] at proof
  exact proof

private def up04Steps : List Step := [⟨28197910,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,16830605,56827977,95420531,127344712]⟩,⟨31924181,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,5874417,48754786,88752158,127344712]⟩,⟨38592554,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,44466971,87347340,127344712]⟩]
private def up04Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up04Hi : List ℕ := [0,0,0,0,0,0,44466971,87347340,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04State : Saved := eval% run up03State up04Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Edge : run up03State up04Steps = up04State := by decide +kernel
private def up04Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up03Dense [38592554,31924181,28197910]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Good : Corr up04State up04Dense up04Lo up04Hi := by
  have weights : ([28197910,31924181,38592554] : List ℕ).map id = up04Steps.map Step.weight := by decide +kernel
  have demand : legal up03Lo up03Hi up04Steps = true := by decide +kernel
  have proof := check_run id [28197910,31924181,38592554] up04Steps up03State up03Dense up03Lo up03Hi weights demand up03Good
  rw [up04Edge] at proof
  exact proof

private def up05Steps : List Step := [⟨39997372,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,37071852,84464343,127344712]⟩,⟨42880369,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,26181336,79952221,127344712]⟩,⟨47392491,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,14737309,73573827,127344712]⟩,⟨53770885,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,4355600,68508194,127344712]⟩]
private def up05Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up05Hi : List ℕ := [0,0,0,0,0,0,4355600,68508194,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05State : Saved := eval% run up04State up05Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Edge : run up04State up05Steps = up05State := by decide +kernel
private def up05Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up04Dense [53770885,47392491,42880369,39997372]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Good : Corr up05State up05Dense up05Lo up05Hi := by
  have weights : ([39997372,42880369,47392491,53770885] : List ℕ).map id = up05Steps.map Step.weight := by decide +kernel
  have demand : legal up04Lo up04Hi up05Steps = true := by decide +kernel
  have proof := check_run id [39997372,42880369,47392491,53770885] up05Steps up04State up04Dense up04Lo up04Hi weights demand up04Good
  rw [up05Edge] at proof
  exact proof

private def up06Steps : List Step := [⟨58836518,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,63192118,127344712]⟩,⟨64152594,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,59504927,127344712]⟩,⟨67839785,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,53753334,127344712]⟩,⟨73591378,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,45659368,127344712]⟩,⟨81685344,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,41424515,127344712]⟩,⟨85920197,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,32566301,127344712]⟩]
private def up06Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up06Hi : List ℕ := [0,0,0,0,0,0,0,32566301,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06State : Saved := eval% run up05State up06Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Edge : run up05State up06Steps = up06State := by decide +kernel
private def up06Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up05Dense [85920197,81685344,73591378,67839785,64152594,58836518]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Good : Corr up06State up06Dense up06Lo up06Hi := by
  have weights : ([58836518,64152594,67839785,73591378,81685344,85920197] : List ℕ).map id = up06Steps.map Step.weight := by decide +kernel
  have demand : legal up05Lo up05Hi up06Steps = true := by decide +kernel
  have proof := check_run id [58836518,64152594,67839785,73591378,81685344,85920197] up06Steps up05State up05Dense up05Lo up05Hi weights demand up05Good
  rw [up06Edge] at proof
  exact proof

private def up07Steps : List Step := [⟨94778411,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,20738252,127344712]⟩,⟨106606460,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,18268638,127344712]⟩,⟨109076074,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,5382067,127344712]⟩,⟨121962645,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,2694667,127344712]⟩,⟨124650045,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨132938623,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩]
private def up07Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up07Hi : List ℕ := [0,0,0,0,0,0,0,0,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07State : Saved := eval% run up06State up07Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Edge : run up06State up07Steps = up07State := by decide +kernel
private def up07Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up06Dense [132938623,124650045,121962645,109076074,106606460,94778411]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Good : Corr up07State up07Dense up07Lo up07Hi := by
  have weights : ([94778411,106606460,109076074,121962645,124650045,132938623] : List ℕ).map id = up07Steps.map Step.weight := by decide +kernel
  have demand : legal up06Lo up06Hi up07Steps = true := by decide +kernel
  have proof := check_run id [94778411,106606460,109076074,121962645,124650045,132938623] up07Steps up06State up06Dense up06Lo up06Hi weights demand up06Good
  rw [up07Edge] at proof
  exact proof

private def up08Steps : List Step := [⟨138656482,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨147528537,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨159924127,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨166371088,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨169658141,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨176361240,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨197529409,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨212554251,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨220349726,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨236522432,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩]
private def up08Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up08Hi : List ℕ := [0,0,0,0,0,0,0,0,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up08State : Saved := eval% run up07State up08Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up08Edge : run up07State up08Steps = up08State := by decide +kernel
private def up08Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up07Dense [236522432,220349726,212554251,197529409,176361240,169658141,166371088,159924127,147528537,138656482]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up08Good : Corr up08State up08Dense up08Lo up08Hi := by
  have weights : ([138656482,147528537,159924127,166371088,169658141,176361240,197529409,212554251,220349726,236522432] : List ℕ).map id = up08Steps.map Step.weight := by decide +kernel
  have demand : legal up07Lo up07Hi up08Steps = true := by decide +kernel
  have proof := check_run id [138656482,147528537,159924127,166371088,169658141,176361240,197529409,212554251,220349726,236522432] up08Steps up07State up07Dense up07Lo up07Hi weights demand up07Good
  rw [up08Edge] at proof
  exact proof

private def up09Steps : List Step := [⟨244905999,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨257861876,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨285183759,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨289924998,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨335108556,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨351207964,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨379243032,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨396805136,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨414937795,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨421110914,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩]
private def up09Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up09Hi : List ℕ := [0,0,0,0,0,0,0,0,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up09State : Saved := eval% run up08State up09Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up09Edge : run up08State up09Steps = up09State := by decide +kernel
private def up09Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up08Dense [421110914,414937795,396805136,379243032,351207964,335108556,289924998,285183759,257861876,244905999]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up09Good : Corr up09State up09Dense up09Lo up09Hi := by
  have weights : ([244905999,257861876,285183759,289924998,335108556,351207964,379243032,396805136,414937795,421110914] : List ℕ).map id = up09Steps.map Step.weight := by decide +kernel
  have demand : legal up08Lo up08Hi up09Steps = true := by decide +kernel
  have proof := check_run id [244905999,257861876,285183759,289924998,335108556,351207964,379243032,396805136,414937795,421110914] up09Steps up08State up08Dense up08Lo up08Hi weights demand up08Good
  rw [up09Edge] at proof
  exact proof

private def up10Steps : List Step := [⟨440023353,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨472882006,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨493420437,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨514591847,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨521791867,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨543827297,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨566525946,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨582033335,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨589900990,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨638733615,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩]
private def up10Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up10Hi : List ℕ := [0,0,0,0,0,0,0,0,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up10State : Saved := eval% run up09State up10Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up10Edge : run up09State up10Steps = up10State := by decide +kernel
private def up10Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up09Dense [638733615,589900990,582033335,566525946,543827297,521791867,514591847,493420437,472882006,440023353]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up10Good : Corr up10State up10Dense up10Lo up10Hi := by
  have weights : ([440023353,472882006,493420437,514591847,521791867,543827297,566525946,582033335,589900990,638733615] : List ℕ).map id = up10Steps.map Step.weight := by decide +kernel
  have demand : legal up09Lo up09Hi up10Steps = true := by decide +kernel
  have proof := check_run id [440023353,472882006,493420437,514591847,521791867,543827297,566525946,582033335,589900990,638733615] up10Steps up09State up09Dense up09Lo up09Hi weights demand up09Good
  rw [up10Edge] at proof
  exact proof

private def up11Steps : List Step := [⟨681612841,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨690433172,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨708322419,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨735785504,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨764016136,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨773599358,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨832952353,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨853455658,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨884899470,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨928133296,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩]
private def up11Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up11Hi : List ℕ := [0,0,0,0,0,0,0,0,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up11State : Saved := eval% run up10State up11Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up11Edge : run up10State up11Steps = up11State := by decide +kernel
private def up11Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up10Dense [928133296,884899470,853455658,832952353,773599358,764016136,735785504,708322419,690433172,681612841]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up11Good : Corr up11State up11Dense up11Lo up11Hi := by
  have weights : ([681612841,690433172,708322419,735785504,764016136,773599358,832952353,853455658,884899470,928133296] : List ℕ).map id = up11Steps.map Step.weight := by decide +kernel
  have demand : legal up10Lo up10Hi up11Steps = true := by decide +kernel
  have proof := check_run id [681612841,690433172,708322419,735785504,764016136,773599358,832952353,853455658,884899470,928133296] up11Steps up10State up10Dense up10Lo up10Hi weights demand up10Good
  rw [up11Edge] at proof
  exact proof

private def up12Steps : List Step := [⟨984328452,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1031050306,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1091719005,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1142111623,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1181013980,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1220883468,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1248008267,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1303587557,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1346454342,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩,⟨1375604243,[0,0,0,0,0,0,0,0,118956104],[0,0,0,0,0,0,0,0,127344712]⟩]
private def up12Lo : List ℕ := [0,0,0,0,0,0,0,0,118956104]
private def up12Hi : List ℕ := [0,0,0,0,0,0,0,0,127344712]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up12State : Saved := eval% run up11State up12Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up12Edge : run up11State up12Steps = up12State := by decide +kernel
private def up12Dense : List ℕ := _root_.Balanced.runRows id 8 127344711 up11Dense [1375604243,1346454342,1303587557,1248008267,1220883468,1181013980,1142111623,1091719005,1031050306,984328452]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up12Good : Corr up12State up12Dense up12Lo up12Hi := by
  have weights : ([984328452,1031050306,1091719005,1142111623,1181013980,1220883468,1248008267,1303587557,1346454342,1375604243] : List ℕ).map id = up12Steps.map Step.weight := by decide +kernel
  have demand : legal up11Lo up11Hi up12Steps = true := by decide +kernel
  have proof := check_run id [984328452,1031050306,1091719005,1142111623,1181013980,1220883468,1248008267,1303587557,1346454342,1375604243] up12Steps up11State up11Dense up11Lo up11Hi weights demand up11Good
  rw [up12Edge] at proof
  exact proof

abbrev terminal : Window := row (unpack up12State) 8
set_option maxRecDepth 10000 in
private theorem lower_shape : down08Dense = _root_.Balanced.runRows id 8 127344711 [1] [0,1882349,3640183,5279118,7761299,8222107,9536745,10358566,10753652,11513087,13558312,15282813,15541566,16035943,16271879,17345130,17539536,18084872,18576325,18875844,19285588,19650953,19763458,20261722,20349329,20590060,20733207,21137779,21228984,21270978,21348181,21383558,21448271,21555717,21619400,21654851,21698817,21711261,21733180,21759452,21766654,21784266,21796811,21802898,21805369,21809334,21813295,21814196,21815977,21816600,21816795,21817024,21817082,21817133] := by
  unfold down08Dense down07Dense down06Dense down05Dense down04Dense down03Dense down02Dense down01Dense
  simp only [← append_dense] <;> rfl

set_option maxRecDepth 10000 in
private theorem dense_shape : up12Dense =
    _root_.Balanced.runRows id 8 127344711 (_root_.Balanced.reverseRows 8
      (_root_.Balanced.runRows id 8 127344711 [1] [0,1882349,3640183,5279118,7761299,8222107,9536745,10358566,10753652,11513087,13558312,15282813,15541566,16035943,16271879,17345130,17539536,18084872,18576325,18875844,19285588,19650953,19763458,20261722,20349329,20590060,20733207,21137779,21228984,21270978,21348181,21383558,21448271,21555717,21619400,21654851,21698817,21711261,21733180,21759452,21766654,21784266,21796811,21802898,21805369,21809334,21813295,21814196,21815977,21816600,21816795,21817024,21817082,21817133])) [1375604243,1346454342,1303587557,1248008267,1220883468,1181013980,1142111623,1091719005,1031050306,984328452,928133296,884899470,853455658,832952353,773599358,764016136,735785504,708322419,690433172,681612841,638733615,589900990,582033335,566525946,543827297,521791867,514591847,493420437,472882006,440023353,421110914,414937795,396805136,379243032,351207964,335108556,289924998,285183759,257861876,244905999,236522432,220349726,212554251,197529409,176361240,169658141,166371088,159924127,147528537,138656482,132938623,124650045,121962645,109076074,106606460,94778411,85920197,81685344,73591378,67839785,64152594,58836518,53770885,47392491,42880369,39997372,38592554,31924181,28197910,20258020,18174211,17161823,15194832,8891402,4908890,4161355,2713438,656109] := by
  unfold up12Dense up11Dense up10Dense up09Dense up08Dense up07Dense up06Dense up05Dense up04Dense up03Dense up02Dense up01Dense pivotDense
  simp only [← append_dense,lower_shape] <;> rfl

private def lowAgree : PureReverse.lowWs 54 = [0,1882349,3640183,5279118,7761299,8222107,9536745,10358566,10753652,11513087,13558312,15282813,15541566,16035943,16271879,17345130,17539536,18084872,18576325,18875844,19285588,19650953,19763458,20261722,20349329,20590060,20733207,21137779,21228984,21270978,21348181,21383558,21448271,21555717,21619400,21654851,21698817,21711261,21733180,21759452,21766654,21784266,21796811,21802898,21805369,21809334,21813295,21814196,21815977,21816600,21816795,21817024,21817082,21817133] := by decide +kernel
private def highAgree : PureReverse.highWs 54 = [1375604243,1346454342,1303587557,1248008267,1220883468,1181013980,1142111623,1091719005,1031050306,984328452,928133296,884899470,853455658,832952353,773599358,764016136,735785504,708322419,690433172,681612841,638733615,589900990,582033335,566525946,543827297,521791867,514591847,493420437,472882006,440023353,421110914,414937795,396805136,379243032,351207964,335108556,289924998,285183759,257861876,244905999,236522432,220349726,212554251,197529409,176361240,169658141,166371088,159924127,147528537,138656482,132938623,124650045,121962645,109076074,106606460,94778411,85920197,81685344,73591378,67839785,64152594,58836518,53770885,47392491,42880369,39997372,38592554,31924181,28197910,20258020,18174211,17161823,15194832,8891402,4908890,4161355,2713438,656109] := by decide +kernel
private theorem run_eq (f : ℕ → ℕ) (c cap : ℕ) (s xs : List ℕ) :
    FourthExchange.Balanced.runRows f c cap s xs = _root_.Balanced.runRows f c cap s xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [FourthExchange.Balanced.runRows,FourthQuotientCount.strictRows_eq,
        _root_.Balanced.runRows_cons,ih]

private theorem map_run (w : ℕ → ℕ) (c cap : ℕ) (s xs : List ℕ) :
    _root_.Balanced.runRows w c cap s xs = _root_.Balanced.runRows id c cap s (xs.map w) := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons,_root_.Balanced.runRows_cons,id_eq,ih]

private theorem modelRows (k c b : ℕ) :
    PureReverse.denseRows k c b =
    _root_.Balanced.runRows id c (b-Limits.initial k)
      (_root_.Balanced.reverseRows c
        (_root_.Balanced.runRows id c (b-Limits.initial k) [1] (PureReverse.lowWs k)))
      (PureReverse.highWs k) := by
  unfold PureReverse.denseRows PureReverse.lowWs PureReverse.highWs
  rw [run_eq,run_eq,map_run (Limits.up k),map_run (Limits.down k)] <;> rfl



private def absoluteBase : Limits.initial 54 = 216588216 := by decide +kernel
private def boundOK : Limits.checkBounds 54 8 (343932928-1)=true := by decide +kernel
theorem high_iff (q : ℕ) (lo : 335544320≤q) (hi : q<343932928) :
    FourthRep.Reach 54 q ↔ (expanded terminal).testBit (q-216588216)=true := by
  have within : q≤343932928-1 := by omega
  have bridge := PureReverse.dense_bit 54 8 (343932928-1) q boundOK within
  rw [absoluteBase] at bridge
  have dense : PureReverse.denseRows 54 8 (343932928-1)=up12Dense := by
    rw [modelRows,absoluteBase,lowAgree,highAgree,dense_shape]
  rw [dense] at bridge
  have point := up12Good 8 (q-216588216) (by decide)
    (by change q-216588216≤127344711; omega)
    (by change 118956104≤q-216588216; omega)
    (by change 127344712>q-216588216; omega)
  change (expanded terminal).testBit (q-216588216)=(lookup up12Dense 8).testBit (q-216588216) at point
  refine bridge.trans ⟨fun h => point.trans h.2,fun h => ⟨by omega,point.symm.trans h⟩⟩
end High151

namespace Mixed151
open Finset FourthWindow
open SevenCount.Tally
open scoped Classical

open FourthRep in
private theorem lower_weight {k q t : ℕ} (rep : Reach k q)
    (small_card : (primes t).card ≤ k) :
    (∑ p ∈ primes t, weight p) ≤ q := by
  obtain ⟨s,hs,card,sum⟩ := rep
  have left : ∀ p ∈ primes t, weight p≤weight t := by
    intro p hp
    have range := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 4)
  have right : ∀ p ∈ s \ primes t, weight t≤weight p := by
    intro p hp
    have present := Finset.mem_sdiff.mp hp
    have good := (Finset.mem_filter.mp (hs present.1)).2
    have ge : t≤p := by
      by_contra! h
      exact present.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,good⟩)
    exact Nat.div_le_div_right (Nat.pow_le_pow_left ge 4)
  have compared := minimum_sum (primes t) s weight (weight t) left right (by simpa only [card] using small_card)
  simpa only [sum] using compared




set_option maxRecDepth 10000 in
private def first70 : (FourthRep.primes 373).card=70 ∧
    (∑ p ∈ FourthRep.primes 373, FourthRep.weight p)=940538346 := by decide +kernel

private theorem represented (q : ℕ) (lo : 335544320 ≤ q) (hi : q < 343932928) :
    OMA.S_oeis_a121571.Rep (240*q+151) ↔
      (expanded Low151.terminal).testBit (q-2)=true ∨
        (expanded High151.terminal).testBit (q-216588216)=true := by
  have physical : 240*q+151≤FourthRep.B := by change 240*q+151≤340250525752; omega
  have quotient : q≤FourthRep.B/240 := by change q≤1417710523; omega
  have two : 2≤q := by omega
  have low := Low151.low_iff (q-2) (by omega) (by omega)
  have high := High151.high_iff q lo hi
  change FourthRep.BRep (240*q+151) ↔ _
  rw [FourthRep.rep_iff physical]
  constructor
  · rintro ⟨e,he,k,hk,t,ht,eq,found⟩
    simp only [FourthRep.offsets,Finset.mem_insert,Finset.mem_singleton] at he
    have choices : (k=6 ∧ t=q-2) ∨ (k=54 ∧ t=q) ∨ (70≤k ∧ t≤q) := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rcases choices with ⟨kr,tq⟩ | ⟨kr,tq⟩ | ⟨kr,tq⟩
    · rw [kr,tq] at found
      exact Or.inl (low.mp found)
    · rw [kr,tq] at found
      exact Or.inr (high.mp found)
    · have impossible := lower_weight (t:=373) found (by rw [first70.1]; exact kr)
      rw [first70.2] at impossible
      omega
  · rintro (little|large)
    · exact ⟨625,by decide,6,by decide,q-2,by omega,by omega,low.mpr little⟩
    · exact ⟨97,by decide,54,by decide,q,quotient,by omega,high.mpr large⟩


private def pageMask :=
  FourthExchange.GlobalLow.slice Low151.terminal.bits Low151.terminal.offset 335544318 8388608 |||
    FourthExchange.GlobalLow.slice High151.terminal.bits High151.terminal.offset 118956104 8388608

private theorem point (i : ℕ) (fit : i < 8388608) :
    pageMask.testBit i = true ↔ OMA.S_oeis_a121571.Rep (240*(335544320+i)+151) := by
  have lo : 335544320 ≤ 335544320+i := by omega
  have hi : 335544320+i < 343932928 := by omega
  have left := FourthExchange.GlobalLow.bit_slice Low151.terminal.bits Low151.terminal.offset 335544318 8388608 i fit
  have right := FourthExchange.GlobalLow.bit_slice High151.terminal.bits High151.terminal.offset 118956104 8388608 i fit
  change _ = (expanded Low151.terminal).testBit (335544318+i) at left
  change _ = (expanded High151.terminal).testBit (118956104+i) at right
  rw [pageMask,Nat.testBit_lor,Bool.or_eq_true,left,right,represented _ lo hi]
  rw [show 335544320+i-2=335544318+i by omega,show 335544320+i-216588216=118956104+i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked : FourthWinFast.pop 8388608 pageMask=160 := by decide +kernel

private theorem count_window (P : ℕ → Prop) (D : DecidablePred (fun q => ¬P q)) (w value : ℕ) (bits : ℕ)
    (law : ∀ i<w, (¬P i) ↔ bits.testBit i=false)
    (tally : missingSum bits w=value) :
    (@Finset.filter ℕ (fun q => ¬ P q) D (range w)).card=value := by
  rw [Finset.card_filter,← tally]
  unfold missingSum
  apply sum_congr rfl
  intro i hi
  have fact := law i (mem_range.mp hi)
  by_cases hit : bits.testBit i=false
  · simp only [if_pos hit,if_pos (fact.mpr hit)]
  · have disagree : ¬(¬P i) := fun miss => hit (fact.mp miss)
    simp only [if_neg hit,if_neg disagree]

private theorem filterMember (S : Finset ℕ) (predicate : ℕ → Prop)
    (D : DecidablePred predicate) (q : ℕ) :
    q ∈ @Finset.filter ℕ predicate D S ↔ q ∈ S ∧ predicate q := by
  letI := D
  exact Finset.mem_filter

private theorem retainCount (S T U : Finset ℕ) (predicate : ℕ → Prop) (size : ℕ)
    (count : U.card = size)
    (left : ∀ q, q ∈ T ↔ q ∈ S ∧ predicate q)
    (right : ∀ q, q ∈ U ↔ q ∈ S ∧ predicate q) :
    T.card = size := by
  have same : T = U := Finset.ext fun q => (left q).trans (right q).symm
  exact (congrArg Finset.card same).trans count



set_option maxRecDepth 10000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  let P (i : ℕ) : Prop := OMA.S_oeis_a121571.Rep (240*(335544320+i)+151)
  have exactPoint (i : ℕ) (hi : i<8388608) : (¬P i) ↔ pageMask.testBit i=false := by
    change (¬ OMA.S_oeis_a121571.Rep (240*(335544320+i)+151)) ↔ _
    rw [← point i hi]
    cases pageMask.testBit i <;> decide
  have count := count_window P (fun q => Classical.propDecidable (¬P q))
    8388608 160 pageMask exactPoint ((pop_eq_sum _ _ (by decide)).symm.trans checked)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1
  refine retainCount (range 8388608) _ _ (fun q => ¬P q) 160 count ?_ ?_
  · intro q
    exact (filterMember _ (fun i => ¬ OMA.S_oeis_a121571.Rep (240*(335544320+i)+151)) _ q).trans Iff.rfl
  · intro q
    exact filterMember _ (fun i => ¬P i) (fun i => Classical.propDecidable (¬P i)) q
end Mixed151

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := Mixed151.answer
