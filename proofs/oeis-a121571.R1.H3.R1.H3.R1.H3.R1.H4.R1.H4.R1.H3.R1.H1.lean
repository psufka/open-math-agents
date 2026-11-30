import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1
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


namespace FourthQuotientCount.DAG
open Finset

structure Band where
  n : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def empty : Band := ⟨0,0,1,0⟩

def Good (w : ℕ → ℕ) (b : Band) : Prop :=
  ∀ q, b.lo ≤ q → q ≤ b.hi → Reach w (range b.n) b.k q

theorem empty_good (w : ℕ → ℕ) : Good w empty := by
  intro q lhs rhs
  change 1 ≤ q at lhs
  change q ≤ 0 at rhs
  omega

def move (w : ℕ → ℕ) (b : Band) (n : ℕ) : Band :=
  if b.n < n then ⟨n,b.k+1,b.lo+w (n-1),b.hi+w (n-1)⟩ else empty

theorem move_good {w : ℕ → ℕ} {b : Band} (h : Good w b) (n : ℕ) : Good w (move w b n) := by
  unfold move
  split
  · rename_i ht
    intro q hq htop
    change b.lo+w (n-1) ≤ q at hq
    change q ≤ b.hi+w (n-1) at htop
    change Reach w (range n) (b.k+1) q
    obtain ⟨s,sub,card,sum⟩ := h (q-w (n-1)) (by omega) (by omega)
    have no : n-1 ∉ s := fun hp => by have := Finset.mem_range.mp (sub hp); omega
    refine ⟨insert (n-1) s, ?_, by rw [Finset.card_insert_of_notMem no,card], ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with eq | old
      · exact Finset.mem_range.mpr (by omega)
      · apply Finset.mem_range.mpr
        have := Finset.mem_range.mp (sub old)
        omega
    · rw [Finset.sum_insert no,sum]; omega
  · exact empty_good w

def flip (w : ℕ → ℕ) (b : Band) : Band :=
  let total := ∑ i ∈ range b.n, w i
  if b.lo ≤ b.hi ∧ b.hi ≤ total then ⟨b.n,b.n-b.k,total-b.hi,total-b.lo⟩ else empty

theorem flip_good {w : ℕ → ℕ} {b : Band} (h : Good w b) : Good w (flip w b) := by
  dsimp only [flip]
  split
  · rename_i ok
    intro q hq htop
    let total := ∑ i ∈ range b.n, w i
    change total-b.hi ≤ q at hq
    change q ≤ total-b.lo at htop
    change b.lo ≤ b.hi ∧ b.hi ≤ total at ok
    obtain ⟨s,sub,card,wt⟩ := h (total-q) (by omega) (by omega)
    have hs := Finset.sum_sdiff (f := w) sub
    change (∑ i ∈ range b.n \ s, w i) + (∑ i ∈ s, w i) = total at hs
    refine ⟨range b.n \ s, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub,Finset.card_range,card]
    · omega
  · exact empty_good w

def join (a b : Band) : Band :=
  if a.k=b.k ∧ a.lo≤a.hi ∧ b.lo≤b.hi ∧ a.lo≤b.hi+1 ∧ b.lo≤a.hi+1 then
    ⟨max a.n b.n,a.k,min a.lo b.lo,max a.hi b.hi⟩ else empty

theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

theorem join_good {w : ℕ → ℕ} {a b : Band} (ha : Good w a) (hb : Good w b) : Good w (join a b) := by
  unfold join
  split
  · rename_i ok
    intro q hq ht
    change min a.lo b.lo ≤ q at hq
    change q ≤ max a.hi b.hi at ht
    change Reach w (range (max a.n b.n)) a.k q
    by_cases left : a.lo ≤ q ∧ q ≤ a.hi
    · exact on_larger_prefix (le_max_left _ _) (ha q left.1 left.2)
    · rw [ok.1]
      exact on_larger_prefix (le_max_right _ _) (hb q (by omega) (by omega))
  · exact empty_good w

inductive Op where
  | e (i : ℕ)
  | t (i n : ℕ)
  | f (i : ℕ)
  | u (i j : ℕ)

def findBand (a : Array Band) (i : ℕ) : Band := a[i]?.getD empty

def ArrayGood (w : ℕ → ℕ) (a : Array Band) := ∀ b ∈ a, Good w b

theorem find_good {w : ℕ → ℕ} {a : Array Band} (valid : ArrayGood w a) (i : ℕ) :
    Good w (findBand a i) := by
  cases eq : a[i]? with
  | none => simpa [findBand,eq] using empty_good w
  | some b => simpa [findBand,eq] using valid b (Array.mem_of_getElem? eq)

def perform (w : ℕ → ℕ) (seeds memo : Array Band) : Op → Band
  | .e i => findBand seeds i
  | .t i n => move w (findBand memo i) n
  | .f i => flip w (findBand memo i)
  | .u i j => join (findBand memo i) (findBand memo j)

theorem perform_good {w : ℕ → ℕ} {seeds memo : Array Band}
    (hs : ArrayGood w seeds) (hm : ArrayGood w memo) (op : Op) : Good w (perform w seeds memo op) := by
  cases op with
  | e i => exact find_good hs i
  | t i n => exact move_good (find_good hm i) n
  | f i => exact flip_good (find_good hm i)
  | u i j => exact join_good (find_good hm i) (find_good hm j)

def replay (w : ℕ → ℕ) (seeds : Array Band) (ops : List Op) (memo : Array Band) :=
  ops.foldl (fun m op => m.push (perform w seeds m op)) memo

theorem replay_good {w : ℕ → ℕ} {seeds : Array Band} (hs : ArrayGood w seeds) (ops : List Op)
    {memo : Array Band} (hm : ArrayGood w memo) : ArrayGood w (replay w seeds ops memo) := by
  induction ops generalizing memo with
  | nil => exact hm
  | cons op rest ih =>
    apply ih
    intro b hb
    rcases Array.mem_push.mp hb with old | rfl
    · exact hm b old
    · exact perform_good hs hm op

end FourthQuotientCount.DAG
namespace FourthQuotientCount.DAG
open Finset

structure Window where
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def testWindow (C H : ℕ) (table : List ℕ) (win : Window) :=
  decide (win.k ≤ C ∧ win.hi ≤ H) && fullMask (lookup table win.k) win.lo win.hi

def checkLeaves (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ → List (List Window) → Bool
  | _, _, [] => true
  | n, table, group :: tail => strictRows table fun table => group.all (testWindow C H table) &&
      checkLeaves w C H (n+1) (advance C H (w n) table) tail

def leafBands : ℕ → List (List Window) → List Band
  | _, [] => []
  | n, group::tail => group.map (fun v => ⟨n,v.k,v.lo,v.hi⟩) ++ leafBands (n+1) tail

theorem locally_checked {w : ℕ → ℕ} {C H n : ℕ} {table : List ℕ}
    (sound : ExactRows w (range n) C H table) (win : Window) (ok : testWindow C H table win = true) :
    Good w ⟨n,win.k,win.lo,win.hi⟩ := by
  simp only [testWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro q left right
  exact (sound win.k q ok.1.1 (right.trans ok.1.2)).mp (fullMask_sound ok.2 q left right)

theorem checked_leaves {w : ℕ → ℕ} {C H : ℕ} (groups : List (List Window))
    {n : ℕ} {table : List ℕ} (sound : ExactRows w (range n) C H table)
    (check : checkLeaves w C H n table groups = true) : ∀ b ∈ leafBands n groups, Good w b := by
  induction groups generalizing n table with
  | nil => simp [leafBands]
  | cons group rest ih =>
    simp only [checkLeaves,strictRows_eq,Bool.and_eq_true] at check
    intro b hb
    rw [leafBands,List.mem_append] at hb
    rcases hb with member | member
    · obtain ⟨win, hwin, rfl⟩ := List.mem_map.mp member
      exact locally_checked sound win (List.all_eq_true.mp check.1 win hwin)
    · have hnew : ExactRows w (range (n+1)) C H (advance C H (w n) table) := by
        rw [Finset.range_add_one]
        exact advance_exact sound (by simp)
      exact ih hnew check.2 b member

theorem from_start {w : ℕ → ℕ} {C H : ℕ} {groups : List (List Window)}
    (ok : checkLeaves w C H 0 [1] groups = true) : ∀ b ∈ leafBands 0 groups, Good w b :=
  checked_leaves groups (by simpa using start_exact w C H) ok

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG.Audit.Data
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace Index88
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

end Index88


namespace FourthQuotientCount.DAG.Cells
open Finset
def CellOK (w : ℕ → ℕ) (n k v : ℕ) : Prop :=
  ∀ q, v.testBit q = true → Reach w (range n) k q

def mix (a b d cap : ℕ) : ℕ :=
  a ||| ((b <<< d) &&& ((1 <<< (cap+1))-1))

theorem cell_unit (w : ℕ → ℕ) (n : ℕ) : CellOK w n 0 1 := by
  intro q h
  exact empty_card.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)

theorem cell_empty (w : ℕ → ℕ) (n k : ℕ) : CellOK w n k 0 := by
  intro q h
  simp at h

theorem cell_step (w : ℕ → ℕ) (n k a b cap : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mix a b (w n) cap) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mix,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true,
    Nat.testBit_shiftLeft,decide_eq_true_eq] at h
  rcases h with h | ⟨⟨le,hit⟩,_⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def mixPlain (a b d : ℕ) : ℕ := a ||| (b <<< d)

theorem cell_step_plain (w : ℕ → ℕ) (n k a b : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mixPlain a b (w n)) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mixPlain,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨le,hit⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def clip (v cap : ℕ) := v &&& ((1 <<< (cap+1))-1)

theorem cell_cut {w : ℕ → ℕ} {n k v : ℕ} (h : CellOK w n k v) (cap : ℕ) :
    CellOK w n k (clip v cap) := by
  intro q hq
  simp only [clip,Nat.testBit_land,Bool.and_eq_true] at hq
  exact h q hq.1

theorem cell_band {w : ℕ → ℕ} {n k v lo hi : ℕ} (sound : CellOK w n k v)
    (ok : fullMask v lo hi = true) : Good w ⟨n,k,lo,hi⟩ := by
  intro q a b
  exact sound q (fullMask_sound ok q a b)

end FourthQuotientCount.DAG.Cells





































































namespace FourthExchange.CompactCentral
open FourthQuotientCount FourthQuotientCount.DAG.Audit.Data FourthQuotientCount.DAG.Cells
open FourthWindow

abbrev Bank := List ℕ

private def takeRow (n cap v : ℕ) : ℕ :=
  if weight n≤cap then clip v (cap-weight n) else 0

private theorem take_good (n cap k : ℕ) {v : ℕ} (good : CellOK weight n k v) :
    CellOK weight n k (takeRow n cap v) := by
  unfold takeRow
  split
  · exact cell_cut good _
  · exact cell_empty weight n k

private def cell (n : ℕ) (s : Bank) (caps : List (Option ℕ)) : ℕ → ℕ
  | 0 => 1
  | k+1 => match caps[k+1]?.getD none with
    | none => 0
    | some cap =>
      clip (mixPlain (clip (lookup s (k+1)) cap) (takeRow n cap (lookup s k)) (weight n)) cap

def step (n : ℕ) (s : Bank) (caps : List (Option ℕ)) : Bank :=
  forceNats ((List.range 7).map (cell n s caps)) [] id

def replay : ℕ → Bank → List (List (Option ℕ)) → Bank
  | _,s,[] => s
  | n,s,c::more => replay (n+1) (step n s c) more

def Sound (n : ℕ) (s : Bank) : Prop := ∀ k≤6, CellOK weight n k (lookup s k)

private theorem step_good (n : ℕ) (s : Bank) (caps : List (Option ℕ)) (before : Sound n s) :
    Sound (n+1) (step n s caps) := by
  intro k hk
  have pick : lookup (step n s caps) k = cell n s caps k := by
    rw [step,forceNats_eq]
    simp [lookup,List.getElem?_range (show k<7 by omega)]
  rw [pick]
  cases k with
  | zero => exact cell_unit weight (n+1)
  | succ k =>
    cases cap : caps[k+1]?.getD none with
    | none => simpa only [cell,cap] using cell_empty weight (n+1) (k+1)
    | some c =>
      simp only [cell,cap]
      exact cell_cut (cell_step_plain weight n k _ _
        (cell_cut (before (k+1) hk) c) (take_good n c k (before k (by omega)))) c

theorem replay_good (steps : List (List (Option ℕ))) (n : ℕ) (s : Bank) (before : Sound n s) :
    Sound (n+steps.length) (replay n s steps) := by
  induction steps generalizing n s with
  | nil => simpa only [List.length_nil,Nat.add_zero,replay] using before
  | cons cap more ih =>
    have next := ih (n+1) (step n s cap) (step_good n s cap before)
    simpa only [replay,List.length_cons,Nat.add_assoc,Nat.add_comm 1 more.length] using next

theorem start : Sound 0 [1] := by
  intro k hk
  cases k with
  | zero => exact cell_unit weight 0
  | succ k => simpa [lookup] using cell_empty weight 0 (k+1)

end FourthExchange.CompactCentral


namespace FourthExchange.CompactCentral
open FourthQuotientCount FourthQuotientCount.DAG.Audit.Data FourthQuotientCount.DAG.Cells

private def caps8 : List (List (Option ℕ)) := [[none,(some 144692085),none,none,none,none,none],[none,(some 144689199),(some 144692146),none,none,none,none],[none,(some 144685470),(some 144689318),(some 144692265),none,none,none],[none,(some 144678009),(some 144685818),(some 144689666),(some 144692613),none,none],[none,(some 144666778),(some 144678552),(some 144686361),(some 144690209),(some 144693156),none],[none,(some 144653699),(some 144667944),(some 144679718),(some 144687527),(some 144691375),(some 144694322)],[none,(some 144636314),(some 144656646),(some 144670891),(some 144682665),(some 144690474),(some 144694322)],[none,(some 144607285),(some 144640162),(some 144660494),(some 144674739),(some 144686513),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at8 : Bank := eval% replay 0 [1] caps8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8 : replay 0 [1] caps8=at8 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law8 : Sound 8 at8 := by
  have exactEdge := replay_good caps8 0 [1] start
  rw [edge8] at exactEdge
  exact exactEdge

private def caps16 : List (List (Option ℕ)) := [[none,(some 144564605),(some 144615094),(some 144647971),(some 144668303),(some 144682548),(some 144694322)],[none,(some 144518688),(some 144576379),(some 144626868),(some 144659745),(some 144680077),(some 144694322)],[none,(some 144448970),(some 144532933),(some 144590624),(some 144641113),(some 144673990),(some 144694322)],[none,(some 144363420),(some 144469302),(some 144553265),(some 144610956),(some 144661445),(some 144694322)],[none,(some 144277971),(some 144396297),(some 144502179),(some 144586142),(some 144643833),(some 144694322)],[none,(some 144166168),(some 144328460),(some 144446786),(some 144552668),(some 144636631),(some 144694322)],[none,(some 144026116),(some 144223859),(some 144386151),(some 144504477),(some 144610359),(some 144694322)],[none,(some 143848653),(some 144110079),(some 144307822),(some 144470114),(some 144588440),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at16 : Bank := eval% replay 8 at8 caps16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge16 : replay 8 at8 caps16=at16 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law16 : Sound 16 at16 := by
  have exactEdge := replay_good caps16 8 at8 law8
  rw [edge16] at exactEdge
  exact exactEdge

private def caps24 : List (List (Option ℕ)) := [[none,(some 143585663),(some 143954535),(some 144215961),(some 144413704),(some 144575996),(some 144694322)],[none,(some 143270404),(some 143703989),(some 144072861),(some 144334287),(some 144532030),(some 144694322)],[none,(some 142963734),(some 143432696),(some 143866281),(some 144235153),(some 144496579),(some 144694322)],[none,(some 142615312),(some 143161477),(some 143630439),(some 144064024),(some 144432896),(some 144694322)],[none,(some 142288579),(some 142876738),(some 143422903),(some 143891865),(some 144325450),(some 144694322)],[none,(some 141978087),(some 142657451),(some 143245610),(some 143791775),(some 144260737),(some 144694322)],[none,(some 141327736),(some 142411672),(some 143091036),(some 143679195),(some 144225360),(some 144694322)],[none,(some 140569615),(some 141796698),(some 142880634),(some 143559998),(some 144148157),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at24 : Bank := eval% replay 16 at16 caps24
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge24 : replay 16 at16 caps24=at24 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law24 : Sound 24 at24 := by
  have exactEdge := replay_good caps24 16 at16 law16
  rw [edge24] at exactEdge
  exact exactEdge

private def caps32 : List (List (Option ℕ)) := [[none,(some 139647966),(some 141115780),(some 142342863),(some 143426799),(some 144106163),(some 144694322)],[none,(some 138680704),(some 140236125),(some 141703939),(some 142931022),(some 144014958),(some 144694322)],[none,(some 137306383),(some 139360068),(some 140915489),(some 142383303),(some 143610386),(some 144694322)],[none,(some 136224129),(some 138390319),(some 140444004),(some 141999425),(some 143467239),(some 144694322)],[none,(some 134919657),(some 137451212),(some 139617402),(some 141671087),(some 143226508),(some 144694322)],[none,(some 133446172),(some 136387471),(some 138919026),(some 141085216),(some 143138901),(some 144694322)],[none,(some 131760775),(some 135001593),(some 137942892),(some 140474447),(some 142640637),(some 144694322)],[none,(some 130082189),(some 133814460),(some 137055278),(some 139996577),(some 142528132),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at32 : Bank := eval% replay 24 at24 caps32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge32 : replay 24 at24 caps32=at32 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law32 : Sound 32 at32 := by
  have exactEdge := replay_good caps32 24 at24 law24
  rw [edge32] at exactEdge
  exact exactEdge

private def caps40 : List (List (Option ℕ)) := [[none,(some 127970772),(some 132248379),(some 135980650),(some 139221468),(some 142162767),(some 144694322)],[none,(some 126030314),(some 130502327),(some 134779934),(some 138512205),(some 141753023),(some 144694322)],[none,(some 123426349),(some 128971613),(some 133443626),(some 137721233),(some 141453504),(some 144694322)],[none,(some 120885967),(some 126667167),(some 132212431),(some 136684444),(some 140962051),(some 144694322)],[none,(some 118342661),(some 124618238),(some 130399438),(some 135944702),(some 140416715),(some 144694322)],[none,(some 116085938),(some 122620268),(some 128895845),(some 134677045),(some 140222309),(some 144694322)],[none,(some 112299120),(some 120557951),(some 127092281),(some 133367858),(some 139149058),(some 144694322)],[none,(some 107540328),(some 117844384),(some 126103215),(some 132637545),(some 138913122),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at40 : Bank := eval% replay 32 at32 caps40
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge40 : replay 32 at32 caps40=at40 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law40 : Sound 40 at40 := by
  have exactEdge := replay_good caps40 32 at32 law32
  rw [edge40] at exactEdge
  exact exactEdge

private def caps48 : List (List (Option ℕ)) := [[none,(some 102258037),(some 113321528),(some 123625584),(some 131884415),(some 138418745),(some 144694322)],[none,(some 97075037),(some 108533614),(some 119597105),(some 129901161),(some 138159992),(some 144694322)],[none,(some 91328969),(some 103609367),(some 115067944),(some 126131435),(some 136435491),(some 144694322)],[none,(some 85992764),(some 99587800),(some 111868198),(some 123326775),(some 134390266),(some 144694322)],[none,(some 82240976),(some 96296820),(some 109891856),(some 122172254),(some 133630831),(some 144694322)],[none,(some 76766442),(some 93304467),(some 107360311),(some 120955347),(some 133235745),(some 144694322)],[none,(some 70048059),(some 88225019),(some 104763044),(some 118818888),(some 132413924),(some 144694322)],[none,(some 62393663),(some 82328457),(some 100505417),(some 117043442),(some 131099286),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at48 : Bank := eval% replay 40 at40 caps48
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge48 : replay 40 at40 caps48=at48 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law48 : Sound 48 at48 := by
  have exactEdge := replay_good caps48 40 at40 law40
  rw [edge48] at exactEdge
  exact exactEdge

private def caps54 : List (List (Option ℕ)) := [[none,(some 54171556),(some 75988699),(some 95923493),(some 114100453),(some 130638478),(some 144694322)],[none,(some 45754148),(some 68227400),(some 90044543),(some 109979337),(some 128156297),(some 144694322)],[none,(some 37761592),(some 62292173),(some 84765425),(some 106582568),(some 126517362),(some 144694322)],[none,(some 29960054),(some 55938552),(some 80469133),(some 102942385),(some 124759528),(some 144694322)],[none,(some 23168815),(some 49894848),(some 75873346),(some 100403927),(some 122877179),(some 144694322)],[none,(some 14277413),(some 44985958),(some 71711991),(some 97690489),(some 122221070),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at54 : Bank := eval% replay 48 at48 caps54
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge54 : replay 48 at48 caps54=at54 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law54 : Sound 54 at54 := by
  have exactEdge := replay_good caps54 48 at48 law48
  rw [edge54] at exactEdge
  exact exactEdge

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 36750665),(some 67459210),(some 94185243),(some 120163741),(some 144694322)],[none,none,(some 24269271),(some 61281246),(some 91989791),(some 118715824),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at56 : Bank := eval% replay 54 at54 caps56
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge56 : replay 54 at54 caps56=at56 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law56 : Sound 56 at56 := by
  have exactEdge := replay_good caps56 54 at54 law54
  rw [edge56] at exactEdge
  exact exactEdge

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 11268803),(some 50247769),(some 87259744),(some 117968289),(some 144694322)],[none,none,none,(some 37994836),(some 76973802),(some 113985777),(some 144694322)],[none,none,none,(some 28712027),(some 68703381),(some 107682347),(some 144694322)],[none,none,none,(some 23648839),(some 65724002),(some 105715356),(some 144694322)],[none,none,none,(some 12612752),(some 62627805),(some 104702968),(some 144694322)],[none,none,none,(some 1409637),(some 52604106),(some 102619159),(some 144694322)],[none,none,none,none,(some 43484800),(some 94679269),(some 144694322)],[none,none,none,none,(some 31920960),(some 93499853),(some 144694322)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at64 : Bank := eval% replay 56 at56 caps64
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge64 : replay 56 at56 caps64=at64 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law64 : Sound 64 at64 := by
  have exactEdge := replay_good caps64 56 at56 law56
  rw [edge64] at exactEdge
  exact exactEdge

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 57159826),(some 117569523)],[none,none,none,none,none,(some 55755008),(some 117569523)],[none,none,none,none,none,(some 52872011),(some 117569523)],[none,none,none,none,none,(some 48359889),(some 117569523)],[none,none,none,none,none,(some 41981495),(some 117569523)],[none,none,none,none,none,(some 41191835),(some 117569523)]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def at70 : Bank := eval% replay 64 at64 caps70
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge70 : replay 64 at64 caps70=at70 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem law70 : Sound 70 at70 := by
  have exactEdge := replay_good caps70 64 at64 law64
  rw [edge70] at exactEdge
  exact exactEdge
end FourthExchange.CompactCentral

namespace OMA.FourthBoundary

open Finset

abbrev w (p : ℕ) := p ^ 4 / 240

def Hits (P : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, w p) = q

/-- A row stores the attainable sums from `origin` onwards, one bit per quotient. -/
structure Row where
  origin : ℕ
  bits : ℕ
deriving Repr

def mask (len : ℕ) : ℕ := (1 <<< len) - 1

private theorem bit_mask (len i : ℕ) : (mask len).testBit i = decide (i < len) := by
  simpa [mask, Nat.shiftLeft_eq] using (Nat.testBit_two_pow_sub_one len i)

def cut (v len : ℕ) : ℕ := v &&& mask len

private theorem bit_cut {v len i : ℕ} (h : (cut v len).testBit i = true) :
    v.testBit i = true ∧ i < len := by
  simpa [cut, Nat.testBit_and, bit_mask] using h

/-- Align a row shifted by an additional weight with a new finite output window. -/
def align (src : Row) (delta dst len : ℕ) : ℕ :=
  let a := src.origin + delta
  if dst ≤ a then
    let d := a - dst
    if len ≤ d then 0
    else (cut src.bits (len-d)) <<< d
  else cut (src.bits >>> (dst-a)) len

theorem bit_align {r : Row} {delta dst len i : ℕ}
    (h : (align r delta dst len).testBit i = true) :
    ∃ j, r.bits.testBit j = true ∧ dst+i = r.origin+delta+j := by
  unfold align at h
  dsimp only at h
  split at h
  next H =>
    split at h
    · simp at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle := of_decide_eq_true h.1
      exact ⟨_,(bit_cut h.2).1,by omega⟩
  next H =>
    obtain ⟨hb,_⟩ := bit_cut h
    rw [Nat.testBit_shiftRight] at hb
    exact ⟨_,hb,by omega⟩

def Good (P : Finset ℕ) (k : ℕ) (r : Row) : Prop :=
  ∀ i, r.bits.testBit i = true → Hits P k (r.origin+i)

private theorem hits_weaken {P Q : Finset ℕ} {k q : ℕ} (h : Hits P k q) (sub : P ⊆ Q) :
    Hits Q k q := by
  obtain ⟨s,hs,hk,hq⟩ := h
  exact ⟨s,hs.trans sub,hk,hq⟩

private theorem hits_add {P : Finset ℕ} {k q p : ℕ} (h : Hits P k q) (fresh : p ∉ P) :
    Hits (insert p P) (k+1) (w p+q) := by
  obtain ⟨s,hs,hk,hq⟩ := h
  have hn : p ∉ s := fun hp => fresh (hs hp)
  refine ⟨insert p s,insert_subset_insert p hs,?_,?_⟩
  · rw [card_insert_of_notMem hn,hk]
  · rw [sum_insert hn,hq]

def zeroRow : Row := ⟨0,0⟩
def unitRow : Row := ⟨0,1⟩

private theorem good_zero (P : Finset ℕ) (k : ℕ) (o : ℕ) : Good P k ⟨o,0⟩ := by
  intro i h
  simp at h

private theorem good_unit : Good ∅ 0 unitRow := by
  intro i h
  have hi : i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  subst i
  exact ⟨∅,by simp,by simp,by simp [unitRow]⟩

def merge (p k o len : ℕ) (old : ℕ → Row) : Row :=
  if len = 0 then ⟨o,0⟩ else
  ⟨o,align (old k) 0 o len |||
    (match k with | 0 => 0 | j+1 => align (old j) (w p) o len)⟩

private theorem good_merge (p k o len : ℕ) {P : Finset ℕ} (fresh : p ∉ P)
    (old : ℕ → Row) (good : ∀ j, Good P j (old j)) : Good (insert p P) k (merge p k o len old) := by
  by_cases z : len=0
  · simpa [merge,z] using good_zero (insert p P) k o
  intro i hi
  simp only [merge,z,if_false,Nat.testBit_or,Bool.or_eq_true] at hi
  simp only [merge,z,if_false]
  rcases hi with h|h
  · obtain ⟨j,hj,eq⟩:=bit_align h
    simp only [Nat.add_zero] at eq
    rw [eq]
    exact hits_weaken (good k j hj) (subset_insert p P)
  · cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨j,hj,eq⟩:=bit_align h
      have hx:=hits_add (good k j hj) fresh
      rw [eq]
      convert hx using 1 <;> omega

/-- Each prime is new at its step. Empty windows skip states outside the prescribed band. -/
def table (window : ℕ → ℕ → ℕ × ℕ) : List ℕ → ℕ → Row
  | [], k => if k=0 then unitRow else zeroRow
  | p::ps, k => let bounds:=window (ps.length+1) k
                merge p k bounds.1 bounds.2 (table window ps)

theorem good_table (window : ℕ → ℕ → ℕ × ℕ) (ps : List ℕ) (nodup : ps.Nodup) :
    ∀ k, Good ps.toFinset k (table window ps k) := by
  induction ps with
  | nil =>
    intro k
    by_cases h:k=0
    · simpa [table,h] using good_unit
    · simpa [table,h,zeroRow] using good_zero ∅ k 0
  | cons p l ih =>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nodup
    intro k
    let bd:=window (l.length+1) k
    simpa only [table,List.toFinset_cons] using
      good_merge p k bd.1 bd.2 (P:=l.toFinset) (by simpa) (table window l) (ih no)

theorem full_row {P k r} (good : Good P k r) {len : ℕ} (eq : r.bits = mask len)
    {q : ℕ} (lo : r.origin ≤ q) (hi : q < r.origin+len) : Hits P k q := by
  have hbit : r.bits.testBit (q-r.origin) = true := by rw [eq,bit_mask]; simp; omega
  simpa only [Nat.add_sub_of_le lo] using good _ hbit

end OMA.FourthBoundary

namespace FourthExchange.Mixed
open Finset FourthQuotientCount
open FourthQuotientCount.DAG.Audit.Data
open FourthQuotientCount.DAG.Cells
open OMA.FourthBoundary (Row align mask bit_align)

def row54 (k : ℕ) :=
  if k≤6 then lookup FourthExchange.CompactCentral.at54 k else 0
theorem row54_good (k : ℕ) : CellOK weight 54 k (row54 k) := by
  by_cases small : k≤6
  · rw [row54,if_pos small]
    exact FourthExchange.CompactCentral.law54 k small
  · rw [row54,if_neg small]
    exact cell_empty weight 54 k
def row64 (k : ℕ) :=
  if k≤6 then lookup FourthExchange.CompactCentral.at64 k else 0
theorem row64_good (k : ℕ) : CellOK weight 64 k (row64 k) := by
  by_cases small : k≤6
  · rw [row64,if_pos small]
    exact FourthExchange.CompactCentral.law64 k small
  · rw [row64,if_neg small]
    exact cell_empty weight 64 k
def row70 (k : ℕ) :=
  if k≤6 then lookup FourthExchange.CompactCentral.at70 k else 0
theorem row70_good (k : ℕ) : CellOK weight 70 k (row70 k) := by
  by_cases small : k≤6
  · rw [row70,if_pos small]
    exact FourthExchange.CompactCentral.law70 k small
  · rw [row70,if_neg small]
    exact cell_empty weight 70 k
def core (n k : ℕ) := if n=54 then row54 k else if n=64 then row64 k else if n=70 then row70 k else 0
theorem core_good (n k : ℕ) : CellOK weight n k (core n k) := by
  by_cases eq54 : n=54
  · subst n; exact row54_good k
  by_cases eq64 : n=64
  · subst n; exact row64_good k
  by_cases eq70 : n=70
  · subst n; exact row70_good k
  rw [core,if_neg eq54,if_neg eq64,if_neg eq70]
  exact cell_empty weight n k
abbrev Record := ℕ × ℕ × List ℕ
def addWeight (r : Record) := (r.2.2.map weight).sum
def valid (K : ℕ) (r : Record) :=
  decide (r.2.2.Nodup ∧ r.2.2.length+r.2.1=K ∧ r.1 ≤ 132) &&
    r.2.2.all (fun i => decide (r.1 ≤ i ∧ i < 132))

theorem extend {K q : ℕ} {r : Record} (ok : valid K r=true)
    (hit : (core r.1 r.2.1).testBit q=true) : Reach weight (range 132) K (q+addWeight r) := by
  obtain ⟨data,bounds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨distinct,size,prefixLim⟩ := of_decide_eq_true data
  have between (p : ℕ) (h : p ∈ r.2.2.toFinset) : r.1≤p ∧ p<132 :=
    of_decide_eq_true (List.all_eq_true.mp bounds p (List.mem_toFinset.mp h))
  obtain ⟨s,sub,count,eq⟩ := core_good r.1 r.2.1 q hit
  have dis : Disjoint s r.2.2.toFinset := disjoint_left.mpr fun p hp hm => by
    have lo := (between p hm).1
    have hi := mem_range.mp (sub hp)
    omega
  refine ⟨s ∪ r.2.2.toFinset,?_,?_,?_⟩
  · apply union_subset
    · exact sub.trans (range_mono prefixLim)
    · exact fun p hp => mem_range.mpr (between p hp).2
  · rw [card_union_of_disjoint dis,count,List.toFinset_card_of_nodup distinct]
    omega
  · rw [sum_union dis,eq,List.sum_toFinset weight distinct]
    rfl

def bits (o len : ℕ) : List Record → ℕ
  | [] => 0
  | r::rs => align ⟨0,core r.1 r.2.1⟩ (addWeight r) o len ||| bits o len rs

theorem bit_good {K o len i : ℕ} (rs : List Record) (ok : ∀ r ∈ rs, valid K r=true)
    (hit : (bits o len rs).testBit i=true) : Reach weight (range 132) K (o+i) := by
  induction rs with
  | nil => simp [bits] at hit
  | cons r rs ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with first | rest
    · obtain ⟨j,hj,same⟩ := bit_align first
      have h := extend (ok r List.mem_cons_self) hj
      change o+i=0+addWeight r+j at same
      rw [show o+i=j+addWeight r by omega]
      exact h
    · exact ih (fun t ht => ok t (List.mem_cons_of_mem r ht)) rest

theorem full (K o len : ℕ) (rs : List Record) (ok : rs.all (valid K)=true)
    (coverage : bits o len rs=mask len) (q : ℕ) (lo : o≤q) (hi : q<o+len) :
    Reach weight (range 132) K q := by
  have inside : q-o<len := by omega
  have hit : (bits o len rs).testBit (q-o)=true := by
    rw [coverage]
    simpa [mask,Nat.shiftLeft_eq] using (Nat.testBit_two_pow_sub_one len (q-o)).trans (decide_eq_true inside)
  have h := bit_good rs (List.all_eq_true.mp ok) hit
  rwa [show o+(q-o)=q by omega] at h
structure Piece (K o : ℕ) where
  value : ℕ
  sound : ∀ i, value.testBit i=true → Reach weight (range 132) K (o+i)

def makePiece (K o len : ℕ) (rs : List Record) (checked : rs.all (valid K)=true)
    (value : ℕ) (verified : value=bits o len rs) : Piece K o :=
  ⟨value,fun i h => bit_good rs (List.all_eq_true.mp checked) (verified ▸ h)⟩

def joined {K o : ℕ} : List (Piece K o) → ℕ
  | [] => 0
  | p::ps => p.value ||| joined ps

theorem joined_good {K o i : ℕ} (ps : List (Piece K o)) (hit : (joined ps).testBit i=true) :
    Reach weight (range 132) K (o+i) := by
  induction ps with
  | nil => simp [joined] at hit
  | cons p rest ih =>
    rw [joined,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (p.sound i) ih

theorem finish (K o len : ℕ) (ps : List (Piece K o)) (coverage : joined ps=mask len)
    (q : ℕ) (lo : o ≤ q) (hi : q < o+len) : Reach weight (range 132) K q := by
  have inside : q-o < len := by omega
  have hit : (joined ps).testBit (q-o)=true := by
    rw [coverage]
    simpa [mask,Nat.shiftLeft_eq] using (Nat.testBit_two_pow_sub_one len (q-o)).trans (decide_eq_true inside)
  have h := joined_good ps hit
  rwa [show o+(q-o)=q by omega] at h

end FourthExchange.Mixed

namespace Tail88
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
open FourthExchange.Mixed
open OMA.FourthBoundary (align mask)

private def kinds : Array (ℕ × ℕ) :=
  #[(54,2),(54,3),(54,4),(64,4),(64,5),(64,6),(70,5),(70,6)]

private def readIndices : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => (x &&& 127) :: readIndices n (x >>> 7)

private def records : ℕ → ℕ → List Record
  | 0, _ => []
  | n+1, x =>
    let code := kinds[x &&& 15]?.getD (0,0)
    let len := 7-code.2
    (code.1,code.2,(readIndices len (x >>> 4)).map (fun i => code.1+i)) :: records n (x >>> (4+7*len))

private def accumulate (o len : ℕ) : List Record → ℕ → ℕ
  | [], acc => acc
  | r::rs, acc => FourthPaged.forceNat
      (acc ||| align ⟨0,core r.1 r.2.1⟩ (addWeight r) o len) (accumulate o len rs)

private theorem accumulate_append (o len : ℕ) (xs ys : List Record) (acc : ℕ) :
    accumulate o len (xs ++ ys) acc =
      accumulate o len ys (accumulate o len xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, accumulate, FourthPaged.forceNat_eq]
    exact ih _

private theorem accumulated (o len : ℕ) (rs : List Record) (acc : ℕ) :
    accumulate o len rs acc = acc ||| bits o len rs := by
  induction rs generalizing acc with
  | nil => simp [accumulate,bits]
  | cons r rs ih =>
    rw [accumulate,FourthPaged.forceNat_eq,ih,bits]
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_lor,Bool.or_assoc]

private theorem certificate (o len n packed : ℕ)
    (validRows : (records n packed).all (valid 7) = true)
    (covered : accumulate o len (records n packed) 0 = mask len)
    (q : ℕ) (lo : o ≤ q) (hi : q < o+len) : Reach weight (range 132) 7 q := by
  rw [accumulated] at covered
  exact full 7 o len (records n packed) validRows (by simpa using covered) q lo hi

private theorem public_of_index (q : ℕ) (hi : q < 1417710524)
    (h : Reach weight (range 132) 7 q) : OMA.S_oeis_a121571.Rep (240*q+88) := by
  change FourthRep.BRep (240*q+88)
  have le : 240*q+88 ≤ FourthRep.B := by
    change 240*q+88≤340250525752
    omega
  have quotient_bound : q≤FourthRep.B/240 := by
    change q≤1417710523
    omega
  exact (FourthRep.rep_iff le).mpr
    ⟨81,by decide,7,by decide,q,quotient_bound,by omega,(Index88.index_iff 7 q).mpr h⟩
private def input156 : ℕ := 0x1891738126a153710c8593613a9d43611e69a3511ca57b413a896b410ea9733114ad633128a17b211ea17b21449553213e997b0136ad62f1348e190e55088da98244973f230b5f1264ef88cae7a491739242c9c12a5ecc800a7c6104be30625f18410f8c0887c60c33e30815f1831cf4c00e7a6145bd3025de1832af0c50f786247bc30669d98432ecc61776628bbb31a55d98c28ecc792766408bb3007dd18938e8c31c74628dba3126dd18d32e8c5197463cc3a3225dd1902ee8c91674644b3a30281c98b3ee4c61e7262cf3931479c99038e4c69c72648db930689c18044e0c421706190b831681c18a40e0c42070640f3831e79c1933ae0cb1c70658db832a6dc18048dcc0a36e61913730889b98c42dcc7206e64cfb73247db99936dcc2a56c60d2b630495b18448d8c1246c6251b63108db18646d8c5a26c62913631e85b18e42d8ca1f6c65cf3632c79b1953cd8cd1c6c664e363346db19936d8c1286a60143530c9da9844ed4c1a76a6093b531299a98e4ad4c6256a62d2b531891a99344d4c8a26a6510b532e81a99c3ed4cd9f6a670f35306a1a18150d0c028686213b43069da18c4cd0c5266863d2b431a95a18c4ad0c8246863d1b432889a19344d0c9226865d0b432c85a19c3ed0ce1e6866cf34308a9998354ccc12a66605533300a9998552ccc1a9666014b3312a1998750ccc5a76663d33331c9999934accc925666412b331e95999348ccc9246664523332a8d999446cccba26665513333285999b40cccd2066674fb333a79998058c8c2ab6460d5b2304ad918156c8c02b64625532310a9918754c8c32a64615532314a5918852c8c32964631432314a191904ec8c7a7646353b23269991924cc8cba5646592b232a95919748c8cb246465523232891919846c8cd226466513233089919b42c8cd216467503233881919e3ec8c02d6260d631304b1898058c4c42b6261d5b130cad898556c4c22b6262d531314a9898c52c4c5a9626294b131ea1898e50c4c628626493b13229d89904ec4c7a76265933132a9989964ac4cc246265d2313328d899846c4cd226266513133a85899c42c4cea062601730306b581825ac0c0ad606016b030cb1818558c0c1ac60609630302b1818a56c0c4ab606215b030ead818656c0c2ab6062d530314a9818e52c0c6a9606314b0316a5818a52c0c8a86064143031ea1818e50c0c6a86064d3b03229d81904ec0cba66065933032a9981944cc0cc256065d2b033091819a46c0cca36067113033689819a44c0cfa060679030312b979885cbcc3ae5e61972f30ab9798b5abcc52d5e6256af310b579875abcc62c5e62d62f314b1798958bcc82b5e63d5af31cad798d56bcc92a5e64552f320a9798f54bcc9a95e6494af322a5799052bccba85e65942f32aa1799450bcc9a85e65d3af32c9d799a4cbccca65e6712af33695799c48bccda45e6751af3388d799f44bccf225e6456ae320b5718e5ab8c6ad5c64d62e324b1719158b8c82c5c6595ae32aad719456b8c9ab5c65d52e32ca9719554b8cc295c65d4ae334a1719950b8cc285c66d3ae3349d719d4cb8cfa55c6792ae33e91719e48b8d0225c64d62d324b1699158b4cbab5a6595ad32aad699456b4cc2a5a65d52d330a5699a50b4cca85a6713ad3369d699e4cb4cea65a6792ad33e91699e48b4d0225a6615ac32ead619656b0cd2a5866552c330a9619a52b0cca9586614ac338a1619b50b0cd28586753ac3389d619f4cb0cf26586811ac3428961a044b0cdaa5666952b332a9599c52accda95667542b338a1599f4eaccf27566812ab3409159a146accea9546714aa33ea1519e50a8cfa7546793aa3409951a14aa8d0255468522a3448d519f50a4cf28526853293409949a14aa4d124526852293448d49a04ea0d0a6506892a83469141a248a0d1264e6912a73469539a3489cc43f40efd033f40afd023f406fd013f402fd003f41cf906be418f905be414f904be410f903be40cf909bd424f508bd420f507bd41cf506bd430f10bbc42cf10abc428f109bc43aed0e3b436ed0d3b432ed0fba43ce90eba442e51039446e1113844cdd12b7448dd11b744cd912b6448d914b5450d513b5454d114b4450d115b3454cd14b345ac91632456c9173145ac5163145cc116b0458c11fa8474c0dd30274c05d30074c21cb0772c19cb0572c11cb0372c35c30c70c2dc30a70c25c30870c45bb106ec3dbb0e6ec55b3146cc4db3196ac61ab1a68c759b1c66c81931f64c79932162c818b2260c8583255ec917b265cc9573285ac9d6b265aca1632758ca55b2954cf1ddbba7

private def chunk0_b156 : List Record := records 48 0x274c05d30074c21cb0772c19cb0572c11cb0372c35c30c70c2dc30a70c25c30870c45bb106ec3dbb0e6ec55b3146cc4db3196ac61ab1a68c759b1c66c81931f64c79932162c818b2260c8583255ec917b265cc9573285ac9d6b265aca1632758ca55b2954cf1ddbba7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b156 : chunk0_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk0_b156 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b156 : accumulate 1370617718 4194304 chunk0_b156 0 = state0_b156 := by
  decide +kernel

private def chunk1_b156 : List Record := records 48 0x39ea0d7a861e21778859e21578851e21378875da1c7686dda1a76865da1f74879d21d74885ca207288dc22270899ba256e891ba236e899b2256c891b2296a8a1aa276a8a9a229688a1a22b668a99a29668b5922c648ad922e628b58a2c628b9822d608b1823f508e981ba6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b156 : chunk1_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk1_b156 state0_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b156 : accumulate 1370617718 4194304 chunk1_b156 state0_b156 = state1_b156 := by
  decide +kernel

private def chunk2_b156 : List Record := records 48 0x1e50a8cfa7546793aa3409951a14aa8d0255468522a3448d519f50a4cf28526853293409949a14aa4d124526852293448d49a04ea0d0a6506892a83469141a248a0d1264e6912a73469539a3489cc43f40efd033f40afd023f406fd013f402fd003f41cf906be418f905be414f904be410f903be40cf909bd424f508bd420f507bd4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b156 : chunk2_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk2_b156 state1_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b156 : accumulate 1370617718 4194304 chunk2_b156 state1_b156 = state2_b156 := by
  decide +kernel

private def chunk3_b156 : List Record := records 48 0x28ad699854b4cbaa5a6614ad334a1699950b4ce275a66d3ad33c99699d4cb4cf255a67d22d33c9169a044b4cc2b5865d5ac32cad619a54b0ccaa5866152c334a5619952b0cc295867142c336a1619a50b0cea7586713ac33e99619e4cb0d0235868512c34089619b54accd2a5666552b338a5599b52accea85667142b33e9d599e4eacd0255668122b3428d599d52a8ce295467d42a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b156 : chunk3_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk3_b156 state2_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b156 : accumulate 1370617718 4194304 chunk3_b156 state2_b156 = state3_b156 := by
  decide +kernel

private def chunk4_b156 : List Record := records 48 0x28a1799350bccba75e6593af3349979994cbcce255e66d2af33891799b48bccea35e6711af33e89799e44bcc8ad5c6416ae31cb5718d5ab8c9ac5c64962e322b1719058b8cb2b5c6555ae328ad719356b8cbaa5c65952e32aa9719852b8cba95c66942e332a1719850b8cda75c6693ae33a99719f4ab8cf255c67d22e33c9171a044b8c9ac5a64962d322b1699756b4cb2b5a6555ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b156 : chunk4_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk4_b156 state3_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b156 : accumulate 1370617718 4194304 chunk4_b156 state3_b156 = state4_b156 := by
  decide +kernel

private def chunk5_b156 : List Record := records 48 0x1ca1818d50c0c9a7606453b03209d81974cc0cb26606553303289981984ac0cba5606612303348d819946c0ce226066d13033489819f40c0cf206062572f310b979875cbcc32e5e61572f316b5798a5abcc4ad5e6216af30eb5798c58bcc5ac5e62962f312b1799056bcc7ab5e6395af31aad799254bcc8aa5e64152f31ea9799352bcc9295e6454af320a5799750bccb285e65542f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b156 : chunk5_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk5_b156 state4_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b156 : accumulate 1370617718 4194304 chunk5_b156 state4_b156 = state5_b156 := by
  decide +kernel

private def chunk6_b156 : List Record := records 48 0x18a5898b52c4c5296263d43131ca1898c50c4c927626453b13209d898f4ec4cb266265533132c95899848c4cba4626651b13308d899a44c4cca2626750b133885899d40c4c02e6060d6b0304b581815ac0c02d6061963030ab1818358c0c12c60605630314ad818956c0c42b6061d5b030cad818556c0c5aa6062953031ca5818d52c0c6296062d4b0314a5819150c0c8286063d4303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b156 : chunk6_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk6_b156 state5_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b156 : accumulate 1370617718 4194304 chunk6_b156 state5_b156 = state6_b156 := by
  decide +kernel

private def chunk7_b156 : List Record := records 48 0xb1918556c8c1ab646095b2302ad918056c8c4aa6462153230ea9918654c8c2aa646294b2310a5918652c8c628646294323209d918f4ec8c6a76464d3323249991974ac8cb25646552b232e91919648c8caa4646512323308d919a44c8cca26466113233685919a42c8cea06467103233c7d91805ac4c1ac62609631300b1898856c4c3ab626195b130aad898456c4c5aa626295313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b156 : chunk7_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk7_b156 state6_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b156 : accumulate 1370617718 4194304 chunk7_b156 state6_b156 = state7_b156 := by
  decide +kernel

private def chunk8_b156 : List Record := records 48 0x2a1a18050d0c4276860d3b431899a18a4cd0c7a5686352b431895a19048d0c7a36865113432689a19244d0cba1686590b43387da19c3cd0cd9e68611533306a9998254ccc0aa6660153330aa5998352ccc0296662543330ea1998b4eccc7a6666393333269599924accc8256663d2b332691999248ccc8a4666551b33288d999744cccaa2666650b333681999a40ccce9f66674f333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b156 : chunk8_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk8_b156 state7_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b156 : accumulate 1370617718 4194304 chunk8_b156 state7_b156 = state8_b156 := by
  decide +kernel

private def chunk9_b156 : List Record := records 48 0x91b98146dcc3226e61113731885b98e40dcc99f6e648fb73326db9854ad8c1a56c6092b630891b18248d8c4a36c6211b630c8db18b44d8c5226c63d0b631c85b1943ed8cb9e6c658f3632a79b19a38d8cc9c6c668db63326db18250d4c0286a6193b53089da9834ed4c1276a62533531c95a98c4ad4c5a56a63123532689a99144d4ca216a65d0353387da99b3ed4ce1e6a60d4343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b156 : chunk9_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk9_b156 state8_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b156 : accumulate 1370617718 4194304 chunk9_b156 state8_b156 = state9_b156 := by
  decide +kernel

private def chunk10_b156 : List Record := records 48 0x639e9801cf4c28b7a604bbc30655e18a1ef0c48f7860cd3b30865d98c2eecc51776634abb31851d98f24ecc81176600fba31271d18638e8c51b74624dba31a65d18a32e8c79874644bba3205dd1922ce8c896746050393167dc98c3ce4c59e72628f3932071c98d38e4c91b7260d13830089c18842e0c3217062d03831481c18840e0c81e7063cf3832675c19638e0cb1b70654db83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b156 : chunk10_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk10_b156 state9_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b156 : accumulate 1370617718 4194304 chunk10_b156 state9_b156 = state10_b156 := by
  decide +kernel

private def chunk11_b156 : List Record := records 31 0x3122e7024d42a6e2190b26c2753a86c23cd346a2394af6827512d6821d52e662295ac6625142f6423d42f642892aa6427d32f6026d5ac5e2691c321caa111b5304892e7e4616be24c9df1195cf4922e72485938254bd990014f8c2097c60c4be30821f18110f8c1867c6102be3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b156 : chunk11_b156.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b156 : ℕ := eval% accumulate 1370617718 4194304 chunk11_b156 state10_b156

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b156 : accumulate 1370617718 4194304 chunk11_b156 state10_b156 = state11_b156 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b156 :
    records 559 input156 = chunk0_b156 ++ (chunk1_b156 ++ (chunk2_b156 ++ (chunk3_b156 ++ (chunk4_b156 ++ (chunk5_b156 ++ (chunk6_b156 ++ (chunk7_b156 ++ (chunk8_b156 ++ (chunk9_b156 ++ (chunk10_b156 ++ (chunk11_b156))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid156 : (records 559 input156).all (valid 7) = true := by
  rw [partition_b156]
  simp only [List.all_append, valid0_b156, valid1_b156, valid2_b156, valid3_b156, valid4_b156, valid5_b156, valid6_b156, valid7_b156, valid8_b156, valid9_b156, valid10_b156, valid11_b156, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b156 : state11_b156 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered156 :
    accumulate 1370617718 4194304 (records 559 input156) 0 = mask 4194304 := by
  calc
    accumulate 1370617718 4194304 (records 559 input156) 0 = state11_b156 := by
      rw [partition_b156, accumulate_append, edge0_b156, accumulate_append, edge1_b156, accumulate_append, edge2_b156, accumulate_append, edge3_b156, accumulate_append, edge4_b156, accumulate_append, edge5_b156, accumulate_append, edge6_b156, accumulate_append, edge7_b156, accumulate_append, edge8_b156, accumulate_append, edge9_b156, accumulate_append, edge10_b156, edge11_b156]
    _ = mask 4194304 := lastMask_b156

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage156 (q : ℕ) (lo : 1370617718 ≤ q) (hi : q < 1374812022) :
    Reach weight (range 132) 7 q :=
  certificate 1370617718 4194304 559 input156 witnessValid156 witnessCovered156 q lo hi

private def input157 : ℕ := 0x1450ada89242c9a09c52a9a09848c1988558bd888e54b988a052b180955efc8a2e7e47953f238b1f10f66f080837e60053e30425f18610f8c00e7a6285bd30c49e18622f0c490786306bc3066dd98134ecc29976608cbb30e61d98f26ecc79276600fba30479d1813ce8c19d74624e3a3146dd18836e8c71974634cba31c61d1932ce8c91674644b3a32655d18340e4c51f72620fb931479c9893ce4c81d7263ceb932271c98f38e4c91b72650c3930489c18044e0c4a1706210b831281c18f3ee0ca9d70650eb832e71c19538e0cb9b70660d3830c8db98944dcc6216e63903732a7db9933edccc1d6e65ceb733271b99836dcc2a56c6112b630e91b18648d8c2a46c6112363108db18746d8c5a26c62913632085b18d42d8cb9f6c650fb632e79b1963cd8cd1d6c664eb633075b19a36d8c1286a60143530c9da9844ed4c1a76a6093b53029da98c4cd4c5a66a62933531299a98e4ad4c6a56a63d23531c91a99046d4c7a36a64d13532289a99742d4ca216a6610353347da99b3cd4c2a8686094343129da1854ed0c626686412b431c95a19148d0c9a3686451b43208da18f46d0ca226864d13432e85a19642d0ce9f68670fb43367da19c3cd0c2aa66611533304a9998154ccc3296660d4b3304a5998152ccc52866625433310a1998650ccc6276662d3b33149d998e4cccc9a5666492b332891999348cccaa3666511b332e89999644cccd21666610b333681999a40cccf1f66674fb3300b1918656c8c1ab646095b2314a9918854c8c3aa64619532316a5918952c8c3a96463943231aa1918b50c8c8276463d3b231a9d91924cc8cba5646592b232e91919648c8caa4646512323308d919a44c8cca2646710b233685919c40c8c02e626096b1302b589805ac4c2ac6260d631304b1898158c4c4ab626215b130ead898556c4c62a6262d531314a9898954c4c6296262d4b1314a5899050c4c7a86263943131aa189934ec4c927626453b13209d898f4ec4cba66265933132a9989984ac4cba5626612313348d899946c4cc236266d13133489899c42c4cf2062675031302b981805cc0c22d6060d6b0304b581815ac0c02d6061963030ab1818358c0c12c60605630316ad818a56c0c4ab6061d5b031ca9818b54c0c52a606394b0318a5819050c0c7a8606394303269d81914ec0cba66065933032a9981984ac0cca4606612303348d819946c0ce226066d13033a85819f40c0c52e5e62572f310b979855cbcc5ad5e6296af312b579885abcc3ad5e63562f318b1798b58bcc52c5e6415af31ead798e56bcc6ab5e64d52f324a9799154bcc82a5e63d52f326a5799750bccb285e65542f328a179984ebccba75e6712af33695799d48bcce245e66d22f33a8d799f44bccf225e6496ae322b571905ab8c7ad5c64d62e324b1719756b8cb2b5c6555ae330a9719754b8cc295c66942e332a1719c4eb8cda75c6693ae33a99719f4ab8cf255c67d22e33c9171a044b8ca2c5a64d62d324b1699756b4cb2b5a6555ad328ad699854b4cca95a6614ad336a1699a50b4cca85a6753ad3389d699b4eb4cfa65a67932d33e95699e4ab4cfa45a68512d34089699856b0cbab5866952c332a9619854b0cd29586654ac338a1619b50b0cea7586713ac33e99619e4cb0d0235868512c338a9599b54accd2a566714ab336a5599d50acce285667d3ab33c9d59a04aacd0a45668122b3428d599d52a8cfa85467942a33e9d51a14ca8d026546852aa3429151a246a8cf28526853293409949a14aa4d124526891a93409d41a24ca0d0a65068d2a83449541a348a0d1245068d3273449939a44a9cd1a54e68d227312fd043f40efd033f40afd023f406fd013f402fd003f41cf906be418f905be414f904be410f903be426f5093d422f5083d41ef5073d41af50c3c42ef10b3c42af10a3c43aed0e3b436ed0d3b432ed0fba43ce90eba442e51039446e1113844cdd12b7448dd11b744cd912b6448d91535452d5143544ed51534452d11434456cd1533452cd173245ac91632456c9173145ac5163145cc116b0458c11fa8574c11d30374c09d30174c01d30872c1dcb0672c15cb0472c0dcb0d70c31c30b70c29c30970c45bb106ec3dbb0e6ec55b3146cc4db3196ac61ab1a68c759b1c66c81931f64c79932162c89832160c957b245ec9973255cca16b275ac996b2858ca55b2954cf1ddbba7

private def chunk0_b157 : List Record := records 48 0x574c11d30374c09d30174c01d30872c1dcb0672c15cb0472c0dcb0d70c31c30b70c29c30970c45bb106ec3dbb0e6ec55b3146cc4db3196ac61ab1a68c759b1c66c81931f64c79932162c89832160c957b245ec9973255cca16b275ac996b2858ca55b2954cf1ddbba7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b157 : chunk0_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk0_b157 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b157 : accumulate 1374812022 4194304 chunk0_b157 0 = state0_b157 := by
  decide +kernel

private def chunk1_b157 : List Record := records 48 0x3dea0e7a835ea187885de21678855e21478875da1c7686dda1a76865da1f74879d21d74885ca207288dc22270899ba256e891ba236e899b2256c891b22a6a8a5aa286a89daa2a688a5a228688ad9a2a668a59a2e648b5922c648ad922e628b58a2c628b9822d608b1823f5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b157 : chunk1_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk1_b157 state0_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b157 : accumulate 1374812022 4194304 chunk1_b157 state0_b157 = state1_b157 := by
  decide +kernel

private def chunk2_b157 : List Record := records 48 0xfa85467942a33e9d51a14ca8d026546852aa3429151a246a8cf28526853293409949a14aa4d124526891a93409d41a24ca0d0a65068d2a83449541a348a0d1245068d3273449939a44a9cd1a54e68d227312fd043f40efd033f40afd023f406fd013f402fd003f41cf906be418f905be414f904be410f903be426f5093d422f5083d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b157 : chunk2_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk2_b157 state1_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b157 : accumulate 1374812022 4194304 chunk2_b157 state1_b157 = state2_b157 := by
  decide +kernel

private def chunk3_b157 : List Record := records 48 0x2cad699556b4ca2b5a66152d332a5699852b4cda85a66942d332a1699d4eb4ce275a66d3ad33e99699e4cb4cfa55a6792ad33e9169a144b4d0225a6615ac32ead619a54b0ccaa5866152c334a5619952b0ce285866d42c33a9d619c4eb0cfa65867932c3408d61a144b0ce2a5666d52b334a9599c52accda95667542b338a1599f4eaccf27566812ab3429159a048acd0a3566754aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b157 : chunk3_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk3_b157 state2_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b157 : accumulate 1374812022 4194304 chunk3_b157 state2_b157 = state3_b157 := by
  decide +kernel

private def chunk4_b157 : List Record := records 48 0x1aad799354bcc92a5e64552f320a9798f54bcc9a95e65d42f32ca1799550bcca285e6613af32e9d799c4abccda55e67522f33891799b48bccea35e67d12f33c8979925ab8c8ad5c6416ae31eb5719358b8c92c5c65d5ae32cad719556b8cc2a5c65d52e330a5719a50b8cca85c6713ae3369d719a4eb8cea65c67d2ae33c95719f48b8cf245c68112e328b1699358b4c92c5a65d5ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b157 : chunk4_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk4_b157 state3_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b157 : accumulate 1374812022 4194304 chunk4_b157 state3_b157 = state4_b157 := by
  decide +kernel

private def chunk5_b157 : List Record := records 48 0xb5818658c0c2ac6060d630304b1818158c0c5ab606295b0312ad818756c0c72a6062d530314a9818e52c0c6296064143031ea1818e50c0c9a7606453b032e9981964cc0caa6606612b033291819848c0cd23606651b033889819b44c0cea16067d030314b979895cbcc42e5e61572f316b5798a5abcc4ad5e6216af30eb5798d58bcc62c5e62d62f314b1799056bcc7ab5e6395af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b157 : chunk5_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk5_b157 state4_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b157 : accumulate 1374812022 4194304 chunk5_b157 state4_b157 = state5_b157 := by
  decide +kernel

private def chunk6_b157 : List Record := records 48 0xb989825ac4c0ad626016b130ab1898358c4c12c62605631312ad898856c4c3ab626155b1318a9898b54c4c52a62625531318a5898b52c4c5296264143131ea1898e50c4c6a86264d3b13249d89914ec4c8276263d3b132e9989964cc4caa6626612b132e95899848c4cd23626651b13308d899b44c4cd22626710b133c81899d40c4c0ae60601730308b581835ac0c12d606056b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b157 : chunk6_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk6_b157 state5_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b157 : accumulate 1374812022 4194304 chunk6_b157 state5_b157 = state6_b157 := by
  decide +kernel

private def chunk7_b157 : List Record := records 48 0x189d998b4eccc527666393333269599924accca246664d23332a8d999446cccba26665913333485999842cccda06666903333c7d999d3eccc02c646195b2306ad918256c8c52a6462153230ea9918654c8c5a9646254b230ea5918e50c8c6a86462d4323209d918f4ec8c6a76464933232e9591964ac8cba46465923232a91919448c8cc236466913233289919c42c8cda1646710323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b157 : chunk7_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk7_b157 state6_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b157 : accumulate 1374812022 4194304 chunk7_b157 state6_b157 = state7_b157 := by
  decide +kernel

private def chunk8_b157 : List Record := records 48 0x1699a98a4cd4c4a66a6392b531a95a98f48d4c7246a6411b531e8da99344d4c8a26a65d0b532885a99840d4cd1f6a66cf3530aa1a18250d0c4a7686153b431899a1904ad0c725686452343268da19146d0c8236863d1b432889a19344d0cba1686590b433a7da19c3ed0cd9f68670f3430aa9998454ccc12a6660553330ca5998352ccc129666054b3314a1998950ccc428666194333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b157 : chunk8_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk8_b157 state7_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b157 : accumulate 1374812022 4194304 chunk8_b157 state7_b157 = state8_b157 := by
  decide +kernel

private def chunk9_b157 : List Record := records 48 0x1285c18842e0c4a07063cfb832a75c1943ae0cb9c70654e3832e6dc19834e0c3236e62513731885b98e40dcca9f6e64cfb733075b9973adccc9c6e660db730a95b1844ad8c3a46c61923630a91b18448d8c4236c61d1b631689b18a44d8c8216c6350b632e7db1943ed8cb9e6c658f3633475b1993ad8cc1d6c668db6304a1a98050d4c3276a6113b53069da9824ed4c0a76a6313353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b157 : chunk9_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk9_b157 state8_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b157 : accumulate 1374812022 4194304 chunk9_b157 state8_b157 = state9_b157 := by
  decide +kernel

private def chunk10_b157 : List Record := records 48 0x28b9f91e54fc8e2c7c43d9bc2020df98014f8c1097c61843e30039e98a16f4c312786188bc31241e18c1af0c19b76604d3b30a65d98232ecc3987663c9bb31e49d9803ee8c11e74604f3a30675d18938e8c51b74620dba31c65d18d32e8c7187464cb3a32459d1912ce8c9957460d0393147dc9883ee4c51e72624f3932075c98f3ae4c89c7263ce393246dc99430e4c122706011383

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b157 : chunk10_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk10_b157 state9_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b157 : accumulate 1374812022 4194304 chunk10_b157 state9_b157 = state10_b157 := by
  decide +kernel

private def chunk11_b157 : List Record := records 8 0x5142b6a2490b2682714aa682612306621562f6223952e622814ac602557bf2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b157 : chunk11_b157.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b157 : ℕ := eval% accumulate 1374812022 4194304 chunk11_b157 state10_b157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b157 : accumulate 1374812022 4194304 chunk11_b157 state10_b157 = state11_b157 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b157 :
    records 536 input157 = chunk0_b157 ++ (chunk1_b157 ++ (chunk2_b157 ++ (chunk3_b157 ++ (chunk4_b157 ++ (chunk5_b157 ++ (chunk6_b157 ++ (chunk7_b157 ++ (chunk8_b157 ++ (chunk9_b157 ++ (chunk10_b157 ++ (chunk11_b157))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid157 : (records 536 input157).all (valid 7) = true := by
  rw [partition_b157]
  simp only [List.all_append, valid0_b157, valid1_b157, valid2_b157, valid3_b157, valid4_b157, valid5_b157, valid6_b157, valid7_b157, valid8_b157, valid9_b157, valid10_b157, valid11_b157, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b157 : state11_b157 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered157 :
    accumulate 1374812022 4194304 (records 536 input157) 0 = mask 4194304 := by
  calc
    accumulate 1374812022 4194304 (records 536 input157) 0 = state11_b157 := by
      rw [partition_b157, accumulate_append, edge0_b157, accumulate_append, edge1_b157, accumulate_append, edge2_b157, accumulate_append, edge3_b157, accumulate_append, edge4_b157, accumulate_append, edge5_b157, accumulate_append, edge6_b157, accumulate_append, edge7_b157, accumulate_append, edge8_b157, accumulate_append, edge9_b157, accumulate_append, edge10_b157, edge11_b157]
    _ = mask 4194304 := lastMask_b157

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage157 (q : ℕ) (lo : 1374812022 ≤ q) (hi : q < 1379006326) :
    Reach weight (range 132) 7 q :=
  certificate 1374812022 4194304 536 input157 witnessValid157 witnessCovered157 q lo hi

private def input158 : ℕ := 0x188b07c20d3af70248eb46a25d3ae6628512e642289c82227a290f5b008cad7c4815be244b1e11d6ae096ae624002bf30411f98118f8c18d7a61863d30855e18228f0c4127861c93c30e45e18038ecc21a7660cd3b30469d98e2cecc7947663c9bb30c75d18e34e8c99674628fb931879c98a3ce4c79d72634eb931e71c99236e4c81b7263cdb932865c99332e4cb18726011b830489c18942e0c4217062503832c75c19438e0cb1b70660d3833065c1814adcc0a46e6012373028db98644dcc6216e63d03731a81b9963edccb9e6e654f3733075b99938dccc1c6e664db730a95b1844ad8c1256c61d23630c91b18348d8c5a36c6251b63108db18746d8c3236c63113631689b18a44d8c7216c65cf3633475b1993ad8cc1d6c66ce3633471b19a36d8c2286a6014353109da9874ed4c3276a6113b53069da9824ed4c5a66a63d2b531c95a99048d4c7a46a6451b53208da98f46d4c9a26a6590b533081a99c3ed4ce9e6a66cf35300a5a18150d0c028686253b431c99a18d4cd0c6266862d33432095a18e4ad0c6a56864523432091a18f48d0c9a3686491b43228da19444d0c9a2686610b432e85a19940d0cc2068674fb43387da19b3ed0c2aa66611533306a9998254ccc02a6661d4b330aa5998452ccc1a9666094b3314a1998950ccc4286661d43331a9d998c4eccc5a76663d3333289599934accc925666452b332a91999448ccc9a46664923332a8d999446cccba26667103333681999a40cccf1f66609632302b1918058c8c3ab646195b230aad918356c8c12b646055b2314a9918954c8c42a6461d53230ca9918b52c8c4a9646214b231ca1918d50c8c628646453b231e9d918e4ec8c6a76465533232e9591964ac8ca256465d23232a91919846c8cd226466513233a85919b42c8cea064601731306b589815ac4c02d6261963130ab1898358c4c12c62605631300b1898a56c4c4ab626215b130ead898656c4c5aa626394b131aa5898c52c4c5a962645431320a1898f50c4c7286264d3b13229d89904ec4cba66265933132a9989944cc4cc25626612313348d899946c4ce226266d13133489899d42c4cfa062679031306b981825cc0c0ae6060173030ab581845ac0c1ad606096b0302b581805ac0c42c6061d63030cb1818558c0c22c6060d630304b1818158c0c5ab606255b0310ad818756c0c72a60635530318a9818b54c0c729606314b0324a1819150c0c828606513b03269d81924ec0c8a76065d33032c9981954cc0cca5606612b033491819948c0cc246066d1b03348d819946c0ce226066d13033a85819e40c0c5ae5e62972f312b979885cbcc3ae5e61972f318b5798b5abcc52d5e6256af310b5798e58bcc6ac5e63162f316b1799156bcc82b5e63d5af31cad798d56bcc9aa5e64952f322a9799452bcc9a95e6494af32ea1799650bccaa85e65142f3309d799b4cbccd265e66532f33895799b4abccea45e67122f33691799d46bccfa25e67912f324b571915ab8c82d5c63d6ae328b1719358b8c92c5c65d5ae32cad719556b8ca2b5c66152e32ea9719952b8cc295c66942e332a1719c4eb8cda75c67932e33a99719f4ab8cf255c67d22e33c9171a044b8caac5a65162d326b1699258b4cbab5a6595ad32aad699954b4cc2a5a6694ad332a5699852b4cda85a66942d332a1699d4eb4ce275a66d3ad33e99699e4cb4cfa55a6792ad33e9169a046b4d0a25a68112d330ad619a54b0ccaa586694ac338a1619b50b0cea75867d32c33c9961a048b0d0a3586811ac34289619c54accdaa5666952b33aa5599c52accda95667542b33e9d599e4eacd0a5566812ab3429159a048acd0a3566754aa33ea1519e50a8d0a65468132a3429551a248a8d0a4546891aa33ea1499e50a4d0a6526813293449549a248a4d123526853a83409d41a24ca0d1a5506892a83469141a248a0d1a64e6893273489539a34a9cc4bf410fd03bf40cfd02bf408fd01bf404fd00bf400fd073e41af9063e416f9053e412f9043e428f509bd424f508bd420f507bd41cf506bd430f10bbc42cf10abc428f10ebb438ed0dbb434ed0fba43ce910b9440e51238446e1113844cdd12b7448dd11b744cd912b6448d91535452d5143544ed51534452d11434458cd15b3454cd14b345cc916b2458c915b245cc516b1458c5173045ac1163047ea15d30474c0dd30274c05d30074c21cb0772c19cb0572c11cb0d70c31c30b70c29c30970c45bb106ec3dbb0e6ec59b3156cc51b3136cc65ab186ac6da31a68c759b1c66c81931f64c79932162c89832160c957b265cc9573285ac9d6b265aca55b2954cf1ddbba7

private def chunk0_b158 : List Record := records 48 0x7ea15d30474c0dd30274c05d30074c21cb0772c19cb0572c11cb0d70c31c30b70c29c30970c45bb106ec3dbb0e6ec59b3156cc51b3136cc65ab186ac6da31a68c759b1c66c81931f64c79932162c89832160c957b265cc9573285ac9d6b265aca55b2954cf1ddbba7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b158 : chunk0_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk0_b158 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b158 : accumulate 1379006326 4194304 chunk0_b158 0 = state0_b158 := by
  decide +kernel

private def chunk1_b158 : List Record := records 48 0x20f507bd41cf506bd430f10bbc42cf10abc428f10ebb438ed0dbb434ed0fba43ce910b9440e51238446e1113844cdd12b7448dd11b744cd912b6448d91535452d5143544ed51534452d11434458cd15b3454cd14b345cc916b2458c915b245cc516b1458c5173045ac116304

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b158 : chunk1_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk1_b158 state0_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b158 : accumulate 1379006326 4194304 chunk1_b158 state0_b158 = state1_b158 := by
  decide +kernel

private def chunk2_b158 : List Record := records 48 0x754aa33ea1519e50a8d0a65468132a3429551a248a8d0a4546891aa33ea1499e50a4d0a6526813293449549a248a4d123526853a83409d41a24ca0d1a5506892a83469141a248a0d1a64e6893273489539a34a9cc4bf410fd03bf40cfd02bf408fd01bf404fd00bf400fd073e41af9063e416f9053e412f9043e428f509bd424f508bd4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b158 : chunk2_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk2_b158 state1_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b158 : accumulate 1379006326 4194304 chunk2_b158 state1_b158 = state2_b158 := by
  decide +kernel

private def chunk3_b158 : List Record := records 48 0x2cad699556b4ccaa5a66152d334a5699952b4cc295a66d42d334a1699950b4cea75a6713ad3369d699f4cb4cf265a67d2ad33c95699f48b4d0235a68512d34089699856b0cd2a5866552c334a5619c50b0cda8586753ac33e99619e4cb0d024586851ac3408d61a144b0ce2a5666d52b334a9599d52acce295666d4ab33aa1599f4eaccf27566852ab3409559a148acd024566851ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b158 : chunk3_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk3_b158 state2_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b158 : accumulate 1379006326 4194304 chunk3_b158 state2_b158 = state3_b158 := by
  decide +kernel

private def chunk4_b158 : List Record := records 48 0x24a5799750bccb285e65542f328a179984ebccda65e66932f33299799c4abccda55e67522f33891799b48bccea35e67d12f33c8979925ab8c8ad5c6416ae31eb5719458b8c9ac5c64962e32ead719656b8caab5c6515ae330a9719754b8cca95c6614ae334a1719950b8ce275c66d3ae33c99719d4cb8cfa55c6792ae33e91719e48b8d0225c65562d328b1699358b4c92c5a65d5ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b158 : chunk4_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk4_b158 state3_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b158 : accumulate 1379006326 4194304 chunk4_b158 state3_b158 = state4_b158 := by
  decide +kernel

private def chunk5_b158 : List Record := records 48 0x18a5819250c0c8a8606414303289d81934ec0c927606453b032e9981964cc0caa6606652b033095819a48c0cca4606612303368d819a46c0cca36067113033689819d42c0cf206062d72f314b979895cbcc42e5e61d72f30cb9798c5abcc5ad5e6296af312b579885abcc72c5e63562f318b1798b58bcc8ab5e6415af31ead798e56bcc6ab5e64d52f324a9799154bcca295e64d4af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b158 : chunk5_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk5_b158 state4_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b158 : accumulate 1379006326 4194304 chunk5_b158 state4_b158 = state5_b158 := by
  decide +kernel

private def chunk6_b158 : List Record := records 48 0x22a1899050c4c7a8626394313269d89914ec4c8276265d33132c9989954cc4ca26626612b133091899a46c4cca36267113133689899a44c4cea16267d03133c8189835cc0c12e60605730300b981855ac0c22d6060d6b0304b581815ac0c02d6062163030eb1818658c0c2ac60611630306b1818258c0c0ac6062d5b0312ad818856c0c3ab6063953031aa9818c54c0c5aa606394b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b158 : chunk6_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk6_b158 state5_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b158 : accumulate 1379006326 4194304 chunk6_b158 state5_b158 = state6_b158 := by
  decide +kernel

private def chunk7_b158 : List Record := records 48 0x2ad918a54c8c4aa6462153230ea9918654c8c5a9646254b2310a5918e50c8c6a8646314323229d918f4ec8c727646353b232a9991974ac8cb25646512b232e91919548c8cc236466913233289919d42c8cda164675032300b989835ac4c0ad626016b130cb1898558c4c1ac62609631302b1898058c4c52b626255b1310ad898756c4c32b6262d53131ca5898d52c4c6296262d4b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b158 : chunk7_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk7_b158 state6_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b158 : accumulate 1379006326 4194304 chunk7_b158 state6_b158 = state7_b158 := by
  decide +kernel

private def chunk8_b158 : List Record := records 48 0x3085a19742d0cca06866103433a7da19c3ed0cd9f68615533308a9998354ccc12a6660153330ea5998552ccc2296660d4b3304a5998a50ccc4a86662143330ea1998d4eccc6276662d3b331e9999944accc9a5666492b332295999548ccca246664d23332491999546ccca236665d13333881999b40cccd2066678fb3304b1918158c8c02c6461d5b230cad918556c8c1ab646095b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b158 : chunk8_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk8_b158 state7_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b158 : accumulate 1379006326 4194304 chunk8_b158 state7_b158 = state8_b158 := by
  decide +kernel

private def chunk9_b158 : List Record := records 48 0x2e79b19a3ad8cc9d6c660eb633671b19a38d8cd1b6c611435300a1a9884ed4c3a76a6193b53089da9834ed4c1276a62d33531e95a98e4ad4c8246a63d2353228da99046d4c7a36a64d13532c85a99840d4ce1f6a674f3533679a98052d0c0a8686014343129da18e4cd0c6a66863133431699a1904ad0c725686352b432291a19048d0c7a46864d1b43248da19146d0ca226864d1343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b158 : chunk9_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk9_b158 state8_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b158 : accumulate 1379006326 4194304 chunk9_b158 state8_b158 = state9_b158 := by
  decide +kernel

private def chunk10_b158 : List Record := records 48 0x1a75c98f38e4c91b72640db931e6dc99432e4c99972658c393008dc18244e0c4a1706210b831281c1963ae0ca1c70658db833069c19832e0c0a56e60523730091b98146dcc3226e6310b731e81b98d40dccb1f6e65cf3732a79b9983adccc9c6e660e373326db9854ad8c2256c6092b630e91b18648d8c1a46c62d1b63128db18846d8c3a36c6191b631889b18b44d8c5226c6390b63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b158 : chunk10_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk10_b158 state9_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b158 : accumulate 1379006326 4194304 chunk10_b158 state9_b158 = state10_b158 := by
  decide +kernel

private def chunk11_b158 : List Record := records 37 0xc4583e1069d7b812475a3512e9d733142897321144e41113d1487ad804656be240adf12258f08eb5704b573120015f98208fcc08c7c60c6bd30c31e9842af0c1147862093c30e49e18722f0c01c76610d3b30669d98234ecc7167663ca3b31e4dd9863ae8c71a7464cb3a3147dc98c3ce4c51e7263ceb93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b158 : chunk11_b158.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b158 : ℕ := eval% accumulate 1379006326 4194304 chunk11_b158 state10_b158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b158 : accumulate 1379006326 4194304 chunk11_b158 state10_b158 = state11_b158 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b158 :
    records 565 input158 = chunk0_b158 ++ (chunk1_b158 ++ (chunk2_b158 ++ (chunk3_b158 ++ (chunk4_b158 ++ (chunk5_b158 ++ (chunk6_b158 ++ (chunk7_b158 ++ (chunk8_b158 ++ (chunk9_b158 ++ (chunk10_b158 ++ (chunk11_b158))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid158 : (records 565 input158).all (valid 7) = true := by
  rw [partition_b158]
  simp only [List.all_append, valid0_b158, valid1_b158, valid2_b158, valid3_b158, valid4_b158, valid5_b158, valid6_b158, valid7_b158, valid8_b158, valid9_b158, valid10_b158, valid11_b158, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b158 : state11_b158 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered158 :
    accumulate 1379006326 4194304 (records 565 input158) 0 = mask 4194304 := by
  calc
    accumulate 1379006326 4194304 (records 565 input158) 0 = state11_b158 := by
      rw [partition_b158, accumulate_append, edge0_b158, accumulate_append, edge1_b158, accumulate_append, edge2_b158, accumulate_append, edge3_b158, accumulate_append, edge4_b158, accumulate_append, edge5_b158, accumulate_append, edge6_b158, accumulate_append, edge7_b158, accumulate_append, edge8_b158, accumulate_append, edge9_b158, accumulate_append, edge10_b158, edge11_b158]
    _ = mask 4194304 := lastMask_b158

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage158 (q : ℕ) (lo : 1379006326 ≤ q) (hi : q < 1383200630) :
    Reach weight (range 132) 7 q :=
  certificate 1379006326 4194304 565 input158 witnessValid158 witnessCovered158 q lo hi

private def input159 : ℕ := 0x846a1f08e2ac5d89438c1c88c2ad9c08c34d5b0942ed1b09438cda89a44b9a09f46b1a0a34ca5a08f54b198a44cb5708a212084a48a44d443236b9e91168ec88b87247993923cd5b92d5cc480077e60823f30209f98614f8c3097c6103be30041e9871cf4c30e7a6146bd30e31e98a16f4c09778620a3c31441e18d1ef0c60f7863473c30e69d98434ecc418766489bb3204dd99024ecc01f7460cf3a30479d1863ae8c49c74620e3a31869d18f32e8c71974644c3a3285dd1942ce8c12172630fb93147dc98c3ce4c59e72628f3931e75c99138e4c81c72650d3932669c98046e0c2a27060513830089c18a42e0c4a1706210b831481c18f3ee0cb1d70654eb832875c19738e0cb1b70664d3833069c1834adcc0a56e6012b730291b98746dcc3236e62913731289b98f40dccb1f6e65cf3732c79b9983adccd1c6e61133630299b1854ad8c1256c6052b631091b18748d8c3246c6112363168db18a46d8c4236c63913631a89b18b44d8c5226c64d0363307db1963ed8cb9e6c668eb633275b19b38d8c1a86a609435302a1a98050d4c4a76a6213b530e9da9854ed4c2276a62d33531e95a98e4ad4c6a56a64123531a91a99346d4c9236a6451b53208da98f46d4ca226a65d0b532a85a99840d4ce1f6a66cf35300a9a18252d0c0a9686014b430ca1a18450d0c3276863933431a99a18c4cd0c8a56863d2b431c95a18d4ad0c9246864123431e91a19446d0c9a3686491b43228da19644d0caa26865113433481a19940d0cc2068674fb43387da19d3cd0ce1e686055b330ca9998554ccc22a6660d533304a9998154ccc4296661d4b330ca5998552ccc2296660d4b3316a1998a50ccc4a86662143330ea1998d4eccc6276662d3b33149d99924cccc8a66664133331e9999944accc9a5666492b332c91999448ccc9a4666591b332a8d999446cccc226665d13333485999942ccce2066678fb3306b1918258c8c0ac6460163230ead918656c8c22b6460d5b2304ad918156c8c5aa64629532312a9918854c8c3aa646314b2316a5918a52c8c4a9646394323229d91904ec8c7a7646593323289991934cc8cba5646592b232e91919946c8cc236466913233289919d42c8ce216466d0b233a8191825cc4c0ae62601731308b589835ac4c12d626056b1300b5898658c4c2ac62611631306b1898258c4c0ac626295b1312ad898856c4c3ab626195b131ca9898d54c4c62a6262d531314a9898e52c4c62962645431320a1898e50c4c9a7626493b13229d89974cc4cb266265533133291899848c4cd23626651b133889899b44c4cfa062679031308b981835cc0c12e60605730300b981855ac0c22d6060d6b0304b581815ac0c02d6062163030eb1818658c0c2ac6060d630318ad818b56c0c52b606255b0310ad818e54c0c6aa60631530320a5818f52c0c729606354b0318a5819250c0c8a86064143031ea181954ec0ca276064d3b03249d81984cc0cba6606593303329581984ac0cd246066523033091819b46c0cd236067513033889819b44c0cf216067d03033c81818b5cbcc52e5e62572f310b9798c5abcc5ad5e6296af312b5798e58bcc6ac5e63162f316b1799256bcc8ab5e6415af31ead799454bcc9aa5e64552f32aa5799452bcc9a95e6494af32ea1799650bccaa85e65142f3309d799b4cbccd265e66532f33a95799c4abccda55e67522f33891799e46bccea35e67d12f33c8979935ab8c92d5c6456ae320b5718f5ab8ca2c5c64d62e324b1719756b8cb2b5c6555ae330a9719952b8cc295c66d42e334a1719950b8cea75c6713ae3369d719f4cb8cf265c67d2ae33c95719e48b8d0a25c68112e32cb1699558b4ca2c5a64d62d32ead699656b4caab5a66552d330a9699a52b4cca95a6614ad338a1699b50b4cd285a6753ad3389d699f4cb4cf265a6811ad3428969a044b4cc2b5866952c332a9619b52b0cd29586654ac33aa1619c50b0cda8586753ac33e99619e4cb0d024586851ac3408d61a144b0ce2a5666d52b33aa5599c52accda95667542b33e9d599e4eacd026566852ab3409559a148acd024566891ab3428d599e52a8cea95467d42a33ca151a14ca8d026546852aa3449151a246a8cfa8526794293429949a24aa4d124526891a93429d41a04ea0d1265068d2a83449541a348a0d1a64e6893273489539a34a9cc53f412fd043f40efd033f40afd023f406fd013f402fd003f420f907be41cf906be418f905be414f904be428f509bd424f508bd420f507bd41cf50cbc430f10bbc42cf10abc428f10ebb438ed0dbb434ed0fba43ce910b9440e512b8448e111b8444e1133744add1237446dd13b644cd912b6454d514b5450d51534452d11434458cd15b3454cd14b345cc916b2458c915b245cc516b1458c5173045ac11fa8674c15d30474c0dd30274c05d30074c25cb0872c1dcb0672c15cb0472c39c30d70c31c30b70c29c30970c49bb116ec41bb0f6ec59b3156cc51b3136cc65ab186ac6da31a68c799b1d66c719b2064c7d932162c89832160c997b255ec9973255cca16b275aca55b2954cf1ddbba7

private def chunk0_b159 : List Record := records 48 0x474c0dd30274c05d30074c25cb0872c1dcb0672c15cb0472c39c30d70c31c30b70c29c30970c49bb116ec41bb0f6ec59b3156cc51b3136cc65ab186ac6da31a68c799b1d66c719b2064c7d932162c89832160c997b255ec9973255cca16b275aca55b2954cf1ddbba7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b159 : chunk0_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk0_b159 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b159 : accumulate 1383200630 4194304 chunk0_b159 0 = state0_b159 := by
  decide +kernel

private def chunk1_b159 : List Record := records 48 0x39ea1978861e21778859e21578851e21d76871da1b76869da1f74879d22172881ca2570891c22370889c2266e895ba246e88dba276c899b2256c8a9aa296a8a1aa2a688a5a228688b19a2b668a99a29668b9922d648b1922b648b98a2d628b18a2e608b5823f50ce982ba6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b159 : chunk1_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk1_b159 state0_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b159 : accumulate 1383200630 4194304 chunk1_b159 state0_b159 = state1_b159 := by
  decide +kernel

private def chunk2_b159 : List Record := records 48 0x7d42a33ca151a14ca8d026546852aa3449151a246a8cfa8526794293429949a24aa4d124526891a93429d41a04ea0d1265068d2a83449541a348a0d1a64e6893273489539a34a9cc53f412fd043f40efd033f40afd023f406fd013f402fd003f420f907be41cf906be418f905be414f904be428f509bd424f508bd420f507bd4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b159 : chunk2_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk2_b159 state1_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b159 : accumulate 1383200630 4194304 chunk2_b159 state1_b159 = state2_b159 := by
  decide +kernel

private def chunk3_b159 : List Record := records 48 0x32a9699854b4cd295a6654ad330a5699c50b4cda85a66942d33a9d699c4eb4cfa65a67932d3408d69a144b4d0225a6615ac334a9619954b0cda9586694ac332a5619d50b0ce285866d42c33a9d619f4cb0cf265868122c3428d61a046b0d0a25867152b336a9599d52acce295666d4ab33aa1599f4eaccf275668132b3429559a04aacd0a45668122b3448d59a146accf29546754aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b159 : chunk3_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk3_b159 state2_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b159 : accumulate 1383200630 4194304 chunk3_b159 state2_b159 = state3_b159 := by
  decide +kernel

private def chunk4_b159 : List Record := records 48 0x28a179984ebccda65e66932f33299799d4abcce255e66d2af33a91799c48bccf235e6751af33e89799e44bcc9ad5c6496ae322b571905ab8c7ad5c65162e326b1719258b8cbab5c6595ae32aad719854b8cca95c6614ae336a1719a50b8cca85c6753ae3389d719b4eb8cfa65c67932e33e95719e4ab8cf245c68512e34089719658b4caac5a65162d326b1699756b4cb2b5a6555ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b159 : chunk4_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk4_b159 state3_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b159 : accumulate 1383200630 4194304 chunk4_b159 state3_b159 = state4_b159 := by
  decide +kernel

private def chunk5_b159 : List Record := records 48 0x20a1818f50c0caa7606513b03269d81924ec0cc266065d33032c9981994ac0cc256066923033291819848c0cda3606691b033a89819c44c0cda2606790b033e81819e40c0c5ae5e62972f312b979885cbcc62d5e62d6af314b579895abcc72c5e63562f318b1798b58bcc92b5e6455af320ad798f56bcca2a5e64d52f322a9799552bcca295e64d4af324a5799750bccb285e65542f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b159 : chunk5_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk5_b159 state4_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b159 : accumulate 1383200630 4194304 chunk5_b159 state4_b159 = state5_b159 := by
  decide +kernel

private def chunk6_b159 : List Record := records 48 0x22a1899050c4c7286264d3b13249d89914ec4cba66265933132a99899948c4cc24626691b13328d899c44c4cda26267d03133c8189845cc0c1ae60609730302b981805cc0c2ad606116b0306b581825ac0c0ad606016b0310b1818758c0c32c60615630306b1818c56c0c5ab606295b0312ad818856c0c72a60635530318a9819052c0c7a9606394b031aa5818c52c0c928606454303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b159 : chunk6_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk6_b159 state5_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b159 : accumulate 1383200630 4194304 chunk6_b159 state5_b159 = state6_b159 := by
  decide +kernel

private def chunk7_b159 : List Record := records 48 0x18a5918b52c8c529646254b231ca191914ec8c8276463d3b232c9991944cc8c9a66465d2b232c95919748c8cca3646611b233489919944c8cea1646710b233685919d40c8c12e62605731300b989845ac4c1ad626096b1302b589805ac4c32c62615631308b1898358c4c12c62605631314ad898956c4c42b6261d5b130cad898e54c4c6aa62631531316a9898a54c4c729626314b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b159 : chunk7_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk7_b159 state6_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b159 : accumulate 1383200630 4194304 chunk7_b159 state6_b159 = state7_b159 := by
  decide +kernel

private def chunk8_b159 : List Record := records 48 0xea5998652ccc2a9666114b3306a5998b50ccc52866625433310a1998750ccc6a7666313b33169d998a4eccc9266664533332099998f4cccca256664d2b332495999648ccca246664d23332c8d999546ccca236666113332e89999a42cccca16667103333c7d998358c8c12c64605632300b1918756c8c32b646115b2306ad918256c8c0ab6462d532314a9918954c8c42a6461d5323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b159 : chunk8_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk8_b159 state7_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b159 : accumulate 1383200630 4194304 chunk8_b159 state7_b159 = state8_b159 := by
  decide +kernel

private def chunk9_b159 : List Record := records 48 0x228da99046d4c7a36a65113532e85a99542d4cc206a670fb533679a98054d0c129686054b4300a5a18650d0c228686193b431c99a18d4cd0c626686452b431e95a18e4ad0c6a56864923432091a18f48d0ca236864d1b43248da19146d0cb226865513432889a19a40d0cca06866103433a7da19c3ed0ce9e68670f34302ad998654ccc2aa66611533306a9998254ccc0aa666214b33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b159 : chunk9_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk9_b159 state8_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b159 : accumulate 1383200630 4194304 chunk9_b159 state8_b159 = state9_b159 := by
  decide +kernel

private def chunk10_b159 : List Record := records 48 0x1489b98944dcc7a06e658fb732e79b9963cdccc1d6e668e3730899b1814cd8c2a56c6092b630295b18848d8c3a46c61923630891b18b46d8c5236c6211b631c89b18d44d8c5a26c62913632681b1983ed8cb1f6c65cf3633475b1993ad8cd9c6c60d435304a1a98150d4c0286a6253b53109da9874ed4c2a76a6113b531699a98f4ad4c7256a6352b532091a98d48d4c9a36a6491b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b159 : chunk10_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk10_b159 state9_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b159 : accumulate 1383200630 4194304 chunk10_b159 state9_b159 = state10_b159 := by
  decide +kernel

private def chunk11_b159 : List Record := records 48 0x244dd99026ecc81276600fba30679d1823ce8c31d74624e3a31071d18c34e8c79974638cba32261d1942ee8ca16746090b93187dc98a3ee4c61e7262cf3931479c98f3ae4c89c72640e3932869c99334e4c0237061513830289c18044e0c521706250b831085c18a40e0c79f70658eb832a75c1943ae0cb9c70658db833269c19834e0c1a56e6052b730095b98148dcc3a36e6191b73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b159 : chunk11_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk11_b159 state10_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b159 : accumulate 1383200630 4194304 chunk11_b159 state10_b159 = state11_b159 := by
  decide +kernel

private def chunk12_b159 : List Record := records 42 0x42350f8471562ec4a1c60e446156ce0461a6ad84a1768d84a1c66d44d225cd04fa358d051a652d047aa58cc52265ab8451090425245226a2191b5cf488b476445c3923cc9c91e6adc96ae624003bf30411f98104fcc30a7c6184be3081df18020f4c38e7a61873d30a35e98718f4c50b7a604bbc31051e18a20f0c68f786307bc31a39e18734ecc21a76620c3b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b159 : chunk12_b159.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b159 : ℕ := eval% accumulate 1383200630 4194304 chunk12_b159 state11_b159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b159 : accumulate 1383200630 4194304 chunk12_b159 state11_b159 = state12_b159 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b159 :
    records 618 input159 = chunk0_b159 ++ (chunk1_b159 ++ (chunk2_b159 ++ (chunk3_b159 ++ (chunk4_b159 ++ (chunk5_b159 ++ (chunk6_b159 ++ (chunk7_b159 ++ (chunk8_b159 ++ (chunk9_b159 ++ (chunk10_b159 ++ (chunk11_b159 ++ (chunk12_b159)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid159 : (records 618 input159).all (valid 7) = true := by
  rw [partition_b159]
  simp only [List.all_append, valid0_b159, valid1_b159, valid2_b159, valid3_b159, valid4_b159, valid5_b159, valid6_b159, valid7_b159, valid8_b159, valid9_b159, valid10_b159, valid11_b159, valid12_b159, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b159 : state12_b159 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered159 :
    accumulate 1383200630 4194304 (records 618 input159) 0 = mask 4194304 := by
  calc
    accumulate 1383200630 4194304 (records 618 input159) 0 = state12_b159 := by
      rw [partition_b159, accumulate_append, edge0_b159, accumulate_append, edge1_b159, accumulate_append, edge2_b159, accumulate_append, edge3_b159, accumulate_append, edge4_b159, accumulate_append, edge5_b159, accumulate_append, edge6_b159, accumulate_append, edge7_b159, accumulate_append, edge8_b159, accumulate_append, edge9_b159, accumulate_append, edge10_b159, accumulate_append, edge11_b159, edge12_b159]
    _ = mask 4194304 := lastMask_b159

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage159 (q : ℕ) (lo : 1383200630 ≤ q) (hi : q < 1387394934) :
    Reach weight (range 132) 7 q :=
  certificate 1383200630 4194304 618 input159 witnessValid159 witnessCovered159 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1370617718≤q) (hi : q<1387394934) :
    Reach weight (range 132) 7 q := by
  by_cases t156 : q<1374812022
  · exact coverage156 q (by omega) t156
  by_cases t157 : q<1379006326
  · exact coverage157 q (by omega) t157
  by_cases t158 : q<1383200630
  · exact coverage158 q (by omega) t158
  exact coverage159 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
