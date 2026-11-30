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

private def caps8 : List (List (Option ℕ)) := [[none,(some 153080693),none,none,none,none,none],[none,(some 153077807),(some 153080754),none,none,none,none],[none,(some 153074078),(some 153077926),(some 153080873),none,none,none],[none,(some 153066617),(some 153074426),(some 153078274),(some 153081221),none,none],[none,(some 153055386),(some 153067160),(some 153074969),(some 153078817),(some 153081764),none],[none,(some 153042307),(some 153056552),(some 153068326),(some 153076135),(some 153079983),(some 153082930)],[none,(some 153024922),(some 153045254),(some 153059499),(some 153071273),(some 153079082),(some 153082930)],[none,(some 152995893),(some 153028770),(some 153049102),(some 153063347),(some 153075121),(some 153082930)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 152953213),(some 153003702),(some 153036579),(some 153056911),(some 153071156),(some 153082930)],[none,(some 152907296),(some 152964987),(some 153015476),(some 153048353),(some 153068685),(some 153082930)],[none,(some 152837578),(some 152921541),(some 152979232),(some 153029721),(some 153062598),(some 153082930)],[none,(some 152752028),(some 152857910),(some 152941873),(some 152999564),(some 153050053),(some 153082930)],[none,(some 152666579),(some 152784905),(some 152890787),(some 152974750),(some 153032441),(some 153082930)],[none,(some 152554776),(some 152717068),(some 152835394),(some 152941276),(some 153025239),(some 153082930)],[none,(some 152414724),(some 152612467),(some 152774759),(some 152893085),(some 152998967),(some 153082930)],[none,(some 152237261),(some 152498687),(some 152696430),(some 152858722),(some 152977048),(some 153082930)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 151974271),(some 152343143),(some 152604569),(some 152802312),(some 152964604),(some 153082930)],[none,(some 151659012),(some 152092597),(some 152461469),(some 152722895),(some 152920638),(some 153082930)],[none,(some 151352342),(some 151821304),(some 152254889),(some 152623761),(some 152885187),(some 153082930)],[none,(some 151003920),(some 151550085),(some 152019047),(some 152452632),(some 152821504),(some 153082930)],[none,(some 150677187),(some 151265346),(some 151811511),(some 152280473),(some 152714058),(some 153082930)],[none,(some 150366695),(some 151046059),(some 151634218),(some 152180383),(some 152649345),(some 153082930)],[none,(some 149716344),(some 150800280),(some 151479644),(some 152067803),(some 152613968),(some 153082930)],[none,(some 148958223),(some 150185306),(some 151269242),(some 151948606),(some 152536765),(some 153082930)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 148036574),(some 149504388),(some 150731471),(some 151815407),(some 152494771),(some 153082930)],[none,(some 147069312),(some 148624733),(some 150092547),(some 151319630),(some 152403566),(some 153082930)],[none,(some 145694991),(some 147748676),(some 149304097),(some 150771911),(some 151998994),(some 153082930)],[none,(some 144612737),(some 146778927),(some 148832612),(some 150388033),(some 151855847),(some 153082930)],[none,(some 143308265),(some 145839820),(some 148006010),(some 150059695),(some 151615116),(some 153082930)],[none,(some 141834780),(some 144776079),(some 147307634),(some 149473824),(some 151527509),(some 153082930)],[none,(some 140149383),(some 143390201),(some 146331500),(some 148863055),(some 151029245),(some 153082930)],[none,(some 138470797),(some 142203068),(some 145443886),(some 148385185),(some 150916740),(some 153082930)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 136359380),(some 140636987),(some 144369258),(some 147610076),(some 150551375),(some 153082930)],[none,(some 134418922),(some 138890935),(some 143168542),(some 146900813),(some 150141631),(some 153082930)],[none,(some 131814957),(some 137360221),(some 141832234),(some 146109841),(some 149842112),(some 153082930)],[none,(some 129274575),(some 135055775),(some 140601039),(some 145073052),(some 149350659),(some 153082930)],[none,(some 126731269),(some 133006846),(some 138788046),(some 144333310),(some 148805323),(some 153082930)],[none,(some 124474546),(some 131008876),(some 137284453),(some 143065653),(some 148610917),(some 153082930)],[none,(some 120687728),(some 128946559),(some 135480889),(some 141756466),(some 147537666),(some 153082930)],[none,(some 115928936),(some 126232992),(some 134491823),(some 141026153),(some 147301730),(some 153082930)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 110646645),(some 121710136),(some 132014192),(some 140273023),(some 146807353),(some 153082930)],[none,(some 105463645),(some 116922222),(some 127985713),(some 138289769),(some 146548600),(some 153082930)],[none,(some 99717577),(some 111997975),(some 123456552),(some 134520043),(some 144824099),(some 153082930)],[none,(some 94381372),(some 107976408),(some 120256806),(some 131715383),(some 142778874),(some 153082930)],[none,(some 90629584),(some 104685428),(some 118280464),(some 130560862),(some 142019439),(some 153082930)],[none,(some 85155050),(some 101693075),(some 115748919),(some 129343955),(some 141624353),(some 153082930)],[none,(some 78436667),(some 96613627),(some 113151652),(some 127207496),(some 140802532),(some 153082930)],[none,(some 70782271),(some 90717065),(some 108894025),(some 125432050),(some 139487894),(some 153082930)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 62560164),(some 84377307),(some 104312101),(some 122489061),(some 139027086),(some 153082930)],[none,(some 54142756),(some 76616008),(some 98433151),(some 118367945),(some 136544905),(some 153082930)],[none,(some 46150200),(some 70680781),(some 93154033),(some 114971176),(some 134905970),(some 153082930)],[none,(some 38348662),(some 64327160),(some 88857741),(some 111330993),(some 133148136),(some 153082930)],[none,(some 31557423),(some 58283456),(some 84261954),(some 108792535),(some 131265787),(some 153082930)],[none,(some 22666021),(some 53374566),(some 80100599),(some 106079097),(some 130609678),(some 153082930)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 8127298),(some 45139273),(some 75847818),(some 102573851),(some 128552349),(some 153082930)],[none,none,(some 32657879),(some 69669854),(some 100378399),(some 127104432),(some 153082930)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 19657411),(some 58636377),(some 95648352),(some 126356897),(some 153082930)],[none,none,(some 6392090),(some 46383444),(some 85362410),(some 122374385),(some 153082930)],[none,none,none,(some 37100635),(some 77091989),(some 116070955),(some 153082930)],[none,none,none,(some 32037447),(some 74112610),(some 114103964),(some 153082930)],[none,none,none,(some 21001360),(some 71016413),(some 113091576),(some 153082930)],[none,none,none,(some 1685979),(some 60992714),(some 111007767),(some 153082930)],[none,none,none,none,(some 43761142),(some 103067877),(some 153082930)],[none,none,none,none,(some 31806972),(some 93776195),(some 153082930)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 3733919),(some 65548434),(some 125958131)],[none,none,none,none,none,(some 64143616),(some 125958131)],[none,none,none,none,none,(some 61260619),(some 125958131)],[none,none,none,none,none,(some 56748497),(some 125958131)],[none,none,none,none,none,(some 50370103),(some 125958131)],[none,none,none,none,none,(some 41151286),(some 125958131)]]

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
private def input160 : ℕ := 0xd32b9e0a1448de0944ab1c08538d9b88e40c9b8a34ca5a09742c5988456bd989e52a998a250a598994ac1909f4ab5909647108d2a8049943e216d1e91e64e490347040433f30411f98414f8c3087c61043e30649e98520f4c10f7a61873d31229e9822af0c6127862093c31645e18536ecc01b76620d3b30a69d98c2cecc715766489bb31e4dd9803ee8c19e74604f3a3166dd18a36e8c8197463ccba3285dd1952ce8c9967460d0b930c81c98540e4c61f72634f3931879c98f3ae4c99c72648e3932271c99336e4c91b72654d3932869c99732e4ca19726091b830689c18a42e0c4a1706210b830e85c18a40e0c99f70648f3832a75c1943ae0cb9c70664d3833069c1844adcc0a56e6012b730a91b98348dcc4a36e6211b731289b98844dcc6216e64503731c81b9963edcca1f6e65cf3732a79b9993adccc9b6e60933630099b1874ad8c3256c6112b630695b18948d8c4246c61d23630a91b18448d8c5a36c6251b631c89b18d44d8c6226c62d13632285b19240d8cc1e6c66ce3633471b18450d4c1a86a609435300a1a9884ed4c3276a6153b531c99a98d4cd4c7a56a6392b532291a99048d4c7a46a64d1b53248da99146d4c9a26a6610b533281a99c3ed4ce9e6a66cf35302a9a18152d0c0296861d43430aa1a18b4ed0c527686253b43109da1864ed0c7266863533431899a1924ad0c8a5686412b431e95a19248d0c8a46864123431e91a19346d0c9236865d13432c89a19444d0cc216866503433a7da19c3ed0c12b666015b330ea9998654ccc2aa66611533306a9998254ccc0aa666214b330ea5998552ccc2296662d433314a1998950ccc428666393b331a9d998c4eccc9a66664933331e9999954accca25666492b332a91999448cccba3666591b332a8d999844cccda1666690b333881999b40cccf1f666016b2308b1918358c8c12c64605632300b1918856c8c3ab646195b230aad918356c8c62a6462d532314a9918954c8c42a646314b2316a5918952c8c7a86463943231aa1918c50c8c927646413b231e9d91974cc8cb26646553323289991974ac8cb25646552b233091919748c8cc236466d13233489919944c8cea16466d0b233a8191825cc4c0ae62601731308b589835ac4c12d626056b1300b5898858c4c3ac6261963130ab1898458c4c1ac62609631316ad898a56c4c4ab626215b130ead898e54c4c6aa62631531316a9898e52c4c6a9626314b1324a1899050c4c7a8626513b13269d89914ec4cba66265933132a9989994ac4cc256266523133091899b46c4cd23626651b133889899b44c4cea162679031308b981835cc0c12e60605730300b981865ac0c2ad606116b0306b581825ac0c0ad606016b0312b1818858c0c3ac6061963030ab1818458c0c62b6062d5b0314ad818956c0c72a60635530318a9819052c0c729606354b0326a1819250c0c8a86064143032c9d81954ec0ca276066133032e99819a4ac0cd24606652303388d819b46c0cd236067513033889819b44c0cfa1606790b033e81819e40c0c62e5e62972f312b979885cbcc62d5e62d6af314b5798e58bcc6ac5e63162f324ad799156bcc82b5e63d5af328a9799354bcc92a5e6594af32aa5799452bcc9a95e65d42f32ca1799550bccca75e6613af33899799b4cbccd265e6752af33895799d48bcce245e67d1af33c8d799f44bccf225e6810af326b571925ab8c8ad5c6416ae32ab1719458b8c9ac5c64962e32ead719656b8caab5c66552e330a9719a52b8cca95c6614ae336a1719a50b8cca85c6753ae3389d719b4eb8cfa65c67932e33e95719e4ab8cfa45c6811ae3428971a044b8cbac5a65962d32ab1699458b4c9ac5a6615ad32ead699a54b4ccaa5a66152d334a5699952b4ce285a66d42d334a1699d4eb4ce275a67d32d33c9969a046b4d0a25a68112d332ad619856b0cdaa5866952c332a9619b52b0cd295867542c338a1619b50b0cf27586753ac33e9961a04ab0d024586851ac3408d61a144b0ceaa5667152b336a9599d52acce295666d4ab33ca1599d50accfa7566793ab3409959a14aacd0255668522b3448d599e52a8cfa85467942a3429951a04ca8d1255468922a3448d51a04ea4d0a6526892a93449149a14ea0d027506893283469541a348a0d1a64e6912a730d0105bf414fd04bf410fd03bf40cfd02bf408fd01bf404fd00bf420f907be41cf906be418f905be414f904be42af50a3d426f5093d422f5083d41ef50cbc430f10bbc42cf10abc43aed0e3b436ed0fba43ce91139442e5103944ae11238446e1113844cdd12b7448dd13b644cd91535452d51435456d11534452d11434458cd15b3454cd173245ac9163245cc516b1458c5173045ac11fa8674c15d30474c0dd30274c05d30074c29cb0972c21cb0772c19cb0572c3dc30e70c35c30c70c2dc3126ec45bb106ec3dbb166cc55b3146cc65ab186ac6da31a68c799b1d66c719b2064c898b2162c8d832260c997b255ec9d73265cc9573285ac9d6b2958ca55b2954cf1ddbba7

private def chunk0_b160 : List Record := records 48 0x474c0dd30274c05d30074c29cb0972c21cb0772c19cb0572c3dc30e70c35c30c70c2dc3126ec45bb106ec3dbb166cc55b3146cc65ab186ac6da31a68c799b1d66c719b2064c898b2162c8d832260c997b255ec9d73265cc9573285ac9d6b2958ca55b2954cf1ddbba7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b160 : chunk0_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk0_b160 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b160 : accumulate 1387394934 4194304 chunk0_b160 0 = state0_b160 := by
  decide +kernel

private def chunk1_b160 : List Record := records 48 0x4dea127a845ea107a83dea1978861e21778859e21578875da1c7686dda1f74879d22272885ca2072895c2247088dc22270899ba256e891ba276c899b22a6a8a5aa286a8ada22a688a5a228688b19a2b668a99a2e648b5922c648b98a2d628b18a2e608b5823f50ce982ba6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b160 : chunk1_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk1_b160 state0_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b160 : accumulate 1387394934 4194304 chunk1_b160 state0_b160 = state1_b160 := by
  decide +kernel

private def chunk2_b160 : List Record := records 48 0xfa7566793ab3409959a14aacd0255668522b3448d599e52a8cfa85467942a3429951a04ca8d1255468922a3448d51a04ea4d0a6526892a93449149a14ea0d027506893283469541a348a0d1a64e6912a730d0105bf414fd04bf410fd03bf40cfd02bf408fd01bf404fd00bf420f907be41cf906be418f905be414f904be42af50a3d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b160 : chunk2_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk2_b160 state1_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b160 : accumulate 1387394934 4194304 chunk2_b160 state1_b160 = state2_b160 := by
  decide +kernel

private def chunk3_b160 : List Record := records 48 0x2eb1699658b4caac5a65162d326b1699856b4cbab5a66952d332a9699854b4cd295a6654ad338a1699b50b4cd285a6753ad3389d699f4cb4cf265a6811ad3428969a044b4ccab586615ac336a9619a54b0ccaa5866d4ac334a5619d50b0ce285866d42c33c9d619d4eb0cfa6586812ac3409161a146b0d0235868512c33aa9599c54accdaa566754ab338a5599b52accf285667542b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b160 : chunk3_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk3_b160 state2_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b160 : accumulate 1387394934 4194304 chunk3_b160 state2_b160 = state3_b160 := by
  decide +kernel

private def chunk4_b160 : List Record := records 48 0x26a5799750bccb285e65542f3329d79984ebcce265e66d32f33499799d4abcce255e67522f33891799f46bccf235e67d12f33c8979a042bcc9ad5c6496ae322b571905ab8caac5c65162e326b1719258b8cbab5c6595ae32aad719954b8cc2a5c6694ae332a5719852b8cda85c66942e332a1719d4eb8ce275c66d3ae33e99719e4cb8cfa55c6792ae33e9171a046b8d0a25c68112e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b160 : chunk4_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk4_b160 state3_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b160 : accumulate 1387394934 4194304 chunk4_b160 state3_b160 = state4_b160 := by
  decide +kernel

private def chunk5_b160 : List Record := records 48 0x1ca9818d54c0c62a606414b031ca5818d52c0c9a860649430322a1819050c0cb27606553b03289d81984cc0cba6606692b033491819948c0ce236066d1b03348d819d44c0ce226066d13033e85819e42c0cfa060679030318b9798a5cbcc4ae5e62172f318b5798b5abcc52d5e63962f31ab1798c58bcc92b5e6455af320ad798f56bcca2a5e64d52f324a9799652bccaa95e6514af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b160 : chunk5_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk5_b160 state4_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b160 : accumulate 1387394934 4194304 chunk5_b160 state4_b160 = state5_b160 := by
  decide +kernel

private def chunk6_b160 : List Record := records 48 0x1aa9898c54c4c5aa626394b131aa5898c52c4c9286264143131ea189944ec4c9a7626453b132e9989964cc4caa6626652b133095899948c4cc246266d1b13348d899946c4ce226266d13133a85899e40c4c22e6060d730304b981815cc0c02e606196b030ab581845ac0c1ad606096b0302b581805ac0c4ac6062163030eb1818658c0c2ac60611630318ad818b56c0c52b606255b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b160 : chunk6_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk6_b160 state5_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b160 : accumulate 1387394934 4194304 chunk6_b160 state5_b160 = state6_b160 := by
  decide +kernel

private def chunk7_b160 : List Record := records 48 0x10a9918c52c8c5a9646254b231ea1918e50c8c6a8646314323249d91904ec8c7a76465d33232c9991954cc8ca266465d2b232c9591954ac8cc246465d2323308d919b44c8cd226466513233a85919b42c8cea064609731302b989805cc4c22d6260d6b1304b589815ac4c02d6262163130eb1898658c4c2ac62611631306b1898258c4c5ab626295b1312ad898856c4c3ab626395313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b160 : chunk7_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk7_b160 state6_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b160 : accumulate 1387394934 4194304 chunk7_b160 state6_b160 = state7_b160 := by
  decide +kernel

private def chunk8_b160 : List Record := records 48 0xaa9998454ccc1aa66609533302a9998852ccc3a9666154b3308a5998b50ccc52866625433310a1998e4eccc6a7666313b33269999924cccc7a6666552b33289599924acccaa46665123332e8d999646cccaa36666113333685999a42ccce206666d03333c7d99805ac8c22c6460d632304b1918158c8c02c646215b230ead918656c8c2ab6460d5b2318a9918b54c8c52a646255323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b160 : chunk8_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk8_b160 state7_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b160 : accumulate 1387394934 4194304 chunk8_b160 state7_b160 = state8_b160 := by
  decide +kernel

private def chunk9_b160 : List Record := records 48 0x1e95a98e4ad4c8a46a64123531e91a99346d4c9236a6451b532689a99842d4cca06a670fb533a79a99b3cd4c0aa686054b4300a5a18750d0c2a86862d3b43149da1894ed0c427686193b431c99a18d4cd0c626686492b432295a1904ad0c7a56864923432291a19048d0c7a46864d1b43248da19744d0cb226865113433085a19940d0ce9f68670fb4304ad998056ccc3aa666195333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b160 : chunk9_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk9_b160 state8_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b160 : accumulate 1387394934 4194304 chunk9_b160 state8_b160 = state9_b160 := by
  decide +kernel

private def chunk10_b160 : List Record := records 48 0x295b9804adcc2a46e60d2373128db98846dcc4a26e62113731885b99140dcc7206e658fb73287db9973cdcca9e6e664eb73326db9824cd8c0266c61d2b630c95b1844ad8c1a56c62523631091b18748d8c2a46c6112363168db18946d8c7226c63513631889b18b44d8c8a16c64903633079b19b38d8cd1c6c611435306a1a98250d4c0286a6213b530c9da9854ed4c7266a6353353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b160 : chunk10_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk10_b160 state9_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b160 : accumulate 1387394934 4194304 chunk10_b160 state9_b160 = state10_b160 := by
  decide +kernel

private def chunk11_b160 : List Record := records 48 0x6dd98834ecc29a76630b3b31c55d99226ecc79376600fba30679d1813ce8c59b74628dba32065d18f32e8ca1774654b3a32659d18342e4c320726150393187dc98d3ce4c61e7263ceb932671c99238e4c89c7264cdb93246dc99534e4ca1a7265ccb932865c98246e0c1a2706290b831285c18842e0c3a1706290383267dc1923ce0ca9d70650eb832e71c19934e0cc1a706112b73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b160 : chunk11_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk11_b160 state10_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b160 : accumulate 1387394934 4194304 chunk11_b160 state10_b160 = state11_b160 := by
  decide +kernel

private def chunk12_b160 : List Record := records 33 0x34cae78285123782512ac70214e366e2390326e28d3296825d0b1662115af662794aa66289429662652b06427d2ad642591c4234aa012650f885b47a479939240d1c1010cfcc1047e61053e30c21f18410f8c1927a61483d3043de9861cf4c48a7a608abc31849e18824f0c59178614dbb3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b160 : chunk12_b160.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b160 : ℕ := eval% accumulate 1387394934 4194304 chunk12_b160 state11_b160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b160 : accumulate 1387394934 4194304 chunk12_b160 state11_b160 = state12_b160 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b160 :
    records 609 input160 = chunk0_b160 ++ (chunk1_b160 ++ (chunk2_b160 ++ (chunk3_b160 ++ (chunk4_b160 ++ (chunk5_b160 ++ (chunk6_b160 ++ (chunk7_b160 ++ (chunk8_b160 ++ (chunk9_b160 ++ (chunk10_b160 ++ (chunk11_b160 ++ (chunk12_b160)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid160 : (records 609 input160).all (valid 7) = true := by
  rw [partition_b160]
  simp only [List.all_append, valid0_b160, valid1_b160, valid2_b160, valid3_b160, valid4_b160, valid5_b160, valid6_b160, valid7_b160, valid8_b160, valid9_b160, valid10_b160, valid11_b160, valid12_b160, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b160 : state12_b160 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered160 :
    accumulate 1387394934 4194304 (records 609 input160) 0 = mask 4194304 := by
  calc
    accumulate 1387394934 4194304 (records 609 input160) 0 = state12_b160 := by
      rw [partition_b160, accumulate_append, edge0_b160, accumulate_append, edge1_b160, accumulate_append, edge2_b160, accumulate_append, edge3_b160, accumulate_append, edge4_b160, accumulate_append, edge5_b160, accumulate_append, edge6_b160, accumulate_append, edge7_b160, accumulate_append, edge8_b160, accumulate_append, edge9_b160, accumulate_append, edge10_b160, accumulate_append, edge11_b160, edge12_b160]
    _ = mask 4194304 := lastMask_b160

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage160 (q : ℕ) (lo : 1387394934 ≤ q) (hi : q < 1391589238) :
    Reach weight (range 132) 7 q :=
  certificate 1387394934 4194304 609 input160 witnessValid160 witnessCovered160 q lo hi

private def input161 : ℕ := 0x390a580240c3570250d326e23d42d6c2652af6820d62d682751af6627d0b0642315ae642715ad5e2a14ab582395c2230b9f9175cfc8b307c44daba2020a01800efcc0837e6086be30825f18710f8c0137a60493d30c41e9861cf4c01878614abc30a51e18c24f0c61078610e3b30671d98336ecc39a76618cbb31e5dd98f2cecc71676644a3b3244dd99126ecc8137663c9bb3087dd1803ee8c29e74610f3a31475d1893ae8c39d74630e3a31471d18d36e8c59b7463cd3a31a69d18f30e8ca1674650aba30885c98142e4c0217260d03930481c98e3ee4c51f72638f3931a79c9923ae4c89d7263ceb932671c99236e4ca9a72650d3932865c98246e0c0237061d13830689c18244e0c521706250b831085c1913ee0cc1c70660d3830895b9814adcc2a46e6012373128db98846dcc3236e63113731089b99042dcc6a16e64103732e7db9943edccb1e6e664eb733471b99a36dccc9b6e60533630099b1884ad8c3a56c6152b630895b18648d8c5236c63513631889b19242d8c8216c64903632281b1983ed8cc1e6c66ceb633275b18054d4c1296a6014b5308a1a98350d4c1286a6054353149da9894ed4c4276a6193b530a9da98d4cd4c6266a6452b531e95a98e4ad4c9246a64523532091a98f48d4c9a36a65113533085a99a40d4cca06a66103533a7da99c3cd4c1aa68609534302a9a18054d0c1a9686094b4302a5a18052d0c428686114343169da18a4ed0c4276863933431a99a18c4cd0c9a46864923432291a19048d0c7a4686551b43288da19346d0cb226865513432889a19942d0cc216866503433a7da19d3cd0c22b666095b3302ad998056ccc42a6661d53330ca9998554ccc4a9666214b330ea5998652ccc2a966631433316a1998950ccc6a7666313b33269999924cccc8a6666592b332895999748cccb246665123333289999844cccda16667503333881999b40ccc22c6460d632304b1918158c8c02c646255b2310ad918756c8c32b646155b2318a9918b54c8c52a6462553231aa5918c52c8c5296463d43231ca1918d50c8c9a7646493b23229d91904ec8c7a76465d33232c9991954cc8ca26646612b232e95919848c8cba4646691b23328d919a44c8cca2646750b233885919e40c8cea064611731306b989815cc4c02e626156b1308b589835ac4c12d626056b1300b5898858c4c3ac6261963130ab1898358c4c62b6262d5b1314ad898956c4c42b6263953131aa9898c54c4c8296263d4b131ca5898d52c4c62962649431322a1899050c4caa7626513b13269d89924ec4cc266265d33132c9989994ac4cd246266523133091899b46c4cd23626651b133a89899c44c4cda2626790b133e8189855cc0c22e60609730302b981805cc0c3ad606196b030ab581845ac0c1ad606096b0302b5818858c0c3ac6061963030ab1818c56c0c5ab6064153031ea9818d54c0c8a9606414b031ea5818e52c0c6a96064d430324a1819150c0c828606593b032a9d81944ec0c9a7606692b03329581984ac0cd24606652303388d819b46c0cd236067513033889819f42c0cf216067d03033c81818c5cbcc5ae5e62972f312b9798e5abcc6ad5e6316af316b5798a5abcc7ac5e63962f31ab1798c58bcc92b5e6455af320ad798f56bccaaa5e65152f326a9799752bccb295e6554af328a5799352bccba85e65942f32aa179994ebccc275e67132f33699799d4abcce255e67522f33e8d799e46bccfa25e67912f3408579935ab8c92d5c6456ae32cb1719558b8ca2c5c64d62e32ead719656b8caab5c66552e330a9719a52b8cca95c6614ae338a1719b50b8cd285c6753ae3389d719b4eb8cfa65c67932e33e9571a046b8d0a25c68112e32eb1699658b4caac5a65162d330ad699756b4cd2a5a66552d330a9699a52b4cca95a67142d336a1699d4eb4ce275a67d32d33c9969a146b4d0235a68512d332ad619856b0cdaa5866952c332a9619c52b0cda9586694ac33aa1619c50b0cfa7586793ac3409561a048b0d0a35867552b338a9599b54accea9566714ab33ea1599e50accfa7566793ab3409959a14aacd0255668522b3448d599f52a8cf295467d42a33ca151a14ca8d1255468922a3409d49a14ca4d1255268d2293449149a14ea0d0275068d3283449941a44aa0d1a55068d2283489939a34c9cd2254e61e02068081602048080e02028080602008082dfa0a7e825fa087e81dfa067e815fa047e80dfa027e805fa117c841f20f7c839f20d7c831f20b7c829f2167a855ea147a84dea127a845ea107a83dea1a78865e2187885de21678875da1c7686dda1f74879d22272885ca2072895c2247088dc22270899ba256e891ba276c899b22a6a8a5aa286a8ada22a688a5a22c668ad9a2e648b5922c648b98a2d628b9822d609015fa8674c15d30474c0dd30274c05d30a72c25cb0872c1dcb0672c41c30f70c39c30d70c31c30b70c49bb116ec41bb176cc59b3156cc51b3196ac61ab1b68c69a31f66c799b1d66c81932262c858b2360c8983265ec957b275cc9973285ac9d6b2958ca55b2954cf1ddbba7

private def chunk0_b161 : List Record := records 48 0x674c15d30474c0dd30274c05d30a72c25cb0872c1dcb0672c41c30f70c39c30d70c31c30b70c49bb116ec41bb176cc59b3156cc51b3196ac61ab1b68c69a31f66c799b1d66c81932262c858b2360c8983265ec957b275cc9973285ac9d6b2958ca55b2954cf1ddbba7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b161 : chunk0_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk0_b161 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b161 : accumulate 1391589238 4194304 chunk0_b161 0 = state0_b161 := by
  decide +kernel

private def chunk1_b161 : List Record := records 48 0x53e42cf50abd428f509bd424f508bd420f507bd434f10cbc430f10bbc42cf10ebb438ed0dbb43ee90f3a444e510b9440e512b8448e111b8444e1133744add123744ed91336454d514b5450d515b4454d114b4458cd15b345cc916b2458c9173145ac5173045ac1202bf5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b161 : chunk1_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk1_b161 state0_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b161 : accumulate 1391589238 4194304 chunk1_b161 state0_b161 = state1_b161 := by
  decide +kernel

private def chunk2_b161 : List Record := records 48 0xfa9546794aa33ea1519e50a8d0a6546892aa3449151a04ea4d0a6526892a93469149a248a4d0a7506813a83469941a24ca0d2255068d2a83469141a44c9cd1a64e6912a730f01034040b010240407010140403010040416fd053f412fd043f40efd033f40afd023f406fd013f402fd08be420f907be41cf906be418f905be4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b161 : chunk2_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk2_b161 state1_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b161 : accumulate 1391589238 4194304 chunk2_b161 state1_b161 = state2_b161 := by
  decide +kernel

private def chunk3_b161 : List Record := records 48 0x2cb1699558b4ca2c5a6615ad32ead699a54b4ccaa5a66152d334a5699952b4ce285a66d42d33a9d699c4eb4cfa65a67932d3428d69a046b4d0a25a6655ac330ad619b54b0cd2a5866552c338a5619b52b0cd295867542c338a1619f4eb0cf27586812ac3409161a146b0ceaa5667152b336a9599d52acce295667d42b33ca1599f4eaccf275668132b3429559a04aacd0a4566891ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b161 : chunk3_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk3_b161 state2_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b161 : accumulate 1391589238 4194304 chunk3_b161 state2_b161 = state3_b161 := by
  decide +kernel

private def chunk4_b161 : List Record := records 48 0x2ea5799652bccaa95e6514af326a5799750bccb285e65542f3329d79984ebcce265e66d32f33a95799c4abccea45e67d1af33c8d799f44bccf225e6810af326b571925ab8c8ad5c65962e32ab1719458b8c9ac5c65d5ae32cad719556b8ccaa5c66152e334a5719952b8cc295c67142e336a1719a50b8cea75c6713ae3369d719f4cb8cf265c67d2ae3408d71a144b8d0225c65d62d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b161 : chunk4_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk4_b161 state3_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b161 : accumulate 1391589238 4194304 chunk4_b161 state3_b161 = state4_b161 := by
  decide +kernel

private def chunk5_b161 : List Record := records 48 0x1aa9819152c0c8296063d4b031ca5818d52c0c9a860649430322a1819050c0cb27606553b03289d81934ec0cd25606652b033095819a48c0cca4606711b03368d819a46c0cea26067113033e85819e42c0cfa060679030318b9798b5cbcc52e5e62572f31cb5798d5abcc62d5e62d6af314b5798f58bcc72c5e63562f318b1799256bcc8ab5e6415af31ead799554bcca2a5e64d52f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b161 : chunk5_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk5_b161 state4_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b161 : accumulate 1391589238 4194304 chunk5_b161 state4_b161 = state5_b161 := by
  decide +kernel

private def chunk6_b161 : List Record := records 48 0x18a9899052c4c7a9626394b131aa5898c52c4c92862645431320a189954ec4ca276264d3b13249d89984cc4cba66265933133295899a48c4cca4626612313368d899a46c4cca36267513133889899b44c4cf216267d03130ab981845cc0c12e60605730300b981875ac0c32d606156b0308b581835ac0c12d606056b0310b1818758c0c32c60615630318ad818b56c0c82a6063d5303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b161 : chunk6_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk6_b161 state5_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b161 : accumulate 1391589238 4194304 chunk6_b161 state5_b161 = state6_b161 := by
  decide +kernel

private def chunk7_b161 : List Record := records 48 0x18a5918a52c8c7a86463943231aa191934ec8c927646453b23209d918f4ec8cba66465933232a9991944cc8cc256465d2b233091919748c8cd23646651b233489919944c8cea1646710b233c81919d40c8c22e6260d731302b989805cc4c2ad626116b1306b589825ac4c0ad626016b1310b1898758c4c32c62615631306b1898c56c4c5ab626295b1312ad898856c4c72a626355313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b161 : chunk7_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk7_b161 state6_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b161 : accumulate 1391589238 4194304 chunk7_b161 state6_b161 = state7_b161 := by
  decide +kernel

private def chunk8_b161 : List Record := records 48 0x3a79a18456ccc12b666055b3300ad998854ccc3aa6661953330aa9998952ccc4296661d4b330ca5998552ccc6286662d433312a1998d4eccc6276664d3333249999914ccccb25666512b332e91999648ccca246666513333089999b42cccea06667103333681998458c8c1ac64609632302b1918058c8c4ab646215b230ead918656c8c2ab64631532316a9918a54c8c4aa646354b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b161 : chunk8_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk8_b161 state7_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b161 : accumulate 1391589238 4194304 chunk8_b161 state7_b161 = state8_b161 := by
  decide +kernel

private def chunk9_b161 : List Record := records 48 0x1a99a98c4cd4c8a56a63d2b531c95a99248d4c8a46a64123531e91a99346d4ca226a6610b533481a99940d4cc206a674fb533879a98354d0c12a68605534300a9a18352d0c129686054b4300a5a18850d0c2286862d3b43149da1884ed0c7266863533431899a19348d0c9246864523432091a18f48d0caa3686511b43268da19644d0caa26865113433285a19842d0cca068674fb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b161 : chunk9_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk9_b161 state8_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b161 : accumulate 1391589238 4194304 chunk9_b161 state8_b161 = state9_b161 := by
  decide +kernel

private def chunk10_b161 : List Record := records 48 0x295b98548dcc0246e6251b73108db98646dcc6226e62113732085b98d42dcc8206e65cfb73287db9963cdccc9d6e668e373346db99936dcc0a66c60133631095b1874ad8c2a56c6112b630c91b18a46d8c6a26c63113632485b19042d8c9206c6450363307db1983cd8cd9d6c664eb6300a9a98252d4c0296a611435306a1a98250d4c0a86a6293b53129da9884ed4c3276a6153b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b161 : chunk10_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk10_b161 state9_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b161 : accumulate 1391589238 4194304 chunk10_b161 state9_b161 = state10_b161 := by
  decide +kernel

private def chunk11_b161 : List Record := records 48 0x224dd99026ecc79376610fba3007dd1853ce8c21e74628eba31275d1873ae8c61c74628e3a31a6dd18b36e8c79a74634d3a31e61d1942ce8ca15746110b930285c98042e4c1a07260903931c7dc98a3ee4c71e72634f3932475c9913ae4c79d7264ce393246dc99534e4ca1a72650cb93048dc18046e0c3a27060d13830489c18a42e0c4a1706210b83227dc19838e0cc1a706112b73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b161 : chunk11_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk11_b161 state10_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b161 : accumulate 1391589238 4194304 chunk11_b161 state10_b161 = state11_b161 := by
  decide +kernel

private def chunk12_b161 : List Record := records 41 0x7214b0048186ae04a1a64dc47a85ad84ca55ed041ac5ad04ea35ecc4fa160c8462b5cc84e2b5abc542956b0472b8446173f22eb9f91660f889b5744041403001df98106fcc10d7c6104be30e21f18026f4c0927a61883d30c39e98030f0c29578614a3c31849e18c20f0c21c7660ce3b3066dd98734ecc3197663cbbb31e59d98e2cecc894766489bb3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b161 : chunk12_b161.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b161 : ℕ := eval% accumulate 1391589238 4194304 chunk12_b161 state11_b161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b161 : accumulate 1391589238 4194304 chunk12_b161 state11_b161 = state12_b161 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b161 :
    records 617 input161 = chunk0_b161 ++ (chunk1_b161 ++ (chunk2_b161 ++ (chunk3_b161 ++ (chunk4_b161 ++ (chunk5_b161 ++ (chunk6_b161 ++ (chunk7_b161 ++ (chunk8_b161 ++ (chunk9_b161 ++ (chunk10_b161 ++ (chunk11_b161 ++ (chunk12_b161)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid161 : (records 617 input161).all (valid 7) = true := by
  rw [partition_b161]
  simp only [List.all_append, valid0_b161, valid1_b161, valid2_b161, valid3_b161, valid4_b161, valid5_b161, valid6_b161, valid7_b161, valid8_b161, valid9_b161, valid10_b161, valid11_b161, valid12_b161, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b161 : state12_b161 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered161 :
    accumulate 1391589238 4194304 (records 617 input161) 0 = mask 4194304 := by
  calc
    accumulate 1391589238 4194304 (records 617 input161) 0 = state12_b161 := by
      rw [partition_b161, accumulate_append, edge0_b161, accumulate_append, edge1_b161, accumulate_append, edge2_b161, accumulate_append, edge3_b161, accumulate_append, edge4_b161, accumulate_append, edge5_b161, accumulate_append, edge6_b161, accumulate_append, edge7_b161, accumulate_append, edge8_b161, accumulate_append, edge9_b161, accumulate_append, edge10_b161, accumulate_append, edge11_b161, edge12_b161]
    _ = mask 4194304 := lastMask_b161

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage161 (q : ℕ) (lo : 1391589238 ≤ q) (hi : q < 1395783542) :
    Reach weight (range 132) 7 q :=
  certificate 1391589238 4194304 617 input161 witnessValid161 witnessCovered161 q lo hi

private def input162 : ℕ := 0x34a158c240cb07422d12e722451ac72250f316e248fb46a2411326a2093b26823d4306825142f6825142e68268fb26624152d6629532c602993ab6022c6c921e4a410d311c8b9d8a4514c322eaa091d5af489b478431b3b224ddc91f6ae08004806001403021df9810afcc28c7c6085be30a25f18126f4c2127a60893d30241e98a1cf4c38e7a608bbc30a55e1842af0c4137863093c31649e18d22f0c09c76624cbb31e55d98e2aecc91476644a3b3244dd9853ee8c21f74618f3a30679d1823ce8c49d74620eba31871d18a38e8c71b74634dba3186dd18f34e8c8197463ccba31c65d1952ee8c99774650b3a30885c98540e4c61f72634f3932675c98f3ae4c91c72648db932c69c99434e4cb9972654cb93088dc18146e0c0237061913831885c18a42e0c4217063903831881c18b40e0c99f70648fb83227dc1943ce0c99e70648f3832e75c1963ae0cc1c7060133730e91b98448dcc3a36e6151b732085b98f42dcc6a16e64503732081b98f40dccb1f6e65cf3732c79b99a3adccc1d6e668e373346db9864cd8c1a66c60133630a95b18a48d8c4a46c6212363188db18b46d8c7226c63513631889b19242d8c8a16c64903633279b1983cd8cd9d6c668eb633671b18252d4c3a86a61943530aa1a98450d4c1a86a6253b53109da9874ed4c7266a63533532495a9914ad4c7a56a64923532091a98f48d4ca236a6451b532c89a99444d4cc216a66903533a7da99c3cd4c1aa68605534306a5a18252d0c0a9686014b4312a1a18650d0c2a86862d3b43149da1894ed0c4276864133431c99a18d4cd0c9a5686492b432095a18f4ad0c9a46864523432c8da19546d0ca236864d1b432a89a19942d0cc2168674fb433a79a18556ccc22b6660d5b3304ad998156ccc02b66625533310a9998754ccc32a66615533308a9998a52ccc329666154b3316a1998a50ccc8276663d3b331c9d998d4eccc6276664d3333249999914ccccb25666552b33289599934acccba46665923332a91999448cccc236665d1b333289999844cccda16667503333881999e3eccc02e646096b2302b5918658c8c2ac64611632306b1918258c8c0ac64601632312ad918656c8c2ab64631532316a9918a54c8c4aa646394b231aa5918c52c8c5a96463d4323269d91924ec8cba66465933232a9991944cc8cc256465d2b233091919a46c8cca36467113233689919a44c8cea1646710b233e81919e40c8c22e62609731302b989805cc4c32d626156b1308b589835ac4c12d626056b1300b5898758c4c32c62615631308b1898c56c4c5ab626295b1312ad898d54c4c62a626414b131ea5898e52c4c9a862649431322a1899050c4c7a8626553b13289d89934ec4cc266265d3313329589984ac4cd24626612313388d899b46c4cd236267513133889899e42c4cf206261973030ab981845cc0c1ae60605730300b981885ac0c3ad606196b030ab581845ac0c1ad606096b0316b1818a58c0c4ac6062163030eb1818658c0c6ab606315b0316ad818a56c0c82a6063d53031ca9818d54c0c8a9606414b031ea5818e52c0c9a860649430322a181974ec0cb27606553b03289d81984cc0cca56066923033291819c46c0cda36067513033889819f42c0cf216067d030318b9798b5cbcc52e5e6396af31ab5798c5abcc5ad5e64162f31eb1798e58bcc6ac5e64d5af324ad799156bcc82b5e63d5af32ca9799554bcca2a5e64d52f32ea5799652bccaa95e6514af330a1799750bccd275e6653af3309d799c4cbccda65e6752af33895799d48bccfa35e6791af33e89799e44bcd0215e6516ae326b571925ab8c8ad5c65d62e32cb1719558b8ca2c5c64d62e330ad719756b8cd2a5c66552e330a9719a52b8cca95c67142e336a1719a50b8cea75c6713ae33e99719e4cb8d0235c68512e34089719758b4cb2c5a65562d328b1699856b4cd2a5a66552d336a5699a52b4cca95a67542d338a1699b50b4cea75a67d32d33c9969a048b4d0a35a6811ad34289699a56b0ccab586615ac338a9619b54b0cd2a586714ac336a5619d50b0ce285867d3ac33c9d61a04ab0d0a45868122c3428d619d54acce2a566754ab338a5599f50accf285667d3ab3409959a14aacd0a4566891ab33ea5519e52a8cfa8546813aa3429951a24aa8d1a45468922a3409d49a24ca4d0a65268d2a93449549a348a4d124526853a83469941a24ca0d2255068d2a83469141a44c9cd1a64e6912a73110103c040d0102c04090101c04050100c040101063f416fd053f412fd043f40efd033f40afd023f406fd08be420f907be41cf906be418f905be414f90bbd42cf50abd428f509bd424f508bd420f507bd434f10cbc430f10bbc43ced0ebb438ed0dbb43ee90f3a444e510b9440e512b8448e111b8444e1133744add123744ed91336456d51535452d51435456d11534452d116b3458cd15b345cc916b2458c9173145ac5173045ac12028774c19d30574c11d30374c09d30b72c29cb0972c21cb0772c19cb1070c3dc30e70c35c30c70c4dbb126ec45bb176cc59b3156cc65ab186ac6da31a68c7d9b1e66c759b2064c898b2162c91832360c8983275ec997b255eca173275cc9973285ac9d6b2958ca55b2954cf5de3bb7

private def chunk0_b162 : List Record := records 48 0x574c11d30374c09d30b72c29cb0972c21cb0772c19cb1070c3dc30e70c35c30c70c4dbb126ec45bb176cc59b3156cc65ab186ac6da31a68c7d9b1e66c759b2064c898b2162c91832360c8983275ec997b255eca173275cc9973285ac9d6b2958ca55b2954cf5de3bb7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b162 : chunk0_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk0_b162 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b162 : accumulate 1395783542 4194304 chunk0_b162 0 = state0_b162 := by
  decide +kernel

private def chunk1_b162 : List Record := records 48 0x51ea137a849ea117a841ea0f7a869e21978861e21778879da1d76871da1b7687dd21e74889ca2172881ca2570891c22370889c2266e895ba246e89db2266c8adaa2a6a8a5aa286a8ada22a688a5a22d668b19a2b668b9922d648b1922e628b58a2e608b5824050ee9833a6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b162 : chunk1_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk1_b162 state0_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b162 : accumulate 1395783542 4194304 chunk1_b162 state0_b162 = state1_b162 := by
  decide +kernel

private def chunk2_b162 : List Record := records 48 0x11a45468922a3409d49a24ca4d0a65268d2a93449549a348a4d124526853a83469941a24ca0d2255068d2a83469141a44c9cd1a64e6912a73110103c040d0102c04090101c04050100c040101063f416fd053f412fd043f40efd033f40afd023f406fd08be420f907be41cf906be418f905be414f90bbd42cf50abd4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b162 : chunk2_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk2_b162 state1_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b162 : accumulate 1395783542 4194304 chunk2_b162 state1_b162 = state2_b162 := by
  decide +kernel

private def chunk3_b162 : List Record := records 48 0x34a9699954b4cda95a6694ad332a5699d50b4ce285a66d42d33a9d699f4cb4cf265a68122d3428d69a046b4d0a25a6695ac332ad619856b0ce2a5866d52c334a9619c52b0cda95867542c338a1619f4eb0cf27586812ac3429161a048b0d0a35867552b338a9599d52acce295667d42b33ca1599f4eacd026566852ab3429159a246accfa9546794aa33ea151a04ea8d0a6546892aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b162 : chunk3_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk3_b162 state2_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b162 : accumulate 1395783542 4194304 chunk3_b162 state2_b162 = state3_b162 := by
  decide +kernel

private def chunk4_b162 : List Record := records 48 0x2aa5799452bccc285e65d42f3349d79994ebccc275e67132f33699799d4abcce255e67522f33e8d799e46bccfa25e67912f3408579945ab8c9ad5c6496ae322b5719758b8cb2c5c65562e328b1719358b8cc2b5c65d5ae334a9719954b8cc2a5c6694ae332a5719c50b8cda85c66942e33a9d719c4eb8cfa65c67932e3408d71a144b8d0225c65d62d32cb1699558b4ca2c5a6615ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b162 : chunk4_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk4_b162 state3_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b162 : accumulate 1395783542 4194304 chunk4_b162 state3_b162 = state4_b162 := by
  decide +kernel

private def chunk5_b162 : List Record := records 48 0x20a9818f54c0c72a60635530322a5819052c0c7a9606394b0326a1819250c0c8a86065d3b032c9d81954ec0ca276066133033295819a48c0cca4606711b03368d819d44c0ce226067d0b033c85819f40c0c62e5e62d72f314b9798e5abcc6ad5e6316af316b5799058bcc7ac5e63962f31ab1799356bcc92b5e6455af320ad798f56bccb2a5e65552f328a9799354bccba95e6594af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b162 : chunk5_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk5_b162 state4_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b162 : accumulate 1395783542 4194304 chunk5_b162 state4_b162 = state5_b162 := by
  decide +kernel

private def chunk6_b162 : List Record := records 48 0x18a9899052c4c7a9626394b1326a1899250c4c8a86264143131ea189954ec4ca276264d3b13309989974cc4cca5626612b133491899848c4ce236266d1b13348d899d44c4ce22626790b133c8189865cc0c2ae60611730306b981815cc0c02e606216b030eb581865ac0c2ad606116b0306b581825ac0c5ac60629630312b1818858c0c3ac6061963031aad818c56c0c5ab606295b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b162 : chunk6_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk6_b162 state5_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b162 : accumulate 1395783542 4194304 chunk6_b162 state5_b162 = state6_b162 := by
  decide +kernel

private def chunk7_b162 : List Record := records 48 0xaad918c54c8c5aa64629532312a9918e52c8c6a9646314b2316a5918f50c8c9a7646493b232e9991964cc8caa6646513323309591974ac8cc24646691b23328d919c44c8cda26466913233a85919c42c8cfa064679032308b989825cc4c0ae6260173130cb589855ac4c22d6260d6b1304b589815ac4c02d6261d63130cb1898558c4c22c626315b1316ad898a56c4c4ab626355313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b162 : chunk7_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk7_b162 state6_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b162 : accumulate 1395783542 4194304 chunk7_b162 state6_b162 = state7_b162 := by
  decide +kernel

private def chunk8_b162 : List Record := records 48 0xad998954ccc42a6661d53330ca9998554ccc22a666294b330ca5998552ccc5a8666294333209d998f4eccc727666353b33189d99934cccc9266664533332c9599954accca256664d2b332e91999648cccaa4666512333308d999746cccca26666113333685999d40ccce2066678fb3300b991825ac8c0ad6461963230ab1918458c8c1ac64609632302b1918058c8c4ab646195b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b162 : chunk8_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk8_b162 state7_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b162 : accumulate 1395783542 4194304 chunk8_b162 state7_b162 = state8_b162 := by
  decide +kernel

private def chunk9_b162 : List Record := records 48 0x1e95a99248d4c8246a63d2353288da99146d4cb226a65113533085a99a40d4ce9f6a670f35306a9a18154d0c1a9686094b4302a5a18052d0c4a86861943430aa1a18b4ed0c527686253b43109da1904cd0c7266863533432695a1924ad0c8256863d2b432691a19148d0cb23686551b43288da19346d0caa2686650b433085a19d3ed0ce9e686155b3308ad998356ccc12b666055b33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b162 : chunk9_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk9_b162 state8_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b162 : accumulate 1395783542 4194304 chunk9_b162 state8_b162 = state9_b162 := by
  decide +kernel

private def chunk10_b162 : List Record := records 48 0xe8db98546dcc8216e63d0b731a85b99140dcc8206e63d03732c7db9973cdccb1e6e668eb733075b99a38dccd1b6e61933630699b1804cd8c2a56c62923631291b18848d8c6236c62d1b631c89b18d44d8c6226c6490b632285b19240d8cc9e6c660f3633675b19a3ad8cd9c6c6094b530ea1a98650d4c2a86a611435306a1a9894ed4c4276a61d3b531c99a98d4cd4c9256a6452b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b162 : chunk10_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk10_b162 state9_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b162 : accumulate 1395783542 4194304 chunk10_b162 state9_b162 = state10_b162 := by
  decide +kernel

private def chunk11_b162 : List Record := records 48 0x1275d1883ae8c61c74628e3a31c6dd18d36e8c61b7463cd3a32065d18f32e8c71974654bba3265dd1942ce8c221726150393187dc98d3ce4c99d7263ceb932471c99236e4cb1a72650d3932e65c99532e4c223706051b83008dc18644e0c621706290b831085c18e40e0c6207062d0383267dc1923ee0c89f70650f3832679c1923ce0cb9d70658eb833071c1804cdcc3a46e6112373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b162 : chunk11_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk11_b162 state10_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b162 : accumulate 1395783542 4194304 chunk11_b162 state10_b162 = state11_b162 := by
  decide +kernel

private def chunk12_b162 : List Record := records 48 0x1450b9a09a3ec9989054b598a54cb180a64ead808b1b24879290434c4722e762914530c8baa824756bd226d1e10c6cec89377247dab82001201800500c0877e6042bf30a31f18216f8c2897c6049bd30849e98224f4c0907a62873d30e39e9822ef0c29578610abc3104de18c24f0c592786348bc30271d98932ecc79576638abb32451d99128ecc91376614fba3087dd1863ce8c19e74608f3a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b162 : chunk12_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk12_b162 state11_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b162 : accumulate 1395783542 4194304 chunk12_b162 state11_b162 = state12_b162 := by
  decide +kernel

private def chunk13_b162 : List Record := records 10 0x1a50ac61206583a116897391228d639128798b71247da35120899351049d93411ea1834128a17b41

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b162 : chunk13_b162.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b162 : ℕ := eval% accumulate 1395783542 4194304 chunk13_b162 state12_b162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b162 : accumulate 1395783542 4194304 chunk13_b162 state12_b162 = state13_b162 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b162 :
    records 634 input162 = chunk0_b162 ++ (chunk1_b162 ++ (chunk2_b162 ++ (chunk3_b162 ++ (chunk4_b162 ++ (chunk5_b162 ++ (chunk6_b162 ++ (chunk7_b162 ++ (chunk8_b162 ++ (chunk9_b162 ++ (chunk10_b162 ++ (chunk11_b162 ++ (chunk12_b162 ++ (chunk13_b162))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid162 : (records 634 input162).all (valid 7) = true := by
  rw [partition_b162]
  simp only [List.all_append, valid0_b162, valid1_b162, valid2_b162, valid3_b162, valid4_b162, valid5_b162, valid6_b162, valid7_b162, valid8_b162, valid9_b162, valid10_b162, valid11_b162, valid12_b162, valid13_b162, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b162 : state13_b162 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered162 :
    accumulate 1395783542 4194304 (records 634 input162) 0 = mask 4194304 := by
  calc
    accumulate 1395783542 4194304 (records 634 input162) 0 = state13_b162 := by
      rw [partition_b162, accumulate_append, edge0_b162, accumulate_append, edge1_b162, accumulate_append, edge2_b162, accumulate_append, edge3_b162, accumulate_append, edge4_b162, accumulate_append, edge5_b162, accumulate_append, edge6_b162, accumulate_append, edge7_b162, accumulate_append, edge8_b162, accumulate_append, edge9_b162, accumulate_append, edge10_b162, accumulate_append, edge11_b162, accumulate_append, edge12_b162, edge13_b162]
    _ = mask 4194304 := lastMask_b162

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage162 (q : ℕ) (lo : 1395783542 ≤ q) (hi : q < 1399977846) :
    Reach weight (range 132) 7 q :=
  certificate 1395783542 4194304 634 input162 witnessValid162 witnessCovered162 q lo hi

private def input163 : ℕ := 0x430a56320149d7b8138995381388183611e95933132a163313e858b213c997311489572f124ae111057088b2b8247563f2041201830cfcc1847e60823f31029f18712f8c2897c6009bd30a49e98424f4c3117a6148bd30c3de98b1cf4c30e7a62c6bd3105de1892cf0c2167862c9bc30871d98138ecc29b76634c3b3205dd9912aecc89376618fba30a7dd1843ce8c19e74630eba31675d18a3ae8c71b74630dba32465d19032e8c89874654bba3285dd1942ce8c69f72650e393286dc99534e4c223706091b831885c18a42e0c4a1706390383267dc1923ee0c89f70654f3832a75c19838e0c0a66e6052b730e91b98448dcc1246e62d1b73108db98b44dcc8216e63d0b731c85b99340dcc9206e64103732e7db9953edccb9e6e658f3733475b9993adccc1d6e668db730c99b1834cd8c0a66c6212b630c95b18b48d8c5246c62523631091b18d46d8c5a36c64113631e89b18e44d8c6a26c64d0b632285b19640d8cc9e6c660f3633675b18254d4c0aa6a6054b5310a1a98750d4c3286a615435308a1a98350d4c5a76a6253b53109da9874ed4c9256a6452b532691a99148d4c8246a63d2353288da99346d4cb226a6610b533481a99940d4c1aa68605534300a9a18652d0c2a96860d4b4300a5a18950d0c3a8686154343169da18a4ed0c8a66864133432695a19348d0c8a4686511b432e89a19644d0caa2686690b433681a19a40d0ce9f686155b3306ad998156ccc02b6662153330ea9998654ccc2aa6662d4b3314a5998952ccc4296661d4b330ca5998d50ccc5a86663d3b331a9d99944cccc9a66665d2b332c9599954accca256665d23332c91999448cccc236665d1b333489999944cccc226666d0b333485999e3eccc0ae64601732306b591825ac8c0ad646016b230cb1918558c8c1ac64609632302b1918b56c8c52b646255b2310ad918756c8c32b64631532316a9918a54c8c729646314b2316a5919050c8c7a86464d3b23249d91914ec8cba66465933232a9991944cc8cca4646612323328d919c44c8cda26466913233a85919f40c8cf2064615731306b989805cc4c3ad626196b130ab589845ac4c1ad626096b1302b5898858c4c3ac6261963130ab1898c56c4c5ab626295b1320a9898f54c4c6aa626414b131ea5898e52c4c6a96264d431324a1899150c4c828626593b132a9d89944ec4c9a7626613313349589994ac4cd24626652313388d899b46c4cd236267513133889899f42c4cf216267d03133c8189875cc0c32e60611730306b981825cc0c0ae606256b0310b581875ac0c32d606156b0308b5818b58c0c52c60625630310b1818758c0c72b606355b0318ad818b56c0c8aa6064153031ea9818e54c0c6aa606494b0322a5819052c0c7a960651430326a1819250c0cba7606553b03289d81994cc0cd25606652b033691819a48c0cca4606751b03388d819b46c0cea26067d0b033c85818e5cbcc6ae5e63172f316b9798a5cbcc72d5e6356af318b5799058bcc7ac5e63962f31ab1799356bcc92b5e6455af320ad799754bccb2a5e65552f328a9799752bccb295e6554af328a5799850bccba85e6693af3329d79984ebccea65e67132f33699799d4abccea45e67d1af33c8d79a042bcc9ad5c6496ae32eb1719658b8caac5c65162e330ad719756b8cd2a5c66552e330a9719a52b8cca95c67142e336a1719d4eb8ce275c67d32e33c9971a146b8d0235c68512e32eb1699658b4caac5a65162d330ad699a54b4ccaa5a66d4ad334a5699952b4cea85a67142d336a1699d4eb4cfa65a6812ad3409169a146b4d0235a68512d334ad619956b0cc2b5867152c336a9619a54b0ce295866d4ac33aa1619f4eb0cf27586812ac3429161a048b0d0a35867552b338a9599d52accf285668532b3409959a14aacd1245668522b3448d599f52a8cf29546813aa3429951a24aa8d1a45468922a3409d49a24ca4d1a5526892a93469149a248a4d0a75068d3283449941a44aa0d1a5506953273489939a44a9cc4c04110103c040d0102c04090101c04050100c040101063f416fd053f412fd043f40efd033f40afd023f424f908be420f907be41cf906be418f905be42ef50b3d42af50a3d426f5093d422f5083d434f10cbc430f10bbc43eed0f3b43aed0e3b436ed103a43ee90f3a444e510b944ae11238446e1133744add123744ed91336456d51535452d51435456d11534452d116b3458cd15b345cc916b2458c9173145ac517b045cc12028874c1dd30674c15d30474c0dd30c72c2dcb0a72c25cb0872c1dcb1170c41c30f70c39c30d70c31c3136ec49bb176cc59b3156cc65ab1b68c69a31f66c799b1d66c85932064c898b2162c91832360c8983275ec997b285cc9d73265cca16b2958ca55b2954cf5de3bb7

private def chunk0_b163 : List Record := records 48 0x874c1dd30674c15d30474c0dd30c72c2dcb0a72c25cb0872c1dcb1170c41c30f70c39c30d70c31c3136ec49bb176cc59b3156cc65ab1b68c69a31f66c799b1d66c85932064c898b2162c91832360c8983275ec997b285cc9d73265cca16b2958ca55b2954cf5de3bb7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b163 : chunk0_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk0_b163 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b163 : accumulate 1399977846 4194304 chunk0_b163 0 = state0_b163 := by
  decide +kernel

private def chunk1_b163 : List Record := records 48 0x5dea167a855ea147a84dea127a845ea107a869e21978861e2177887dda1e76875da1c7686dda207487dd21e74889ca2172895c2247088dc2266e895ba246e89db2266c8adaa2a6a8a5aa286a8ada22a688a5a22d668b19a2b668b9922d648b1922e628b58a2f608b982405

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b163 : chunk1_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk1_b163 state0_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b163 : accumulate 1399977846 4194304 chunk1_b163 state0_b163 = state1_b163 := by
  decide +kernel

private def chunk2_b163 : List Record := records 48 0x1f52a8cf29546813aa3429951a24aa8d1a45468922a3409d49a24ca4d1a5526892a93469149a248a4d0a75068d3283449941a44aa0d1a5506953273489939a44a9cc4c04110103c040d0102c04090101c04050100c040101063f416fd053f412fd043f40efd033f40afd023f424f908be420f907be41cf906be418f905be4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b163 : chunk2_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk2_b163 state1_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b163 : accumulate 1399977846 4194304 chunk2_b163 state1_b163 = state2_b163 := by
  decide +kernel

private def chunk3_b163 : List Record := records 48 0x428d71a046b8d0a25c65d62d32cb1699558b4ca2c5a6615ad334a9699954b4cda95a6694ad332a5699d50b4ce285a66d42d33a9d699f4cb4d0255a68122d3428d69a046b4d0a25a6695ac332ad619856b0ce2a5866d52c334a9619c52b0cda95867542c33e9d619e4eb0d0255868522c3409161a146b0ceaa5667152b33aa5599e50acd0a65668132b3429559a248acd0a4566891ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b163 : chunk3_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk3_b163 state2_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b163 : accumulate 1399977846 4194304 chunk3_b163 state2_b163 = state3_b163 := by
  decide +kernel

private def chunk4_b163 : List Record := records 48 0x20b1798f58bcc72c5e63562f326ad799256bcc8ab5e6415af32ea9799654bccaaa5e65152f32ea5799652bccaa95e6514af330a1799750bccd275e6653af3309d799d4cbcce265e66d32f33a95799d48bccfa35e6791af3408579935ab8c92d5c65d62e32cb1719558b8ca2c5c6615ae32ead719a54b8ccaa5c66152e334a5719952b8ce285c66d42e33a9d719c4eb8cfa65c67932e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b163 : chunk4_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk4_b163 state3_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b163 : accumulate 1399977846 4194304 chunk4_b163 state3_b163 = state4_b163 := by
  decide +kernel

private def chunk5_b163 : List Record := records 48 0xeb581865ac0c2ad606116b0316b1818a58c0c4ac6062163030eb1818e56c0c6ab606315b0316ad819154c0c82a6063d53031ca9818d54c0c929606454b0320a5818f52c0ca286064d430324a181974ec0caa7606513b033299819a4ac0cca56066d23033491819948c0cea3606711b03368d819d44c0cfa1606790b031cb9798d5cbcc62e5e62d72f314b9798e5abcc6ad5e6316af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b163 : chunk5_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk5_b163 state4_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b163 : accumulate 1399977846 4194304 chunk5_b163 state4_b163 = state5_b163 := by
  decide +kernel

private def chunk6_b163 : List Record := records 48 0x8b589835ac4c12d626056b1310b1898758c4c32c62615631318ad898b56c4c52b6264153131ea9898d54c4c8296263d4b131ca5898d52c4c9a862649431322a1899050c4cb27626553b13289d89934ec4cc26626692b133295899a48c4cca4626711b13368d899a46c4cea26267113133e85899e42c4cfa06267903130eb981865cc0c22e6060d730304b981815cc0c4ad606216b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b163 : chunk6_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk6_b163 state5_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b163 : accumulate 1399977846 4194304 chunk6_b163 state5_b163 = state6_b163 := by
  decide +kernel

private def chunk7_b163 : List Record := records 48 0x3c7d99815cc8c02e6460d6b2304b591815ac8c02d6461963230ab1918358c8c12c64605632316ad918a56c8c4ab646215b230ead918656c8c62a6462d532314a9918e52c8c6296462d4b2320a1918f50c8c9a7646493b23229d91974cc8cb266465533232899919948c8cc24646651b233889919b44c8cd22646750b233e81919e40c8c2ae6260d731300b989875ac4c32d626156b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b163 : chunk7_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk7_b163 state6_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b163 : accumulate 1399977846 4194304 chunk7_b163 state6_b163 = state7_b163 := by
  decide +kernel

private def chunk8_b163 : List Record := records 48 0x149da1914cd0c8266864d2b432691a19148d0ca236865d13432c89a19544d0cd216866d03433481a19d3ed0c2ab6660d5b3302ad998056ccc42a6661d53330ca9998554ccc5a9666294b3312a5998852ccc3a9666194b331aa1998b50ccc7a7666353b33289999934ccccba5666592b332a9599944acccba46665923332891999846cccba36666913333289999844cccda1666690b33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b163 : chunk8_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk8_b163 state7_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b163 : accumulate 1399977846 4194304 chunk8_b163 state7_b163 = state8_b163 := by
  decide +kernel

private def chunk9_b163 : List Record := records 48 0x1a8db18b46d8c8226c63d13631c89b18d44d8c9a16c6450b632c81b1993cd8cc1e6c66ceb6304a9a98154d4c0a96a62143530ea1a98650d4c2a86a611435306a1a98b4ed4c4a76a6213b530e9da9924ad4c8a56a64d23532291a99048d4c7a46a6511b53268da99644d4cc216a66903533281a98354d0c0aa6860153430ca5a18552d0c1a9686014b4312a1a18750d0c2a86862d3b43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b163 : chunk9_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk9_b163 state8_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b163 : accumulate 1399977846 4194304 chunk9_b163 state8_b163 = state9_b163 := by
  decide +kernel

private def chunk10_b163 : List Record := records 48 0x2859d18d3ee4ca1c72650db932a69c98446e0c123706310b831485c18942e0c7207064cfb83247dc1913ee0ca9e70654eb833071c1814cdcc0a56e61d23730891b98248dcc5a36e6211b731689b99042dcc7a16e6390b732681b99240dcc8206e65cfb732a7db9973cdccb1e6e668eb733275b9983adccd1b6e61933630699b1814cd8c4256c6192b631691b18a48d8c4a46c6212363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b163 : chunk10_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk10_b163 state9_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b163 : accumulate 1399977846 4194304 chunk10_b163 state9_b163 = state10_b163 := by
  decide +kernel

private def chunk11_b163 : List Record := records 48 0x7d0b16427932e622912ae5e2495c2220ae111657048eac7e40824030619f98308fcc1047e62053e30e25f18512f8c0137a61493d30849e98622f4c2917a6187bd31639e9861cf4c58d7a620bbc31259e1842cf0c59378610e3b30271d98536ecc69876640bbb32255d99126ecc31f74614fba30879d1833ce8c61d7462ceba31475d18e36e8c61b74648cba32065d19130e8ca9774650bba3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b163 : chunk11_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk11_b163 state10_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b163 : accumulate 1399977846 4194304 chunk11_b163 state10_b163 = state11_b163 := by
  decide +kernel

private def chunk12_b163 : List Record := records 6 0x430a56320149d7b8138995381388183611e95933132a16331

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b163 : chunk12_b163.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b163 : ℕ := eval% accumulate 1399977846 4194304 chunk12_b163 state11_b163

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b163 : accumulate 1399977846 4194304 chunk12_b163 state11_b163 = state12_b163 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b163 :
    records 582 input163 = chunk0_b163 ++ (chunk1_b163 ++ (chunk2_b163 ++ (chunk3_b163 ++ (chunk4_b163 ++ (chunk5_b163 ++ (chunk6_b163 ++ (chunk7_b163 ++ (chunk8_b163 ++ (chunk9_b163 ++ (chunk10_b163 ++ (chunk11_b163 ++ (chunk12_b163)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid163 : (records 582 input163).all (valid 7) = true := by
  rw [partition_b163]
  simp only [List.all_append, valid0_b163, valid1_b163, valid2_b163, valid3_b163, valid4_b163, valid5_b163, valid6_b163, valid7_b163, valid8_b163, valid9_b163, valid10_b163, valid11_b163, valid12_b163, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b163 : state12_b163 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered163 :
    accumulate 1399977846 4194304 (records 582 input163) 0 = mask 4194304 := by
  calc
    accumulate 1399977846 4194304 (records 582 input163) 0 = state12_b163 := by
      rw [partition_b163, accumulate_append, edge0_b163, accumulate_append, edge1_b163, accumulate_append, edge2_b163, accumulate_append, edge3_b163, accumulate_append, edge4_b163, accumulate_append, edge5_b163, accumulate_append, edge6_b163, accumulate_append, edge7_b163, accumulate_append, edge8_b163, accumulate_append, edge9_b163, accumulate_append, edge10_b163, accumulate_append, edge11_b163, edge12_b163]
    _ = mask 4194304 := lastMask_b163

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage163 (q : ℕ) (lo : 1399977846 ≤ q) (hi : q < 1404172150) :
    Reach weight (range 132) 7 q :=
  certificate 1399977846 4194304 582 input163 witnessValid163 witnessCovered163 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1387394934≤q) (hi : q<1404172150) :
    Reach weight (range 132) 7 q := by
  by_cases t160 : q<1391589238
  · exact coverage160 q (by omega) t160
  by_cases t161 : q<1395783542
  · exact coverage161 q (by omega) t161
  by_cases t162 : q<1399977846
  · exact coverage162 q (by omega) t162
  exact coverage163 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
