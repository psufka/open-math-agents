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

private def caps8 : List (List (Option ℕ)) := [[none,(some 147882876),none,none,none,none,none],[none,(some 147879990),(some 147882937),none,none,none,none],[none,(some 147876261),(some 147880109),(some 147883056),none,none,none],[none,(some 147868800),(some 147876609),(some 147880457),(some 147883404),none,none],[none,(some 147857569),(some 147869343),(some 147877152),(some 147881000),(some 147883947),none],[none,(some 147844490),(some 147858735),(some 147870509),(some 147878318),(some 147882166),(some 147885113)],[none,(some 147827105),(some 147847437),(some 147861682),(some 147873456),(some 147881265),(some 147885113)],[none,(some 147798076),(some 147830953),(some 147851285),(some 147865530),(some 147877304),(some 147885113)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 147755396),(some 147805885),(some 147838762),(some 147859094),(some 147873339),(some 147885113)],[none,(some 147709479),(some 147767170),(some 147817659),(some 147850536),(some 147870868),(some 147885113)],[none,(some 147639761),(some 147723724),(some 147781415),(some 147831904),(some 147864781),(some 147885113)],[none,(some 147554211),(some 147660093),(some 147744056),(some 147801747),(some 147852236),(some 147885113)],[none,(some 147468762),(some 147587088),(some 147692970),(some 147776933),(some 147834624),(some 147885113)],[none,(some 147356959),(some 147519251),(some 147637577),(some 147743459),(some 147827422),(some 147885113)],[none,(some 147216907),(some 147414650),(some 147576942),(some 147695268),(some 147801150),(some 147885113)],[none,(some 147039444),(some 147300870),(some 147498613),(some 147660905),(some 147779231),(some 147885113)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 146776454),(some 147145326),(some 147406752),(some 147604495),(some 147766787),(some 147885113)],[none,(some 146461195),(some 146894780),(some 147263652),(some 147525078),(some 147722821),(some 147885113)],[none,(some 146154525),(some 146623487),(some 147057072),(some 147425944),(some 147687370),(some 147885113)],[none,(some 145806103),(some 146352268),(some 146821230),(some 147254815),(some 147623687),(some 147885113)],[none,(some 145479370),(some 146067529),(some 146613694),(some 147082656),(some 147516241),(some 147885113)],[none,(some 145168878),(some 145848242),(some 146436401),(some 146982566),(some 147451528),(some 147885113)],[none,(some 144518527),(some 145602463),(some 146281827),(some 146869986),(some 147416151),(some 147885113)],[none,(some 143760406),(some 144987489),(some 146071425),(some 146750789),(some 147338948),(some 147885113)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 142838757),(some 144306571),(some 145533654),(some 146617590),(some 147296954),(some 147885113)],[none,(some 141871495),(some 143426916),(some 144894730),(some 146121813),(some 147205749),(some 147885113)],[none,(some 140497174),(some 142550859),(some 144106280),(some 145574094),(some 146801177),(some 147885113)],[none,(some 139414920),(some 141581110),(some 143634795),(some 145190216),(some 146658030),(some 147885113)],[none,(some 138110448),(some 140642003),(some 142808193),(some 144861878),(some 146417299),(some 147885113)],[none,(some 136636963),(some 139578262),(some 142109817),(some 144276007),(some 146329692),(some 147885113)],[none,(some 134951566),(some 138192384),(some 141133683),(some 143665238),(some 145831428),(some 147885113)],[none,(some 133272980),(some 137005251),(some 140246069),(some 143187368),(some 145718923),(some 147885113)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 131161563),(some 135439170),(some 139171441),(some 142412259),(some 145353558),(some 147885113)],[none,(some 129221105),(some 133693118),(some 137970725),(some 141702996),(some 144943814),(some 147885113)],[none,(some 126617140),(some 132162404),(some 136634417),(some 140912024),(some 144644295),(some 147885113)],[none,(some 124076758),(some 129857958),(some 135403222),(some 139875235),(some 144152842),(some 147885113)],[none,(some 121533452),(some 127809029),(some 133590229),(some 139135493),(some 143607506),(some 147885113)],[none,(some 119276729),(some 125811059),(some 132086636),(some 137867836),(some 143413100),(some 147885113)],[none,(some 115489911),(some 123748742),(some 130283072),(some 136558649),(some 142339849),(some 147885113)],[none,(some 110731119),(some 121035175),(some 129294006),(some 135828336),(some 142103913),(some 147885113)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 105448828),(some 116512319),(some 126816375),(some 135075206),(some 141609536),(some 147885113)],[none,(some 100265828),(some 111724405),(some 122787896),(some 133091952),(some 141350783),(some 147885113)],[none,(some 94519760),(some 106800158),(some 118258735),(some 129322226),(some 139626282),(some 147885113)],[none,(some 89183555),(some 102778591),(some 115058989),(some 126517566),(some 137581057),(some 147885113)],[none,(some 85431767),(some 99487611),(some 113082647),(some 125363045),(some 136821622),(some 147885113)],[none,(some 79957233),(some 96495258),(some 110551102),(some 124146138),(some 136426536),(some 147885113)],[none,(some 73238850),(some 91415810),(some 107953835),(some 122009679),(some 135604715),(some 147885113)],[none,(some 65584454),(some 85519248),(some 103696208),(some 120234233),(some 134290077),(some 147885113)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 57362347),(some 79179490),(some 99114284),(some 117291244),(some 133829269),(some 147885113)],[none,(some 48944939),(some 71418191),(some 93235334),(some 113170128),(some 131347088),(some 147885113)],[none,(some 40952383),(some 65482964),(some 87956216),(some 109773359),(some 129708153),(some 147885113)],[none,(some 33150845),(some 59129343),(some 83659924),(some 106133176),(some 127950319),(some 147885113)],[none,(some 26359606),(some 53085639),(some 79064137),(some 103594718),(some 126067970),(some 147885113)],[none,(some 17468204),(some 48176749),(some 74902782),(some 100881280),(some 125411861),(some 147885113)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 2929481),(some 39941456),(some 70650001),(some 97376034),(some 123354532),(some 147885113)],[none,none,(some 27460062),(some 64472037),(some 95180582),(some 121906615),(some 147885113)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 14459594),(some 53438560),(some 90450535),(some 121159080),(some 147885113)],[none,none,(some 1194273),(some 41185627),(some 80164593),(some 117176568),(some 147885113)],[none,none,none,(some 31902818),(some 71894172),(some 110873138),(some 147885113)],[none,none,none,(some 26839630),(some 68914793),(some 108906147),(some 147885113)],[none,none,none,(some 15803543),(some 65818596),(some 107893759),(some 147885113)],[none,none,none,(some 1417758),(some 55794897),(some 105809950),(some 147885113)],[none,none,none,none,(some 43492921),(some 97870060),(some 147885113)],[none,none,none,none,(some 31876357),(some 93507974),(some 147885113)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 40685034),(some 92305823)],[none,none,none,none,none,(some 40685034),(some 92305823)],[none,none,none,none,none,(some 40685034),(some 92305823)],[none,none,none,none,none,(some 40685034),(some 92305823)],[none,none,none,none,none,(some 40685034),(some 92305823)],[none,none,none,none,none,(some 40685034),(some 92305823)]]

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
private def input164 : ℕ := 0x5a362e0469b6adc4b186ad84fa658d04c275ecc46a862c84ca85ec4469a8e4451c521eba011a5cfc93287e4559bc24ccda90212fcc1887e60843f3021df98614f8c3897c61493d31631e98032f0c4977861cbbc30c5de1882af0c2957862ca3c31251e18728f0c7127863493c31a45e18e1ef0c59a76620d3b30e69d98b32ecc71876630c3b32055d99128ecc814766489bb31079d1853ce8c49d74634e3a31671d18d36e8c89a7463cd3a32461d1942ee8c0227262503931a7dc9933ae4c91d72648e3932e69c99832e4cb997260523830091c18446e0cb1e70654f3833075c19836e0c1a66e60533731095b9874adcc1a56e6092b730891b98746dcc6a26e63113732285b98f42dcc8206e658fb733079b99b38dcc4266c61d33630a99b1844cd8c1a66c6252b630c95b18c48d8c5246c6351b63168db18f44d8ca206c660fb633279b19c3ad8c1aa6a609535302a9a98054d4c2296a60d4b5302a5a98950d4c4286a61d43530ca1a98550d4c2286a6313b53129da9884ed4c7a66a6492b532691a99148d4c8246a6591b53288da99346d4cc216a66903533a7da99d3cd4c02b68615534304a9a18054d0c3a9686194b4308a5a18352d0c0a968625434310a1a18650d0c6276862d3b43149da1904cd0c7a66863933432891a19348d0c9246865d1b432c8da19446d0cc226865913433285a19b40d0cca068678fb4302b1998058ccc2ab6660d5b3304ad998156ccc52a66625533310a9998754ccc32a6662d4b3314a5998952ccc4296661d4b331ca1998d50ccc6286662d43331e9d998e4eccc6a76664d3333249999974acccb25666552b332895999648cccaa4666611b333489999944cccc22666710b333685999d40ccce2066609732302b991805cc8c1ad646056b2300b5918858c8c3ac6461963230ab1918358c8c12c64605632316ad918a56c8c42b6461d5b231ca9918d54c8c62a6462d532314a9918e52c8c6a9646314b2324a1918f50c8ca276464d3b23249d91914ec8cba66465933233095919948c8cc24646691b23328d919c44c8cfa06467903230cb989855cc4c22e6260d731310b589875ac4c32d626116b1306b589825ac4c52c6262163130eb1898658c4c6ab626315b1316ad898a56c4c7aa6263953131aa9899152c4c8296263d4b131ca5899350c4c9286264543132c9d89954ec4ca276266133133495899a48c4cca4626711b13368d899d44c4ce22626790b133e8189885cc0c3ae6061973030ab981845cc0c1ae606256b0310b581875ac0c32d606156b0308b5818b58c0c4ac6062163031cad818d56c0c62b60645530320a9818f54c0c929606454b0320a5818f52c0caa860651430326a1819250c0cba7606593b032a9d81944ec0cd26606653303369581994ac0ce246066d23033491819d46c0ce236067513033e85819e42c0c72e5e63572f318b9798e5abcc6ad5e6316af322b1799058bcc7ac5e63562f328ad799356bcc92b5e6455af32ea9799654bccaaa5e65152f32ea5799652bccaa95e6514af330a1799a4ebccca75e67532f33899799b4cbccea55e67922f33e8d799e46bcd0215e6596ae32ab571935ab8cbac5c65962e32ab1719458b8cc2b5c66952e332a9719b52b8cd295c6654ae33aa1719c50b8cda85c6753ae33e99719e4cb8d0245c6851ae3408d71a144b8cbac5a65962d32ab1699956b4cc2b5a66d52d334a9699954b4ce295a66d4ad334a5699c50b4cf275a6753ad3409569a048b4d0a35a6811ad34289699a56b0ccab5867152c336a9619d52b0ce295866d4ac33e9d619e4eb0d026586852ac3409561a148b0d024586891ac3428d619d54accea95667d42b33ca159a14cacd026566852ab3449159a246accfa9546794aa3409d51a24ca8d0a65468d2aa3449551a348a8d124546853a93409d49a24ca4d1a5526892a93469149a14ea0d1a6506893283489541a34aa0d2a64e69132731301044040f01034040b01024040701014040301004041afd063f416fd053f412fd043f40efd033f40afd093e422f9083e41ef9073e41af9063e42ef50b3d42af50a3d426f5093d422f50d3c432f10c3c43eed0f3b43aed0e3b440e90fba446e51139442e5133844ae11238446e113b744cdd12b7450d913b644cd915b5454d514b5456d11534452d1173345acd1633456cd173245ac9163245cc516b145ec11730480a01db0874c1dd30674c15d30474c31cb0b72c29cb0972c21cb0772c45c31070c3dc30e70c35c3146ec4dbb126ec5db3166cc55b31c68c6da31f66c799b1d66c85932064c898b2162c91832360c8983285ec9d7b265eca173275cc9973285aca5632956cf5de3bb7

private def chunk0_b164 : List Record := records 48 0x80a01db0874c1dd30674c15d30474c31cb0b72c29cb0972c21cb0772c45c31070c3dc30e70c35c3146ec4dbb126ec5db3166cc55b31c68c6da31f66c799b1d66c85932064c898b2162c91832360c8983285ec9d7b265eca173275cc9973285aca5632956cf5de3bb7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b164 : chunk0_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk0_b164 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b164 : accumulate 1404172150 4194304 chunk0_b164 0 = state0_b164 := by
  decide +kernel

private def chunk1_b164 : List Record := records 48 0x1af9063e42ef50b3d42af50a3d426f5093d422f50d3c432f10c3c43eed0f3b43aed0e3b440e90fba446e51139442e5133844ae11238446e113b744cdd12b7450d913b644cd915b5454d514b5456d11534452d1173345acd1633456cd173245ac9163245cc516b145ec117304

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b164 : chunk1_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk1_b164 state0_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b164 : accumulate 1404172150 4194304 chunk1_b164 state0_b164 = state1_b164 := by
  decide +kernel

private def chunk2_b164 : List Record := records 48 0x449159a246accfa9546794aa3409d51a24ca8d0a65468d2aa3449551a348a8d124546853a93409d49a24ca4d1a5526892a93469149a14ea0d1a6506893283489541a34aa0d2a64e69132731301044040f01034040b01024040701014040301004041afd063f416fd053f412fd043f40efd033f40afd093e422f9083e41ef9073e4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b164 : chunk2_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk2_b164 state1_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b164 : accumulate 1404172150 4194304 chunk2_b164 state1_b164 = state2_b164 := by
  decide +kernel

private def chunk3_b164 : List Record := records 48 0x3e99719e4cb8d0245c6851ae3408d71a144b8cbac5a65962d32ab1699956b4cc2b5a66d52d334a9699954b4ce295a66d4ad334a5699c50b4cf275a6753ad3409569a048b4d0a35a6811ad34289699a56b0ccab5867152c336a9619d52b0ce295866d4ac33e9d619e4eb0d026586852ac3409561a148b0d024586891ac3428d619d54accea95667d42b33ca159a14cacd026566852ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b164 : chunk3_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk3_b164 state2_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b164 : accumulate 1404172150 4194304 chunk3_b164 state2_b164 = state3_b164 := by
  decide +kernel

private def chunk4_b164 : List Record := records 48 0x18b9798e5abcc6ad5e6316af322b1799058bcc7ac5e63562f328ad799356bcc92b5e6455af32ea9799654bccaaa5e65152f32ea5799652bccaa95e6514af330a1799a4ebccca75e67532f33899799b4cbccea55e67922f33e8d799e46bcd0215e6596ae32ab571935ab8cbac5c65962e32ab1719458b8cc2b5c66952e332a9719b52b8cd295c6654ae33aa1719c50b8cda85c6753ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b164 : chunk4_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk4_b164 state3_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b164 : accumulate 1404172150 4194304 chunk4_b164 state3_b164 = state4_b164 := by
  decide +kernel

private def chunk5_b164 : List Record := records 48 0x3e8189885cc0c3ae6061973030ab981845cc0c1ae606256b0310b581875ac0c32d606156b0308b5818b58c0c4ac6062163031cad818d56c0c62b60645530320a9818f54c0c929606454b0320a5818f52c0caa860651430326a1819250c0cba7606593b032a9d81944ec0cd26606653303369581994ac0ce246066d23033491819d46c0ce236067513033e85819e42c0c72e5e63572f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b164 : chunk5_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk5_b164 state4_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b164 : accumulate 1404172150 4194304 chunk5_b164 state4_b164 = state5_b164 := by
  decide +kernel

private def chunk6_b164 : List Record := records 48 0x3095919948c8cc24646691b23328d919c44c8cfa06467903230cb989855cc4c22e6260d731310b589875ac4c32d626116b1306b589825ac4c52c6262163130eb1898658c4c6ab626315b1316ad898a56c4c7aa6263953131aa9899152c4c8296263d4b131ca5899350c4c9286264543132c9d89954ec4ca276266133133495899a48c4cca4626711b13368d899d44c4ce22626790b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b164 : chunk6_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk6_b164 state5_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b164 : accumulate 1404172150 4194304 chunk6_b164 state5_b164 = state6_b164 := by
  decide +kernel

private def chunk7_b164 : List Record := records 48 0x249999974acccb25666552b332895999648cccaa4666611b333489999944cccc22666710b333685999d40ccce2066609732302b991805cc8c1ad646056b2300b5918858c8c3ac6461963230ab1918358c8c12c64605632316ad918a56c8c42b6461d5b231ca9918d54c8c62a6462d532314a9918e52c8c6a9646314b2324a1918f50c8ca276464d3b23249d91914ec8cba6646593323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b164 : chunk7_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk7_b164 state6_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b164 : accumulate 1404172150 4194304 chunk7_b164 state6_b164 = state7_b164 := by
  decide +kernel

private def chunk8_b164 : List Record := records 48 0x8a5a18352d0c0a968625434310a1a18650d0c6276862d3b43149da1904cd0c7a66863933432891a19348d0c9246865d1b432c8da19446d0cc226865913433285a19b40d0cca068678fb4302b1998058ccc2ab6660d5b3304ad998156ccc52a66625533310a9998754ccc32a6662d4b3314a5998952ccc4296661d4b331ca1998d50ccc6286662d43331e9d998e4eccc6a76664d3333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b164 : chunk8_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk8_b164 state7_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b164 : accumulate 1404172150 4194304 chunk8_b164 state7_b164 = state8_b164 := by
  decide +kernel

private def chunk9_b164 : List Record := records 48 0xa99b1844cd8c1a66c6252b630c95b18c48d8c5246c6351b63168db18f44d8ca206c660fb633279b19c3ad8c1aa6a609535302a9a98054d4c2296a60d4b5302a5a98950d4c4286a61d43530ca1a98550d4c2286a6313b53129da9884ed4c7a66a6492b532691a99148d4c8246a6591b53288da99346d4cc216a66903533a7da99d3cd4c02b68615534304a9a18054d0c3a9686194b43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b164 : chunk9_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk9_b164 state8_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b164 : accumulate 1404172150 4194304 chunk9_b164 state8_b164 = state9_b164 := by
  decide +kernel

private def chunk10_b164 : List Record := records 48 0x2055d99128ecc814766489bb31079d1853ce8c49d74634e3a31671d18d36e8c89a7463cd3a32461d1942ee8c0227262503931a7dc9933ae4c91d72648e3932e69c99832e4cb997260523830091c18446e0cb1e70654f3833075c19836e0c1a66e60533731095b9874adcc1a56e6092b730891b98746dcc6a26e63113732285b98f42dcc8206e658fb733079b99b38dcc4266c61d3363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b164 : chunk10_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk10_b164 state9_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b164 : accumulate 1404172150 4194304 chunk10_b164 state9_b164 = state10_b164 := by
  decide +kernel

private def chunk11_b164 : List Record := records 41 0x5a362e0469b6adc4b186ad84fa658d04c275ecc46a862c84ca85ec4469a8e4451c521eba011a5cfc93287e4559bc24ccda90212fcc1887e60843f3021df98614f8c3897c61493d31631e98032f0c4977861cbbc30c5de1882af0c2957862ca3c31251e18728f0c7127863493c31a45e18e1ef0c59a76620d3b30e69d98b32ecc71876630c3b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b164 : chunk11_b164.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b164 : ℕ := eval% accumulate 1404172150 4194304 chunk11_b164 state10_b164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b164 : accumulate 1404172150 4194304 chunk11_b164 state10_b164 = state11_b164 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b164 :
    records 569 input164 = chunk0_b164 ++ (chunk1_b164 ++ (chunk2_b164 ++ (chunk3_b164 ++ (chunk4_b164 ++ (chunk5_b164 ++ (chunk6_b164 ++ (chunk7_b164 ++ (chunk8_b164 ++ (chunk9_b164 ++ (chunk10_b164 ++ (chunk11_b164))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid164 : (records 569 input164).all (valid 7) = true := by
  rw [partition_b164]
  simp only [List.all_append, valid0_b164, valid1_b164, valid2_b164, valid3_b164, valid4_b164, valid5_b164, valid6_b164, valid7_b164, valid8_b164, valid9_b164, valid10_b164, valid11_b164, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b164 : state11_b164 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered164 :
    accumulate 1404172150 4194304 (records 569 input164) 0 = mask 4194304 := by
  calc
    accumulate 1404172150 4194304 (records 569 input164) 0 = state11_b164 := by
      rw [partition_b164, accumulate_append, edge0_b164, accumulate_append, edge1_b164, accumulate_append, edge2_b164, accumulate_append, edge3_b164, accumulate_append, edge4_b164, accumulate_append, edge5_b164, accumulate_append, edge6_b164, accumulate_append, edge7_b164, accumulate_append, edge8_b164, accumulate_append, edge9_b164, accumulate_append, edge10_b164, edge11_b164]
    _ = mask 4194304 := lastMask_b164

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage164 (q : ℕ) (lo : 1404172150 ≤ q) (hi : q < 1408366454) :
    Reach weight (range 132) 7 q :=
  certificate 1404172150 4194304 569 input164 witnessValid164 witnessCovered164 q lo hi

private def input165 : ℕ := 0x320d9d88a4cadd8993eadd09d46b5b08458b9989354c1889e50b9788a2324838f924594c3234aa090e5f0093297e45983e234d5c92366e094b06e41443f30421f9820cfcc2057e60083e30839f18718f8c20c7c62053e30e25f1802af4c1937a6049bd30249e98622f4c2917a62073d31235e98a18f4c29878600c3c30e59e1862af0c59478620a3c30e51e18f20f0c7107861ce3b3126dd98636ecc51a76620d3b31665d98932ecc69876640bbb31c5dd98f2aecc89476618fba3067dd1883ce8c31e74638dba31a6dd19132e8c81974654bba32a59d18442e4c0a172640fb931e7dc98e3ee4c89e7264ceb932c71c99338e4cb9b72658db932a6dc9804ae0c1a47060523830091c18346e0c4a27062113830e89c18c42e0c52170654fb832c79c1983ae0cc1b7061133730699b9814cdcc0266e6192b730895b98948dcc4246e6291b731c89b99240dccc1f6e66ce373029db1804ed8c3a66c61533630899b18b4ad8c6246c62d23631091b19144d8c7a26c63913632485b19a3ed8cc9f6c660fb633279b19c3ad8cd9d6c611535304a9a98154d4c2a96a6114b5304a5a98052d4c4a86a6154353169da98a4ed4c4a76a64133531e99a98e4cd4c9a56a6452b532691a99148d4cba36a6551b53288da99744d4caa26a66903533a7da98056d0c32a68611534306a9a18254d0c0aa6860153430ca5a18452d0c1a9686054b4310a1a18750d0c727686313b43169da18a4ed0c9266864133431e99a1934ad0c8a56864d23432e8da19646d0caa3686511b433089a19942d0c1ac66609633302b1998756ccc32b666155b3306ad998256ccc5aa66629533310a9998754ccc32a6662d4b3314a5998952ccc4296663943331aa199914eccc8276663d3b332a9999944ccccba5666592b332e91999548cccc236666913333289999c42cccda166675033306b991825cc8c0ae6460173230ab591845ac8c1ad646096b2302b5918858c8c3ac6461963230ab1918458c8c1ac6462d5b2314ad918856c8c3ab6463953231aa9918c54c8c7a9646394b231aa5918c52c8ca276464d3b23249d91984cc8cba6646593323329591984ac8cd24646652323368d919a46c8ce226466d13233c85919d42c8cfa06461d73130cb989845cc4c12e626216b130eb589865ac4c2ad626116b1306b5898b58c4c52c62625631310b1898758c4c32c626395b131aad898c56c4c5ab626295b1320a9898f54c4c6aa626494b1322a5899052c4c7a962651431326a1899250c4c8a86265d3b132c9d89954ec4ca27626653313309989994ac4cda46266923133291899c46c4cda36267513133e85899e42c4c4ae6061973030ab981845cc0c52d606256b0310b581875ac0c32d60631630316b1818a58c0c4ac6062163031cad818c56c0c92a60645530320a9818f54c0c9a9606494b0322a5819052c0c7a96065943032aa1819450c0c9a86065d3b032c9d81954ec0cd266066533033695819c48c0cda46066923033a8d819c46c0cf226067513033e85819e42c0c72e5e63572f318b979905abcc7ad5e6396af31ab5798c5abcc92c5e64562f320b1798f58bcca2b5e64d5af324ad799754bccb2a5e65552f328a9799752bccb295e6554af332a1799850bccd275e6653af33a99799c4cbccf255e6752af33e91799e48bccfa35e6791af3408579965ab8caad5c6516ae326b5719758b8cb2c5c65562e330ad719a54b8ccaa5c66d4ae334a5719952b8cea85c67142e336a1719d4eb8cfa65c68122e3428d71a046b8d0a25c66162d32eb1699658b4cd2b5a6655ad330ad699b54b4cd2a5a66552d338a5699b52b4cd295a67542d338a1699f4eb4cf275a6812ad3409169a146b4cd2b586655ac33aa9619c54b0cdaa586754ac338a5619b52b0cf285867542c33e9d619e4eb0d026586852ac3409561a148b0d024586891ac33aa9599e52accfa85667942b3429959a04cacd1255668922b3448d599f52a8cf29546853aa3409d51a24ca8d1a5546892aa3469151a248a8d028526853a93409d49a24ca4d1a55268d2293449d41a14ea0d1a6506912a834a9939a44c9cc54041301044040f01034040b01024040701014040301004041cfd06bf418fd05bf414fd04bf410fd03bf40cfd09be424f908be420f907be41cf906be418f90bbd42cf50abd428f509bd424f50dbc434f10cbc430f10fbb43ced0ebb438ed103a446e51139442e5133844ae11238446e113b744cdd143644ed915b5454d514b5458d115b4454d114b445ccd16b3458cd15b345cc916b245ec5173145ec12028176c01db0874c1dd30674c15d30474c35cb0c72c2dcb0a72c25cb0872c45c31070c3dc30e70c35c3146ec4dbb126ec5db3166cc55b31a6ac71a31b68c819b1f66c799b2164c8d8b2262c91832360ca17b275ec997b285cc9d73265cca5632956cf5de3bb7

private def chunk0_b165 : List Record := records 48 0x5ec12028176c01db0874c1dd30674c15d30474c35cb0c72c2dcb0a72c25cb0872c45c31070c3dc30e70c35c3146ec4dbb126ec5db3166cc55b31a6ac71a31b68c819b1f66c799b2164c8d8b2262c91832360ca17b275ec997b285cc9d73265cca5632956cf5de3bb7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b165 : chunk0_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk0_b165 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b165 : accumulate 1408366454 4194304 chunk0_b165 0 = state0_b165 := by
  decide +kernel

private def chunk1_b165 : List Record := records 48 0x24f908be420f907be41cf906be418f90bbd42cf50abd428f509bd424f50dbc434f10cbc430f10fbb43ced0ebb438ed103a446e51139442e5133844ae11238446e113b744cdd143644ed915b5454d514b5458d115b4454d114b445ccd16b3458cd15b345cc916b245ec517314

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b165 : chunk1_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk1_b165 state0_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b165 : accumulate 1408366454 4194304 chunk1_b165 state0_b165 = state1_b165 := by
  decide +kernel

private def chunk2_b165 : List Record := records 48 0x7942b3429959a04cacd1255668922b3448d599f52a8cf29546853aa3409d51a24ca8d1a5546892aa3469151a248a8d028526853a93409d49a24ca4d1a55268d2293449d41a14ea0d1a6506912a834a9939a44c9cc54041301044040f01034040b01024040701014040301004041cfd06bf418fd05bf414fd04bf410fd03bf40cfd09be4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b165 : chunk2_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk2_b165 state1_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b165 : accumulate 1408366454 4194304 chunk2_b165 state1_b165 = state2_b165 := by
  decide +kernel

private def chunk3_b165 : List Record := records 48 0x38a1719b50b8cea75c67d32e3409171a146b8d0235c68512e330b1699758b4cb2c5a6695ad332ad699856b4cdaa5a66952d332a9699c52b4cda95a6694ad33aa1699c50b4cfa75a6793ad3409569a048b4d0a35a6695ac332ad619d54b0ce2a5866d52c33aa5619c52b0cda95867942c33aa1619f4eb0cf275868132c3429561a04ab0d0a45868122c3448d619d54accf295667d42b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b165 : chunk3_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk3_b165 state2_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b165 : accumulate 1408366454 4194304 chunk3_b165 state2_b165 = state3_b165 := by
  decide +kernel

private def chunk4_b165 : List Record := records 48 0x1ab9798c5cbcc82d5e63d6af31cb5798d5abcc62d5e64962f322b1799058bcc7ac5e6515af326ad799256bccbaa5e65952f32aa9799454bccba95e6594af32aa5799950bccc285e6693af3329d799d4cbcce265e6792af33a95799f48bccf245e67d1af33c8d79a042bccb2d5c6556ae328b571935ab8cbac5c65962e32ab1719856b8cd2a5c66552e336a5719a52b8cca95c67542e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b165 : chunk4_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk4_b165 state3_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b165 : accumulate 1408366454 4194304 chunk4_b165 state3_b165 = state4_b165 := by
  decide +kernel

private def chunk5_b165 : List Record := records 48 0x3a89899f42c4cf216262573030cb981855cc0c22e606296b0312b581885ac0c3ad606196b0318b1818b58c0c52c60625630310b1818e56c0c62b60649530322a9819054c0c7aa6064d4b0324a5819152c0c8296063d4b032ca1819550c0ca286064d43032e9d81964ec0caa76066933033299819b4ac0ce246066d23033491819d46c0ce236067913033a89819f42c0cf216063972f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b165 : chunk5_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk5_b165 state4_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b165 : accumulate 1408366454 4194304 chunk5_b165 state4_b165 = state5_b165 := by
  decide +kernel

private def chunk6_b165 : List Record := records 48 0x3689919e42c8cea16467d03230eb989865cc4c22e62609731310b589875ac4c32d626156b1308b589835ac4c5ac62629631312b1898858c4c3ac6261963131cad898d56c4c62b6262d5b1314ad899054c4c7aa62635531324a5899152c4c8296263d4b1328a1899350c4c9286264543132e9d89964ec4caa7626513b13329989984cc4cca56266d23133491899948c4ce236266d1b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b165 : chunk6_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk6_b165 state5_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b165 : accumulate 1408366454 4194304 chunk6_b165 state5_b165 = state6_b165 := by
  decide +kernel

private def chunk7_b165 : List Record := records 48 0x2c95999748cccaa4666611b333489999944ccce216666d0b333a8199835cc8c12e64605732300b991855ac8c22d6460d6b2304b591815ac8c42c6461d63230cb1918558c8c22c6460d632316ad918a56c8c42b6461d5b231ca9918d54c8c62a6463d4b231ca5918d52c8c629646513b23269d91924ec8cc266465d33232c9991994ac8cc256466923233291919b46c8cd23646711323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b165 : chunk7_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk7_b165 state6_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b165 : accumulate 1408366454 4194304 chunk7_b165 state6_b165 = state7_b165 := by
  decide +kernel

private def chunk8_b165 : List Record := records 48 0xa9a18652d0c2296860d4b4302a5a18850d0c3a8686393b43189da18b4ed0c5276864933432099a18f4cd0c9a5686452b432691a19746d0cb23686551b43288da19844d0cca16860d633304b1998158ccc3ab666195b330aad998356ccc12b6662d533314a9998854ccc3aa66619533316a5998a52ccc4a9666214b331ca1998d50ccc8a7666413b331e9d99954cccca266665d2b33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b165 : chunk8_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk8_b165 state7_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b165 : accumulate 1408366454 4194304 chunk8_b165 state7_b165 = state8_b165 := by
  decide +kernel

private def chunk9_b165 : List Record := records 48 0xa99b1844cd8c5a56c63123631691b18848d8c8a26c63d13631c89b19242d8cd1f6c664fb63307db1993cd8ce1d6c66ceb6308a9a98254d4c0aa6a6154b5308a5a98252d4c0296a62543530aa1a98b4ed4c5276a6253b532099a98f4cd4c7266a64d2b532295a99348d4c8a46a65d1b532a8da99446d4cba26a65513533481a99d3ed4c02b68619534308a9a18354d0c12a686055343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b165 : chunk9_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk9_b165 state8_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b165 : accumulate 1408366454 4194304 chunk9_b165 state8_b165 = state9_b165 := by
  decide +kernel

private def chunk10_b165 : List Record := records 48 0x1c6dd18d36e8c89974640cba32a5dd1952ce8c221726050b93207dc98f3ee4c71f72644f3932675c99638e4c99c7265cdb932c6dc99536e4c0257060d23830291c18048e0c1a37062513831089c18744e0c621706290b832a7dc1963ce0cc1d70660db830899b9834cdcc0a66e60133730c95b9844adcc4a46e6212373148db98e44dcc9206e660fb733671b9814ed8c0276c61d3363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b165 : chunk10_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk10_b165 state9_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b165 : accumulate 1408366454 4194304 chunk10_b165 state9_b165 = state10_b165 := by
  decide +kernel

private def chunk11_b165 : List Record := records 48 0x2cc1f11a6ae491b3704a583720a21f98210fcc1067e6102bf30041f1841cf8c38c7c61063e31029f18712f8c0157a60c9bd3024de98124f4c3117a6148bd31039e9891af4c50c7a614c3c30061e1872cf0c3157862ca3c31051e18728f0c7907863883c30e71d98936ecc31b76628d3b31069d98b32ecc49976634c3b3205dd98e2eecc79576644a3b30c7dd1833ee8c41e74618f3a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b165 : chunk11_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk11_b165 state10_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b165 : accumulate 1408366454 4194304 chunk11_b165 state10_b165 = state11_b165 := by
  decide +kernel

private def chunk12_b165 : List Record := records 13 0x1906cec452656ec4c9f56e84ea35ad8422c5ccc49aa60c44f285cbc45119241c7c922ca6191a5504872f804994bf2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b165 : chunk12_b165.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b165 : ℕ := eval% accumulate 1408366454 4194304 chunk12_b165 state11_b165

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b165 : accumulate 1408366454 4194304 chunk12_b165 state11_b165 = state12_b165 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b165 :
    records 589 input165 = chunk0_b165 ++ (chunk1_b165 ++ (chunk2_b165 ++ (chunk3_b165 ++ (chunk4_b165 ++ (chunk5_b165 ++ (chunk6_b165 ++ (chunk7_b165 ++ (chunk8_b165 ++ (chunk9_b165 ++ (chunk10_b165 ++ (chunk11_b165 ++ (chunk12_b165)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid165 : (records 589 input165).all (valid 7) = true := by
  rw [partition_b165]
  simp only [List.all_append, valid0_b165, valid1_b165, valid2_b165, valid3_b165, valid4_b165, valid5_b165, valid6_b165, valid7_b165, valid8_b165, valid9_b165, valid10_b165, valid11_b165, valid12_b165, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b165 : state12_b165 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered165 :
    accumulate 1408366454 4194304 (records 589 input165) 0 = mask 4194304 := by
  calc
    accumulate 1408366454 4194304 (records 589 input165) 0 = state12_b165 := by
      rw [partition_b165, accumulate_append, edge0_b165, accumulate_append, edge1_b165, accumulate_append, edge2_b165, accumulate_append, edge3_b165, accumulate_append, edge4_b165, accumulate_append, edge5_b165, accumulate_append, edge6_b165, accumulate_append, edge7_b165, accumulate_append, edge8_b165, accumulate_append, edge9_b165, accumulate_append, edge10_b165, accumulate_append, edge11_b165, edge12_b165]
    _ = mask 4194304 := lastMask_b165

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage165 (q : ℕ) (lo : 1408366454 ≤ q) (hi : q < 1412560758) :
    Reach weight (range 132) 7 q :=
  certificate 1408366454 4194304 589 input165 witnessValid165 witnessCovered165 q lo hi

private def input166 : ℕ := 0x51164f44f1f5cdc41a866d0472662cc4da462c8432d5ec4462d5cc4522856c04f218843993f22ccde11768ec942d7249d8b720022018216fcc2077e6047be30439f1841af8c10d7c62063e3142df1812af4c0947a6208bd31639e98b1af4c31878608c3c3125de18b2af0c5947863c8bc31e41e1823aecc39c76628cbb31c61d9922aecc89576640abb30c7dd1863ce8c71c7463cdba31c6dd18d36e8c91a7464ccba32a5dd18344e4c022726210b931c79c99638e4ca9c7264ce3932e6dc99536e4cc1a7265cd3933065c9804ae0c224706092383068dc18e42e0cc1d70664e3830899b9834cdcc0a66e60133731095b9844adcc4a46e61d2373188db98e44dcc8a16e6410b732681b99240dccc1e6e66ceb733475b9834ed8c1276c6013b631299b1854cd8c5256c6252b631095b18b48d8c5246c64513632089b18f44d8c7226c6510b632881b19a3ed8cc9f6c668f3633279b19c3ad8c02b6a615535308a9a98354d4c0aa6a6194b530aa5a98452d4c1a96a6094b5312a1a98850d4c2a86a6313b53169da98a4ed4c7a66a63933532891a99348d4caa36a6511b533285a98256d0c0ab6861953430aa9a18354d0c0aa686214b430ca5a18552d0c2296860d4b4316a1a18a50d0c4286862d3b432499a1904cd0c7a66864d2b432495a19648d0ca246865d1b432a8da19844d0cd2168671034308b1998358ccc12c66605633310ad998756ccc32b666155b3308ad998b54ccc52a66625533310a9998c52ccc5a9666254b331ca1998d50ccc628666493b33209d998f4ecccb266665133332c95999848cccb24666651b33308d999a44cccca2666750b333885999b42ccc22e6460d732304b991815cc8c02e646196b230ab591835ac8c12d646056b2300b5918958c8c42c6461963230ab1918458c8c5ab646295b231ca9918d54c8c62a6463d4b231ca5918d52c8c9a864649432320a191964ec8caa7646513b23269d91984cc8cba6646652b233491919948c8ce236466d1b23348d919d44c8ce226466d13233e85919e42c8cfa064679032310b989875cc4c2ae62611731306b989895ac4c42d6261d6b130cb589855ac4c22d6262d631314b1898958c4c42c6261d63131cad898d56c4c92a62645531320a9898f54c4c72a626494b1322a5899052c4ca286264d431324a189974ec4cb27626553b13289d89994cc4cc266266d2b13349589994ac4ce246266923133a8d899c46c4cda36267513133e85899e42c4c4ae6062173030eb981865cc0c2ae6062d6b0314b581895ac0c42d6061d6b030cb5818c58c0c5ac60629630320ad818f56c0c72b606355b0326a9819254c0c8aa6064153031ea9819352c0c929606454b032ca1819550c0ca286064d43032e9d81964ec0caa76066933033299819c4ac0cda5606692b033891819b48c0cea3606711b033e89819e44c0cfa16063d72f31cb9798d5cbcc62e5e6416af31eb5798e5abcc6ad5e64962f322b1798f58bccaab5e6515af326ad799256bccbaa5e65952f32aa9799454bccba95e6594af332a1799850bccda75e6693af3329d799d4cbcce265e67d2af33c95799f48bccf245e67d1af33c8d79a042bccbad5c6596ae32ab571945ab8c9ad5c65d62e32cb1719558b8ccab5c6615ae336a9719a54b8ccaa5c6714ae336a5719a52b8cea85c67142e336a1719e4eb8cea75c6812ae3409171a146b8d0235c68512e330b1699758b4cd2b5a6655ad330ad699c54b4cdaa5a66952d338a5699b52b4cea85a67142d33e9d699e4eb4d0255a68522d3409169a146b4cdab586695ac332ad619d54b0ce2a5866d52c33aa5619c52b0cfa85867942c33e9d619e4eb0d026586852ac3409561a148b0d1235867952b33aa9599f52accf295667d42b33ca159a14cacd1255668922b3448d599f52a8cf295468142a3429d51a04ea8d1265468d2aa3449551a348a8d028526853a93409d49a24ca4d1a55268d2293449d41a44ca0d1a6506912a834a9939a44c9cc5c04150104c04110103c040d0102c04090101c04050100c040101073f41afd063f416fd053f412fd043f40efd033f426f9093e422f9083e41ef9073e41af90bbd42cf50abd428f509bd424f50dbc434f10cbc430f10fbb43ced0ebb442e9103a446e5113944ce112b8448e111b844edd1337450d913b6456d51535452d51634456d1153445ccd16b3458cd15b345cc916b245ec5173145ec12028276c05db0076c29d30974c21d30774c19d30574c35cb0c72c2dcb0a72c25cb1170c41c30f70c39c3146ec4dbb126ec5db3166cc69ab1c68c6da32066c7d9b1e66c85932362c898b2460c8d83285ec9d7b265eca173275cca5632a56cf5de3bb7

private def chunk0_b166 : List Record := records 48 0x5ec5173145ec12028276c05db0076c29d30974c21d30774c19d30574c35cb0c72c2dcb0a72c25cb1170c41c30f70c39c3146ec4dbb126ec5db3166cc69ab1c68c6da32066c7d9b1e66c85932362c898b2460c8d83285ec9d7b265eca173275cca5632a56cf5de3bb7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b166 : chunk0_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk0_b166 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b166 : accumulate 1412560758 4194304 chunk0_b166 0 = state0_b166 := by
  decide +kernel

private def chunk1_b166 : List Record := records 48 0x12fd043f40efd033f426f9093e422f9083e41ef9073e41af90bbd42cf50abd428f509bd424f50dbc434f10cbc430f10fbb43ced0ebb442e9103a446e5113944ce112b8448e111b844edd1337450d913b6456d51535452d51634456d1153445ccd16b3458cd15b345cc916b24

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b166 : chunk1_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk1_b166 state0_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b166 : accumulate 1412560758 4194304 chunk1_b166 state0_b166 = state1_b166 := by
  decide +kernel

private def chunk2_b166 : List Record := records 48 0x7952b33aa9599f52accf295667d42b33ca159a14cacd1255668922b3448d599f52a8cf295468142a3429d51a04ea8d1265468d2aa3449551a348a8d028526853a93409d49a24ca4d1a55268d2293449d41a44ca0d1a6506912a834a9939a44c9cc5c04150104c04110103c040d0102c04090101c04050100c040101073f41afd063f416fd053f4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b166 : chunk2_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk2_b166 state1_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b166 : accumulate 1412560758 4194304 chunk2_b166 state1_b166 = state2_b166 := by
  decide +kernel

private def chunk3_b166 : List Record := records 48 0x38a5719b52b8cd295c67542e338a1719b50b8cf275c6753ae3409571a048b8d0a35c6811ae34289719858b4cbac5a6695ad332ad699856b4ce2a5a66d52d334a9699c52b4cda95a67542d338a1699f4eb4cf275a6812ad3429169a048b4d0a35a66d5ac334ad619956b0ceaa5867152c336a9619d52b0ce295867d42c33ca1619f4eb0cf275868132c3429561a04ab0d0a4586891ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b166 : chunk3_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk3_b166 state2_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b166 : accumulate 1412560758 4194304 chunk3_b166 state2_b166 = state3_b166 := by
  decide +kernel

private def chunk4_b166 : List Record := records 48 0x1eb9798e5cbcc6ae5e63172f320b5798f5abcc72d5e6356af324b1799158bcc7ac5e6555af328ad799356bcc92b5e65d52f32ca9799554bcca2a5e65d4af32ca5799950bccc285e66d3af3349d79994ebccea65e67132f33e95799e4abccfa45e67922f33e8d799e46bcd0215e65d6ae32cb571955ab8ca2d5c64d6ae32eb1719658b8caac5c6655ae330ad719b54b8cd2a5c66552e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b166 : chunk4_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk4_b166 state3_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b166 : accumulate 1412560758 4194304 chunk4_b166 state3_b166 = state4_b166 := by
  decide +kernel

private def chunk5_b166 : List Record := records 48 0x3a89899f42c4cf2162625730310b981875cc0c32e60615730316b5818a5ac0c4ad606216b030eb581865ac0c62c6062d630314b1819056c0c7ab606395b031aad819354c0c92a60645530320a9818f54c0c9a9606494b0322a5819650c0caa860651430326a181974ec0cb27606553b03349981994cc0ce256066d2b033495819c48c0cda4606751b03388d819f44c0cf226067d0b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b166 : chunk5_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk5_b166 state4_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b166 : accumulate 1412560758 4194304 chunk5_b166 state4_b166 = state5_b166 := by
  decide +kernel

private def chunk6_b166 : List Record := records 48 0x3689919f42c8cf216467d03233c8191885cc4c3ae62615731308b989835cc4c4ad626216b130eb589865ac4c2ad626116b1316b1898a58c4c4ac6262163130eb1898e56c4c6ab62649531322a9899054c4c7aa62639531324a5899152c4c82962651431326a1899250c4cba7626593b132a9d89944ec4cca66266133133695899a4ac4cca56267123133491899d46c4ce236266d1b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b166 : chunk6_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk6_b166 state5_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b166 : accumulate 1412560758 4194304 chunk6_b166 state5_b166 = state6_b166 := by
  decide +kernel

private def chunk7_b166 : List Record := records 48 0x328d999846cccd226666513333a85999c42cccda166611732306b991825cc8c0ae6460173230cb591855ac8c1ad646096b2302b591805ac8c4ac6462163230cb1918558c8c22c6462d5b2314ad918e54c8c6aa6463153231ea5918e52c8c6a96464d432324a1919050c8cb27646553b23289d91934ec8cc266465d33233295919a48c8cca4646711b23368d919a46c8cea2646711323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b166 : chunk7_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk7_b166 state6_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b166 : accumulate 1412560758 4194304 chunk7_b166 state6_b166 = state7_b166 := by
  decide +kernel

private def chunk8_b166 : List Record := records 48 0x10a5a18652d0c2a9686114b4306a5a18b50d0c528686214343169da1924cd0c8266863d33432695a1924ad0cb246865123432e8da19546d0cc22686690b433881a18458ccc1ac66609633302b1998856ccc3ab666195b330aad998456ccc5aa66629533312a9998854ccc6296662d4b3312a5998e50ccc6a8666314333249d99904eccc7a7666593333289999964acccc24666592333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b166 : chunk8_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk8_b166 state7_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b166 : accumulate 1412560758 4194304 chunk8_b166 state7_b166 = state8_b166 := by
  decide +kernel

private def chunk9_b166 : List Record := records 48 0x9db1894cd8c2a66c6292b631295b1884ad8c5a46c62923632289b19044d8c7a26c63913632885b19440d8cd1f6c664fb633479b1993cd8ce1d6c6015b530aa9a98454d4c1aa6a60553530ca5a98552d4c2296a60d4b5304a5a98950d4c4286a6154353189da98b4ed4c5276a63d33531c99a99448d4c9a46a6551b53288da99942d4c12b686055b430ca9a18554d0c1aa686055343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b166 : chunk9_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk9_b166 state8_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b166 : accumulate 1412560758 4194304 chunk9_b166 state8_b166 = state9_b166 := by
  decide +kernel

private def chunk10_b166 : List Record := records 48 0x2055d9863ee8c31e74638e3a31e6dd18e36e8c69b74648d3a32665d1952ee8c1a27260113931085c98e3ce4cb1c72654e3932671c99736e4ca9b72660d3932e69c99832e4c0257061123830491c18346e0c72170660eb833271c1844cdcc1a66e60533730099b9884adcc2256e62523730e91b98c46dcc7226e6450b732085b99340dcc9206e660f3733675b99a3adcc1a76c6093b63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b166 : chunk10_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk10_b166 state9_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b166 : accumulate 1412560758 4194304 chunk10_b166 state9_b166 = state10_b166 := by
  decide +kernel

private def chunk11_b166 : List Record := records 41 0x288b27a278fae6e20d433682393316626d231642196af622316ae6229142b602790c421cc9f91666f08bb4764a16b924ec5b9001100c10b7e6103bf3023df1821cf8c20d7c6086be31031f18a16f8c0957a604a3d31045e98b1cf4c58d7a618c3c30461e1892ef0c5957862ca3c31e45e18f20f0c11d7661ce3b31465d98e30ecc91576644abb3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b166 : chunk11_b166.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b166 : ℕ := eval% accumulate 1412560758 4194304 chunk11_b166 state10_b166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b166 : accumulate 1412560758 4194304 chunk11_b166 state10_b166 = state11_b166 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b166 :
    records 569 input166 = chunk0_b166 ++ (chunk1_b166 ++ (chunk2_b166 ++ (chunk3_b166 ++ (chunk4_b166 ++ (chunk5_b166 ++ (chunk6_b166 ++ (chunk7_b166 ++ (chunk8_b166 ++ (chunk9_b166 ++ (chunk10_b166 ++ (chunk11_b166))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid166 : (records 569 input166).all (valid 7) = true := by
  rw [partition_b166]
  simp only [List.all_append, valid0_b166, valid1_b166, valid2_b166, valid3_b166, valid4_b166, valid5_b166, valid6_b166, valid7_b166, valid8_b166, valid9_b166, valid10_b166, valid11_b166, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b166 : state11_b166 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered166 :
    accumulate 1412560758 4194304 (records 569 input166) 0 = mask 4194304 := by
  calc
    accumulate 1412560758 4194304 (records 569 input166) 0 = state11_b166 := by
      rw [partition_b166, accumulate_append, edge0_b166, accumulate_append, edge1_b166, accumulate_append, edge2_b166, accumulate_append, edge3_b166, accumulate_append, edge4_b166, accumulate_append, edge5_b166, accumulate_append, edge6_b166, accumulate_append, edge7_b166, accumulate_append, edge8_b166, accumulate_append, edge9_b166, accumulate_append, edge10_b166, edge11_b166]
    _ = mask 4194304 := lastMask_b166

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage166 (q : ℕ) (lo : 1412560758 ≤ q) (hi : q < 1416755062) :
    Reach weight (range 132) 7 q :=
  certificate 1412560758 4194304 569 input166 witnessValid166 witnessCovered166 q lo hi

private def input167 : ℕ := 0xa36d1c89550bda0995504810e7c604abd31239e98a1af4c4977861cbbc3146dd98f36e8c81a7464ccba32a5dd18144e4c2a172644f3932e6dc99436e4c72170650f3833075c1884adcc4a36e6410b731e85b9993cdcc3a66c62d2b631691b18d46d8c6236c6550b632a81b19c3ad8c12a6a60553530ca5a98b4ed4c8a66a65123533089a99a42d4cd206a6055b430ca9a18554d0c1aa68605534310a5a18a50d0c6a76864133432a95a19448d0cca168611633302b1998a54ccc629666294b3312a599964ccccc236660573230cb591855ac8c0ad6462563230eb1918e54c8c6aa64631532322a191964ec8c9a7646652b233a89919b44c8cfa064679032310b989865cc4c22e626256b1310b589855ac4c5ac62629631310b1898e56c4c92a6264553131ea9899152c4c82962655431328a189974ec4caa76266933133695899c48c4cd246267513133e85899e42c4c4ae6062173030eb981865cc0c5ad606296b0312b581885ac0c3ad60631630316b1819056c0c7ab606395b031aad819354c0c8aa60641530324a5819152c0cba8606594303309d81974ec0cca6606712b033695819d46c0cf226063d72f31cb9798d5cbcc82d5e6396af31ab5799258bcc8ac5e63d62f328ad799356bccbaa5e65552f330a5799752bccca85e66142f3349d799e4abccfa45e67d1af3408579975ab8cb2d5c65d62e32cb1719956b8cdaa5c66952e332a9719c52b8cda95c67542e338a1719e4eb8d0255c68122e3428d719858b4cd2b5a6655ad338a9699a54b4cda95a67d3ad3429169a146b4cdab5867152c336a9619d52b0cf28586852ac3448d619e54accfa9566794ab3429959a24aacd1245667d4aa340a151a04ea8d1a55468d22a340a149a14ea4d1a6526893293489549a348a4d127506913283469941a44aa0d2a64e69132731701054041301044040f01034040b01024040701014040301073f41afd063f416fd053f412fd043f40efd09be424f908be420f907be41cf906be42ef50b3d42af50a3d426f50e3c436f10d3c432f10c3c43eed0f3b43aed10ba440e911b9444e5133844ae1123844edd1337450d913b6456d51535452d51634456d1153445ccd16b3458cd173245ac917b145ec12028276c05db0076c29d30974c21d30774c19d30d72c31cb0b72c29cb0972c45c31070c3dc30e70c51bb136ec49bb176cc59b31a6ac71a32066c7d9b1e66c85932362c898b2460c8d83285ec9d7b265eca173275cca5632a56cf5de3bb7

private def chunk0_b167 : List Record := records 48 0x58cd173245ac917b145ec12028276c05db0076c29d30974c21d30774c19d30d72c31cb0b72c29cb0972c45c31070c3dc30e70c51bb136ec49bb176cc59b31a6ac71a32066c7d9b1e66c85932362c898b2460c8d83285ec9d7b265eca173275cca5632a56cf5de3bb7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b167 : chunk0_b167.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b167 : ℕ := eval% accumulate 1416755062 955462 chunk0_b167 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b167 : accumulate 1416755062 955462 chunk0_b167 0 = state0_b167 := by
  decide +kernel

private def chunk1_b167 : List Record := records 48 0x301073f41afd063f416fd053f412fd043f40efd09be424f908be420f907be41cf906be42ef50b3d42af50a3d426f50e3c436f10d3c432f10c3c43eed0f3b43aed10ba440e911b9444e5133844ae1123844edd1337450d913b6456d51535452d51634456d1153445ccd16b34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b167 : chunk1_b167.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b167 : ℕ := eval% accumulate 1416755062 955462 chunk1_b167 state0_b167

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b167 : accumulate 1416755062 955462 chunk1_b167 state0_b167 = state1_b167 := by
  decide +kernel

private def chunk2_b167 : List Record := records 48 0xd2b5a6655ad338a9699a54b4cda95a67d3ad3429169a146b4cdab5867152c336a9619d52b0cf28586852ac3448d619e54accfa9566794ab3429959a24aacd1245667d4aa340a151a04ea8d1a55468d22a340a149a14ea4d1a6526893293489549a348a4d127506913283469941a44aa0d2a64e69132731701054041301044040f01034040b0102404070101404

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b167 : chunk2_b167.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b167 : ℕ := eval% accumulate 1416755062 955462 chunk2_b167 state1_b167

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b167 : accumulate 1416755062 955462 chunk2_b167 state1_b167 = state2_b167 := by
  decide +kernel

private def chunk3_b167 : List Record := records 48 0x2ea1819650c0cc276065d3b033299819c4ac0cda5606751b033c89818f5cbcc72e5e63572f320b5798e5abcc6ad5e64962f322b1798f58bcca2b5e64d5af32ea9799554bccc295e65d4af332a1799850bccd275e6792af33e91799f46bcd0215e65d6ae32cb5719758b8cb2c5c6655ae336a9719a54b8ccaa5c6714ae336a5719d50b8ce285c6793ae3409571a048b8d0a35c66162d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b167 : chunk3_b167.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b167 : ℕ := eval% accumulate 1416755062 955462 chunk3_b167 state2_b167

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b167 : accumulate 1416755062 955462 chunk3_b167 state2_b167 = state3_b167 := by
  decide +kernel

private def chunk4_b167 : List Record := records 48 0x3e81919e40c8c42e62619731308b989895ac4c42d626156b1316b1898a58c4c42c626395b1324a9899154c4c7aa626454b1320a5899550c4ca286265d3b132a9d899a4cc4cda56267123133491899d44c4cfa1626790b1312b981885cc0c3ae60619730316b5818a5ac0c4ad606216b030eb5818c58c0c5ac606415b031ead818e56c0c6ab6064d530322a9819054c0c929606454b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b167 : chunk4_b167.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b167 : ℕ := eval% accumulate 1416755062 955462 chunk4_b167 state3_b167

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b167 : accumulate 1416755062 955462 chunk4_b167 state3_b167 = state4_b167 := by
  decide +kernel

private def chunk5_b167 : List Record := records 48 0x188db19542d8caa06c670eb6304a9a98154d4c3296a62d3b532299a99448d4cc226a6690b533481a98156d0c32a68615534306a9a18154d0c4296862943431a9da1904cd0caa56865123433285a18458ccc0ac66629533318a5998a52ccc4a9666593333308d99815cc8c32d646156b2302b5918958c8c3ac6463953231aa9918c54c8c8a8646593b23269d91994ac8cea26466d1323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b167 : chunk5_b167.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b167 : ℕ := eval% accumulate 1416755062 955462 chunk5_b167 state4_b167

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b167 : accumulate 1416755062 955462 chunk5_b167 state4_b167 = state5_b167 := by
  decide +kernel

private def chunk6_b167 : List Record := records 31 0x28db47225542f6826554120439f1812af4c48e7a6286bd3125de1872ef0c51b7663cdba32069d19332e8ca977460513930a85c9913ce4cb9b72650db931c85c1943ce0cc1d706212b73128db99042dcc7a16e664f3730e99b18b4ad8c5a46c6351b63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b167 : chunk6_b167.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b167 : ℕ := eval% accumulate 1416755062 955462 chunk6_b167 state5_b167

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b167 : accumulate 1416755062 955462 chunk6_b167 state5_b167 = state6_b167 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b167 :
    records 319 input167 = chunk0_b167 ++ (chunk1_b167 ++ (chunk2_b167 ++ (chunk3_b167 ++ (chunk4_b167 ++ (chunk5_b167 ++ (chunk6_b167)))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid167 : (records 319 input167).all (valid 7) = true := by
  rw [partition_b167]
  simp only [List.all_append, valid0_b167, valid1_b167, valid2_b167, valid3_b167, valid4_b167, valid5_b167, valid6_b167, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b167 : state6_b167 = mask 955462 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered167 :
    accumulate 1416755062 955462 (records 319 input167) 0 = mask 955462 := by
  calc
    accumulate 1416755062 955462 (records 319 input167) 0 = state6_b167 := by
      rw [partition_b167, accumulate_append, edge0_b167, accumulate_append, edge1_b167, accumulate_append, edge2_b167, accumulate_append, edge3_b167, accumulate_append, edge4_b167, accumulate_append, edge5_b167, edge6_b167]
    _ = mask 955462 := lastMask_b167

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage167 (q : ℕ) (lo : 1416755062 ≤ q) (hi : q < 1417710524) :
    Reach weight (range 132) 7 q :=
  certificate 1416755062 955462 319 input167 witnessValid167 witnessCovered167 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1404172150≤q) (hi : q<1417710524) :
    Reach weight (range 132) 7 q := by
  by_cases t164 : q<1408366454
  · exact coverage164 q (by omega) t164
  by_cases t165 : q<1412560758
  · exact coverage165 q (by omega) t165
  by_cases t166 : q<1416755062
  · exact coverage166 q (by omega) t166
  exact coverage167 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
