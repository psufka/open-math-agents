import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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

private def caps8 : List (List (Option ℕ)) := [[none,(some 145781567),none,none,none,none,none],[none,(some 145778681),(some 145781628),none,none,none,none],[none,(some 145774952),(some 145778800),(some 145781747),none,none,none],[none,(some 145767491),(some 145775300),(some 145779148),(some 145782095),none,none],[none,(some 145756260),(some 145768034),(some 145775843),(some 145779691),(some 145782638),none],[none,(some 145743181),(some 145757426),(some 145769200),(some 145777009),(some 145780857),(some 145783804)],[none,(some 145725796),(some 145746128),(some 145760373),(some 145772147),(some 145779956),(some 145783804)],[none,(some 145696767),(some 145729644),(some 145749976),(some 145764221),(some 145775995),(some 145783804)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 145654087),(some 145704576),(some 145737453),(some 145757785),(some 145772030),(some 145783804)],[none,(some 145608170),(some 145665861),(some 145716350),(some 145749227),(some 145769559),(some 145783804)],[none,(some 145538452),(some 145622415),(some 145680106),(some 145730595),(some 145763472),(some 145783804)],[none,(some 145452902),(some 145558784),(some 145642747),(some 145700438),(some 145750927),(some 145783804)],[none,(some 145367453),(some 145485779),(some 145591661),(some 145675624),(some 145733315),(some 145783804)],[none,(some 145255650),(some 145417942),(some 145536268),(some 145642150),(some 145726113),(some 145783804)],[none,(some 145115598),(some 145313341),(some 145475633),(some 145593959),(some 145699841),(some 145783804)],[none,(some 144938135),(some 145199561),(some 145397304),(some 145559596),(some 145677922),(some 145783804)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 144675145),(some 145044017),(some 145305443),(some 145503186),(some 145665478),(some 145783804)],[none,(some 144359886),(some 144793471),(some 145162343),(some 145423769),(some 145621512),(some 145783804)],[none,(some 144053216),(some 144522178),(some 144955763),(some 145324635),(some 145586061),(some 145783804)],[none,(some 143704794),(some 144250959),(some 144719921),(some 145153506),(some 145522378),(some 145783804)],[none,(some 143378061),(some 143966220),(some 144512385),(some 144981347),(some 145414932),(some 145783804)],[none,(some 143067569),(some 143746933),(some 144335092),(some 144881257),(some 145350219),(some 145783804)],[none,(some 142417218),(some 143501154),(some 144180518),(some 144768677),(some 145314842),(some 145783804)],[none,(some 141659097),(some 142886180),(some 143970116),(some 144649480),(some 145237639),(some 145783804)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 140737448),(some 142205262),(some 143432345),(some 144516281),(some 145195645),(some 145783804)],[none,(some 139770186),(some 141325607),(some 142793421),(some 144020504),(some 145104440),(some 145783804)],[none,(some 138395865),(some 140449550),(some 142004971),(some 143472785),(some 144699868),(some 145783804)],[none,(some 137313611),(some 139479801),(some 141533486),(some 143088907),(some 144556721),(some 145783804)],[none,(some 136009139),(some 138540694),(some 140706884),(some 142760569),(some 144315990),(some 145783804)],[none,(some 134535654),(some 137476953),(some 140008508),(some 142174698),(some 144228383),(some 145783804)],[none,(some 132850257),(some 136091075),(some 139032374),(some 141563929),(some 143730119),(some 145783804)],[none,(some 131171671),(some 134903942),(some 138144760),(some 141086059),(some 143617614),(some 145783804)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 129060254),(some 133337861),(some 137070132),(some 140310950),(some 143252249),(some 145783804)],[none,(some 127119796),(some 131591809),(some 135869416),(some 139601687),(some 142842505),(some 145783804)],[none,(some 124515831),(some 130061095),(some 134533108),(some 138810715),(some 142542986),(some 145783804)],[none,(some 121975449),(some 127756649),(some 133301913),(some 137773926),(some 142051533),(some 145783804)],[none,(some 119432143),(some 125707720),(some 131488920),(some 137034184),(some 141506197),(some 145783804)],[none,(some 117175420),(some 123709750),(some 129985327),(some 135766527),(some 141311791),(some 145783804)],[none,(some 113388602),(some 121647433),(some 128181763),(some 134457340),(some 140238540),(some 145783804)],[none,(some 108629810),(some 118933866),(some 127192697),(some 133727027),(some 140002604),(some 145783804)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 103347519),(some 114411010),(some 124715066),(some 132973897),(some 139508227),(some 145783804)],[none,(some 98164519),(some 109623096),(some 120686587),(some 130990643),(some 139249474),(some 145783804)],[none,(some 92418451),(some 104698849),(some 116157426),(some 127220917),(some 137524973),(some 145783804)],[none,(some 87082246),(some 100677282),(some 112957680),(some 124416257),(some 135479748),(some 145783804)],[none,(some 83330458),(some 97386302),(some 110981338),(some 123261736),(some 134720313),(some 145783804)],[none,(some 77855924),(some 94393949),(some 108449793),(some 122044829),(some 134325227),(some 145783804)],[none,(some 71137541),(some 89314501),(some 105852526),(some 119908370),(some 133503406),(some 145783804)],[none,(some 63483145),(some 83417939),(some 101594899),(some 118132924),(some 132188768),(some 145783804)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 55261038),(some 77078181),(some 97012975),(some 115189935),(some 131727960),(some 145783804)],[none,(some 46843630),(some 69316882),(some 91134025),(some 111068819),(some 129245779),(some 145783804)],[none,(some 38851074),(some 63381655),(some 85854907),(some 107672050),(some 127606844),(some 145783804)],[none,(some 31049536),(some 57028034),(some 81558615),(some 104031867),(some 125849010),(some 145783804)],[none,(some 24258297),(some 50984330),(some 76962828),(some 101493409),(some 123966661),(some 145783804)],[none,(some 15366895),(some 46075440),(some 72801473),(some 98779971),(some 123310552),(some 145783804)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 828172),(some 37840147),(some 68548692),(some 95274725),(some 121253223),(some 145783804)],[none,none,(some 25358753),(some 62370728),(some 93079273),(some 119805306),(some 145783804)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 12358285),(some 51337251),(some 88349226),(some 119057771),(some 145783804)],[none,none,none,(some 39084318),(some 78063284),(some 115075259),(some 145783804)],[none,none,none,(some 29801509),(some 69792863),(some 108771829),(some 145783804)],[none,none,none,(some 24738321),(some 66813484),(some 106804838),(some 145783804)],[none,none,none,(some 13702234),(some 63717287),(some 105792450),(some 145783804)],[none,none,none,(some 1666041),(some 53693588),(some 103708641),(some 145783804)],[none,none,none,none,(some 43741204),(some 95768751),(some 145783804)],[none,none,none,none,(some 31900311),(some 93756257),(some 145783804)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 41257392),(some 85115105)],[none,none,none,none,none,(some 41257392),(some 85115105)],[none,none,none,none,none,(some 41257392),(some 85115105)],[none,none,none,none,none,(some 41257392),(some 85115105)],[none,none,none,none,none,(some 41257392),(some 85115105)],[none,none,none,none,none,(some 41257392),(some 85115105)]]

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
private def input111 : ℕ := 0x19950e847135ed4461a5ad04f1f4cd0431d5acc421d60c84a1a5ac84ca34ec8429d60c44b9958c448a05ec04e2550bc4da7764594ba2389dd12054dc8faa6e4696b6236b9a91962c893aa644916b12000dd98002ecc20b7461843a3004dc98124e4c2917260483931431c9832ee0c4937063093831249c18d1ee0c68e70608cb730065b98630dcc2186e60cc3730e5db9892cdcc6156e63c93731c49b98d24dcc19b6c600db630e69b18434d8c4196c618cb630a65b18432d8c5986c628c3631c5db18d2ed8c5976c630b3632051b19226d8c8936c6409b631e4db19022d8c29f6a60cfb53027da9863cd4c21e6a60cf3531675a98a3ad4c71b6a634db531e69a98d34d4c8196a634cb532461a99130d4c8186a654bb53285da9952cd4ca156a614fb43067da1823ed0c09f68620f3430c79a18c3ad0c49d68638e3431a71a18b38d0c51c68638db431a6da19034d0c79a68648cb432265a18f32d0c91868644c343285da18042ccc1a06660503330081998b3eccc51f66620fb331879998b3cccc51e66624f3332075998f3accc71d66634eb332471999138ccc81c6663ce333246d998f36cccb1966654cb332865999332ccca9866650c3330089918342c8c0216462503231081918540c8c69f64630fb231e79918e3cc8c69e64648eb232075919538c8ca1c6464ce3232c6d919436c8cb1a64654d323008d898444c4c1a26260913130289898942c4c4216261d0b130c85898a40c4c4a0626210313247d89913ec4c79f62638fb132c7589953ac4ca1d6265ce3132a71899438c4cb9b62654db133069898246c0c0a3606011b030c89818544c0c2226060d13030489818144c0c0226062d0b031485818942c0c421606190b031881818b40c0c520606250303267d81913ec0c81f6063cfb03267981923cc0c89e60658eb032e71819638c0ca9c60660db032e6d819834c0cc196060532f3009979864abcc2a55e6112af3049579814abcc3a45e61922f30a91798448bcc1a45e60922f30291798a46bcc4a35e6211af30e8d798646bcc6225e62d12f31489799042bcc7a15e6390af31a85799240bcc8a05e64102f31e8179973ebccb1f5e654faf32e7979953cbccc9d5e660eaf33671799a38bccc9c5e668daf300a171854eb8c2275c60d3ae3049d71804eb8c5a65c62932e3129971884cb8c3a65c6352ae31895718b4ab8c5255c63922e31a91718b48b8c8235c63d1ae32689719244b8c8a25c63d12e32e85719642b8caa15c6510ae32e81719640b8caa05c66cfae3347d71993eb8ce1e5c66cf2e33479719c3ab8c1a85a60942d302a1698050b4c3a75a6193ad30a9d69844eb4c1a75a6093ad3029d698c4cb4c5265a62532d31099698e4ab4c6a55a6312ad31695698f48b4c7245a63522d31891699246b4c8a35a6411ad31e8d699344b4c9225a64512d32e85699642b4caa15a6510ad33081699740b4ce1f5a66cfad3347d699c3cb4cd9e5a60152c302a5618052b0c3285861542c308a1618350b0c1285860542c300a161894eb0c4275861d3ac30c9d61854eb0c7265863532c31899618b4cb0c8255863d2ac31c95618d4ab0c9245864522c32091618f48b0c7245864d1ac3248d619146b0cb225865512c32889619344b0cc215865d0ac33281619840b0ce9f58670fac3367d619d3cb0ce1e5861552b308a9598354acc12a5660552b30ca5598552acc2295660d4ab304a5598152acc0295662942b312a1598850acc3a85661942b3189d598b4eacc527566253ab3229959904cacc7a65663932b31a9959934aacc925566452ab32095599448acc9a45664922b32291599746accb23566551ab3288d599744accb22566690ab33285599842accda05666902b33281599e3eacce9f566294aa312a5518852a8c3a9546194aa30aa5518c50a8c5a85462942a312a151904ea8c7a7546393aa31a9d518c4ea8c9a65464932a3229951974aa8cb25546552aa3289551934aa8cba45465922a32a91519448a8cc235465d1aa33289519844a8ce215466d0aa33485519d40a8ce205466d02a33c7d518e50a4c6a852631429316a1498a50a4c8275263d3a931c9d498d4ea4ca265264d3293249949974aa4cb25526552a932895499748a4cb245265522932891499846a4cd225266512933089499c42a4cda15267502933881499e3ea4c9a7506493a83229d41904ea0cba65065932832a9941944ca0cc255065d2a833091419a46a0cca35067112833689419a44a0cea15067d02833c8141984c9ccba64e6692a73329539984a9ccd244e6652273388d399b469ccd234e67512733889399f429ccf214e67d02733c81399d4a98ce254c66d2a633a91319c4898cda44c6751a633e89319e4498cea44a67d1a533c8d299f4494d0214a67d1a433c8d21a04290d02246625da087681dda0676815da047680dda0276805da0076839d20d74831d20b74829d20974821d21772859ca1572851ca1372849ca1172841ca0f72869c21970861c21770859c21570871ba1b6e869ba196e861ba1d6c871b21b6c869b21f6a879aa206887da21e688859a206688d9222648859223628898a256089182236088982265e8957a245e8a572285c89d722a5a8a56a285a89d6a2a588a56228588a95a29568ed443560ed5833560ad58235606d586b4618d185b4614d184b4626cd8933622cd8b3262ac98a32630c58bb1632c18c30636bd8d2f636b98ead638b58fac63cb18eac640ad8fab63cad902a63ea99129642a592a8648a191a864a9d922764a999bbb67

private def chunk0_b111 : List Record := records 48 0x28588a95a29568ed443560ed5833560ad58235606d586b4618d185b4614d184b4626cd8933622cd8b3262ac98a32630c58bb1632c18c30636bd8d2f636b98ead638b58fac63cb18eac640ad8fab63cad902a63ea99129642a592a8648a191a864a9d922764a999bbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b111 : chunk0_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk0_b111 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b111 : accumulate 1181874038 4194304 chunk0_b111 0 = state0_b111 := by
  decide +kernel

private def chunk1_b111 : List Record := records 48 0x26e50939422e5083941ee50d38432e10c3842ee10b3842ae10e37436dd0d37432dd0c3743ad90e36436d90d3643ed50f35440d10fb443cd110b3440cd11b2444c910b2446c5113144ac11230446c1113044cbd12af448bd14ae450b913ae454b514ad450b513ad454b114ac4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b111 : chunk1_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk1_b111 state0_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b111 : accumulate 1181874038 4194304 chunk1_b111 state0_b111 = state1_b111 := by
  decide +kernel

private def chunk2_b111 : List Record := records 48 0x711a73368d399a469ccea24e67112733e85399e429ccfa04e67902733a95319c4a98cda54c67522633891319b4898cea34c67d12633c89319d4894cfa34a6791a533e8929a04294cfa3486791a43408521a0448cc4bb410ed03bb40ced02bb408ed01bb404ed00bb400ed073a41ae9063a416e9053a412e9043a42ee50b3942ae50a394

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b111 : chunk2_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk2_b111 state1_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b111 : accumulate 1181874038 4194304 chunk2_b111 state1_b111 = state2_b111 := by
  decide +kernel

private def chunk3_b111 : List Record := records 48 0x1c9d498d4ea4ca265264d3293249949974aa4cb25526552a932895499748a4cb245265522932891499846a4cd225266512933089499c42a4cda15267502933881499e3ea4c9a7506493a83229d41904ea0cba65065932832a9941944ca0cc255065d2a833091419a46a0cca35067112833689419a44a0cea15067d02833c8141984c9ccba64e6692a73329539984a9ccd244e6652273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b111 : chunk3_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk3_b111 state2_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b111 : accumulate 1181874038 4194304 chunk3_b111 state2_b111 = state3_b111 := by
  decide +kernel

private def chunk4_b111 : List Record := records 48 0x3281599e3eacce9f566294aa312a5518852a8c3a9546194aa30aa5518c50a8c5a85462942a312a151904ea8c7a7546393aa31a9d518c4ea8c9a65464932a3229951974aa8cb25546552aa3289551934aa8cba45465922a32a91519448a8cc235465d1aa33289519844a8ce215466d0aa33485519d40a8ce205466d02a33c7d518e50a4c6a852631429316a1498a50a4c8275263d3a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b111 : chunk4_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk4_b111 state3_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b111 : accumulate 1181874038 4194304 chunk4_b111 state3_b111 = state4_b111 := by
  decide +kernel

private def chunk5_b111 : List Record := records 48 0x367d619d3cb0ce1e5861552b308a9598354acc12a5660552b30ca5598552acc2295660d4ab304a5598152acc0295662942b312a1598850acc3a85661942b3189d598b4eacc527566253ab3229959904cacc7a65663932b31a9959934aacc925566452ab32095599448acc9a45664922b32291599746accb23566551ab3288d599744accb22566690ab33285599842accda05666902b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b111 : chunk5_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk5_b111 state4_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b111 : accumulate 1181874038 4194304 chunk5_b111 state4_b111 = state5_b111 := by
  decide +kernel

private def chunk6_b111 : List Record := records 48 0x3081699740b4ce1f5a66cfad3347d699c3cb4cd9e5a60152c302a5618052b0c3285861542c308a1618350b0c1285860542c300a161894eb0c4275861d3ac30c9d61854eb0c7265863532c31899618b4cb0c8255863d2ac31c95618d4ab0c9245864522c32091618f48b0c7245864d1ac3248d619146b0cb225865512c32889619344b0cc215865d0ac33281619840b0ce9f58670fac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b111 : chunk6_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk6_b111 state5_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b111 : accumulate 1181874038 4194304 chunk6_b111 state5_b111 = state6_b111 := by
  decide +kernel

private def chunk7_b111 : List Record := records 48 0x2e85719642b8caa15c6510ae32e81719640b8caa05c66cfae3347d71993eb8ce1e5c66cf2e33479719c3ab8c1a85a60942d302a1698050b4c3a75a6193ad30a9d69844eb4c1a75a6093ad3029d698c4cb4c5265a62532d31099698e4ab4c6a55a6312ad31695698f48b4c7245a63522d31891699246b4c8a35a6411ad31e8d699344b4c9225a64512d32e85699642b4caa15a6510ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b111 : chunk7_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk7_b111 state6_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b111 : accumulate 1181874038 4194304 chunk7_b111 state6_b111 = state7_b111 := by
  decide +kernel

private def chunk8_b111 : List Record := records 48 0xe8d798646bcc6225e62d12f31489799042bcc7a15e6390af31a85799240bcc8a05e64102f31e8179973ebccb1f5e654faf32e7979953cbccc9d5e660eaf33671799a38bccc9c5e668daf300a171854eb8c2275c60d3ae3049d71804eb8c5a65c62932e3129971884cb8c3a65c6352ae31895718b4ab8c5255c63922e31a91718b48b8c8235c63d1ae32689719244b8c8a25c63d12e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b111 : chunk8_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk8_b111 state7_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b111 : accumulate 1181874038 4194304 chunk8_b111 state7_b111 = state8_b111 := by
  decide +kernel

private def chunk9_b111 : List Record := records 48 0xc89818544c0c2226060d13030489818144c0c0226062d0b031485818942c0c421606190b031881818b40c0c520606250303267d81913ec0c81f6063cfb03267981923cc0c89e60658eb032e71819638c0ca9c60660db032e6d819834c0cc196060532f3009979864abcc2a55e6112af3049579814abcc3a45e61922f30a91798448bcc1a45e60922f30291798a46bcc4a35e6211af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b111 : chunk9_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk9_b111 state8_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b111 : accumulate 1181874038 4194304 chunk9_b111 state8_b111 = state9_b111 := by
  decide +kernel

private def chunk10_b111 : List Record := records 48 0x89918342c8c0216462503231081918540c8c69f64630fb231e79918e3cc8c69e64648eb232075919538c8ca1c6464ce3232c6d919436c8cb1a64654d323008d898444c4c1a26260913130289898942c4c4216261d0b130c85898a40c4c4a0626210313247d89913ec4c79f62638fb132c7589953ac4ca1d6265ce3132a71899438c4cb9b62654db133069898246c0c0a3606011b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b111 : chunk10_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk10_b111 state9_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b111 : accumulate 1181874038 4194304 chunk10_b111 state9_b111 = state10_b111 := by
  decide +kernel

private def chunk11_b111 : List Record := records 48 0x67da1823ed0c09f68620f3430c79a18c3ad0c49d68638e3431a71a18b38d0c51c68638db431a6da19034d0c79a68648cb432265a18f32d0c91868644c343285da18042ccc1a06660503330081998b3eccc51f66620fb331879998b3cccc51e66624f3332075998f3accc71d66634eb332471999138ccc81c6663ce333246d998f36cccb1966654cb332865999332ccca9866650c333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b111 : chunk11_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk11_b111 state10_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b111 : accumulate 1181874038 4194304 chunk11_b111 state10_b111 = state11_b111 := by
  decide +kernel

private def chunk12_b111 : List Record := records 48 0xe5db9892cdcc6156e63c93731c49b98d24dcc19b6c600db630e69b18434d8c4196c618cb630a65b18432d8c5986c628c3631c5db18d2ed8c5976c630b3632051b19226d8c8936c6409b631e4db19022d8c29f6a60cfb53027da9863cd4c21e6a60cf3531675a98a3ad4c71b6a634db531e69a98d34d4c8196a634cb532461a99130d4c8186a654bb53285da9952cd4ca156a614fb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b111 : chunk12_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk12_b111 state11_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b111 : accumulate 1181874038 4194304 chunk12_b111 state11_b111 = state12_b111 := by
  decide +kernel

private def chunk13_b111 : List Record := records 42 0x19950e847135ed4461a5ad04f1f4cd0431d5acc421d60c84a1a5ac84ca34ec8429d60c44b9958c448a05ec04e2550bc4da7764594ba2389dd12054dc8faa6e4696b6236b9a91962c893aa644916b12000dd98002ecc20b7461843a3004dc98124e4c2917260483931431c9832ee0c4937063093831249c18d1ee0c68e70608cb730065b98630dcc2186e60cc373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b111 : chunk13_b111.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b111 : ℕ := eval% accumulate 1181874038 4194304 chunk13_b111 state12_b111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b111 : accumulate 1181874038 4194304 chunk13_b111 state12_b111 = state13_b111 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b111 :
    records 666 input111 = chunk0_b111 ++ (chunk1_b111 ++ (chunk2_b111 ++ (chunk3_b111 ++ (chunk4_b111 ++ (chunk5_b111 ++ (chunk6_b111 ++ (chunk7_b111 ++ (chunk8_b111 ++ (chunk9_b111 ++ (chunk10_b111 ++ (chunk11_b111 ++ (chunk12_b111 ++ (chunk13_b111))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid111 : (records 666 input111).all (valid 7) = true := by
  rw [partition_b111]
  simp only [List.all_append, valid0_b111, valid1_b111, valid2_b111, valid3_b111, valid4_b111, valid5_b111, valid6_b111, valid7_b111, valid8_b111, valid9_b111, valid10_b111, valid11_b111, valid12_b111, valid13_b111, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b111 : state13_b111 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered111 :
    accumulate 1181874038 4194304 (records 666 input111) 0 = mask 4194304 := by
  calc
    accumulate 1181874038 4194304 (records 666 input111) 0 = state13_b111 := by
      rw [partition_b111, accumulate_append, edge0_b111, accumulate_append, edge1_b111, accumulate_append, edge2_b111, accumulate_append, edge3_b111, accumulate_append, edge4_b111, accumulate_append, edge5_b111, accumulate_append, edge6_b111, accumulate_append, edge7_b111, accumulate_append, edge8_b111, accumulate_append, edge9_b111, accumulate_append, edge10_b111, accumulate_append, edge11_b111, accumulate_append, edge12_b111, edge13_b111]
    _ = mask 4194304 := lastMask_b111

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage111 (q : ℕ) (lo : 1181874038 ≤ q) (hi : q < 1186068342) :
    Reach weight (range 132) 7 q :=
  certificate 1181874038 4194304 666 input111 witnessValid111 witnessCovered111 q lo hi

private def input112 : ℕ := 0x327d23710a65834138813b41226d6b210c896321148d5b213a8143210e8573111679731108996b0118a1530140894b012a8d62f132756ae138a14ac13e9952b1144e210c350c87988645d1bf23691e90b56ec89aa744297b921cb5c92050e48a2e6e441935226c5a9195cd4912a6a49d4b5246b589000aecc1847660023b3040dd98214e8c2897461443a30a1dd18326e4c0937261093930449c98a1ae4c48d7262c63931431c98a16e4c09770620b3830c59c1842ce0c4157061cab830a55c18528e0c4137061c9b831649c18434dcc11a6e610cb731061b98430dcc4976e630b3731659b98e28dcc6936e6309b731e49b98e24dcc6926e608e3630271b18436d8c19b6c608db630e69b18932d8c3996c618cb630a65b18b30d8c5186c61cc3631c59b18d2cd8c7946c634a363244db19026d8c19f6a608fb53027da9803ed4c21e6a608f3530279a98b3ad4c51d6a620eb53166da99034d4c79a6a644cb532065a99130d4c8186a654bb53285da9952cd4ca166a650ab53107da1873ed0c31f68614fb43067da1893cd0c31e6862ceb431475a18e38d0c61c6862ce3431e6da18e36d0c81a6863cd3432465a19132d0c7996864cc3432461a19130d0ca97686010b330881998140ccc61f6662cfb33147d998c3cccc59e66628f333127999903accc79d66644e3332071998f38ccc99b66648db332a69999434ccc99a66658cb332a65999432cccb986660113230e85918442c8c1a16462503230e81918640c8c2a06463cfb231c7d918d3ec8c81e6463cf3231c79918d3cc8c99d64648eb232275919338c8cb9b64658db232a6d919436c8ca9a64660cb232e65918046c4c1a26260913130289898044c4c4a1626210b130e85898542c4c6206262903131281898840c4c89f62640fb131e7d89913cc4c81e62658eb132875899638c4ca9c62650e3133269899834c4cc196260d1b03048d818146c0c3226061513030689818144c0c4a16061d0b03188181923ec0c89f60640fb03267981923cc0c89e60658eb032a7581943ac0cc1c6065ce3032c71819836c0cb9b60664d303306981834cbcc1265e60532f3009979874abcc3255e6112af3069579824abcc0a55e62122f30e91798648bcc2a45e61122f30691798248bcc5a35e6291af3128d798846bcc3a35e6191af31a89798b44bcc8215e6390af32681799240bcc8a05e64102f31e8179973ebcca9f5e660f2f32e7979963cbccd1d5e664eaf33075799b38bccd1c5e664e2f3346d798150b8c0285c6193ae30a9d71844eb8c1a75c6093ae3029d71804eb8c5a65c62932e3129971884cb8c3a65c6392ae31a95718c4ab8c5a55c63922e31a91719146b8c8235c63d1ae31c8d719344b8c9225c64512e32089719742b8cb215c6550ae32885719740b8cb205c66cfae3347d719c3cb8cd9e5c668f2e308a1698350b4c1285a60542d300a169884eb4c3a75a6193ad30a9d69844eb4c1a75a6093ad31899698b4cb4c5265a62532d31c95698d4ab4c8245a63d22d31c91698d48b4c9235a6451ad3208d698f46b4ca225a64d12d32489699144b4cba15a6590ad32a85699840b4ce1f5a66cfad33879699b3cb4c02a5860d4ac304a5618152b0c0295861d42c30ca1618550b0c2285860d42c304a1618150b0c527586253ac3109d61874eb0c3275863932c31a99618c4cb0c8a5586412ac31e95618e4ab0c6a55864922c32291619048b0c7a4586511ac3268d619246b0c8a35865912c32a89619444b0c9a2586610ac32e85619a40b0cca05866102c33a7d619c3eb0cd9f58674f2c33879618654acc2aa5661152b306a9598254acc0aa5660152b30ea5598652acc2295660d4ab304a5598152acc5a85662942b312a1598850acc3a85661942b31a9d598c4eacc5a7566293ab3249959914cacc8265663d32b3269559924aacc8a55665122b32691599248accba3566591ab32a8d599446accc225665d12b33485599942accda05666902b33c7d598b52a8c529546254aa310a5518752a8c3295463942a31aa1518c50a8c5a85462942a3209d518f4ea8c727546353aa3289951934ca8c9265464532a32e9551964aa8caa5546512aa32e91519648a8caa45465122a3308d519746a8cd225466512a33089519c42a8cda15467502a33881519b40a8cf1f5463942931aa1498c50a4c5a8526453a93209d498f4ea4c727526353a932c9949954ca4ca265264d3293249949974aa4cb25526552a932895499748a4cb24526552293328d499846a4cd225266512933a85499c42a4cda1526750293388149934ea0c927506453a832e9941964ca0caa6506612a833291419848a0cd23506651a833889419b44a0cea15067d02833c8141984c9ccd254e6652a733691399a489ccca44e6711a73368d399d449cce224e67d0a733c85399f409ccf204e6752a633895319b4a98cea44c67122633c8d319d4698cfa24c67912633c91299d4894cfa34a6791a534085299f4690cf23486810a434089198976821da0776819da0576811da0376809da0176801da107483dd20e74835d20c7482dd20a74825d21772859ca1572851ca1372849ca1172869c21970861c21770859c21c6e86dba1a6e865ba1d6c871b21b6c869b2206a87daa1e6a881a21f688859a206688d92226488592246288d8a226289582246088d8222608997a255e8917a295c8a172275c8a96a295a8a16a275a8a96229588a1622a568a55a3b510d583b560cd582b5608d5873461ad18634616d18534612d189b3624cd8bb262cc98ab2632c58c3162ec58cb0630c18daf634bd8e2e636b98ead638b58fac63cb1902b63ead8f2b640a99129642a592a8648a192a764a999bbb67

private def chunk0_b112 : List Record := records 48 0x275a8a96229588a1622a568a55a3b510d583b560cd582b5608d5873461ad18634616d18534612d189b3624cd8bb262cc98ab2632c58c3162ec58cb0630c18daf634bd8e2e636b98ead638b58fac63cb1902b63ead8f2b640a99129642a592a8648a192a764a999bbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b112 : chunk0_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk0_b112 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b112 : accumulate 1186068342 4194304 chunk0_b112 0 = state0_b112 := by
  decide +kernel

private def chunk1_b112 : List Record := records 48 0x14e904ba42ee50b3942ae50a39426e50939422e50d38432e10c3842ee10b38438dd0db7434dd0cb743ad90e36436d90d36440d50fb543cd5103443ed110b3440cd11b2444c910b2448c511b1444c512b0448c111b0444c1132f44abd122f452b9142e44eb9152d452b5142d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b112 : chunk1_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk1_b112 state0_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b112 : accumulate 1186068342 4194304 chunk1_b112 state0_b112 = state1_b112 := by
  decide +kernel

private def chunk2_b112 : List Record := records 48 0x3099399a4a9ccca54e66d227334913999489cce234e66d1a733a89399c449ccfa14e6790a733e81399e409ccea54c6712a633695319d4898ce244c6791a633a8d319f4498cf224c67922533a91299f4694cf234a6810a533e8d219e4690d02148681123312ed043b40eed033b40aed023b406ed013b402ed003b420e907ba41ce906ba418e905ba4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b112 : chunk2_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk2_b112 state1_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b112 : accumulate 1186068342 4194304 chunk2_b112 state1_b112 = state2_b112 := by
  decide +kernel

private def chunk3_b112 : List Record := records 48 0x3681519e3ea8c72852635429318a1498b50a4c8a7526413a931e9d498e4ea4c6a75265932932a9949944ca4c9a65264932932e9549964aa4caa5526512a932e91499648a4caa4526651a93308d499a44a4cca2526750a933885499b42a4cea0526710293269d41924ea0c8a75065d32832c9941954ca0cc255066522833091419a46a0cca35067112833689419d42a0cfa0506790283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b112 : chunk3_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk3_b112 state2_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b112 : accumulate 1186068342 4194304 chunk3_b112 state2_b112 = state3_b112 := by
  decide +kernel

private def chunk4_b112 : List Record := records 48 0x2491599746accb23566551ab3288d599844accba2566690ab33285599b40accd2056678fab316a5518a52a8c4a9546214aa30ea5518652a8c7285463542a318a1518b50a8c528546413aa31e9d518e4ea8c6a75465132a3269951924ca8c8a65465d2aa32c9551954aa8ca255465d22a32c91519548a8ca24546611aa32e8d519a44a8cca25466112a33885519b42a8cea05467102a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b112 : chunk4_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk4_b112 state3_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b112 : accumulate 1186068342 4194304 chunk4_b112 state3_b112 = state4_b112 := by
  decide +kernel

private def chunk5_b112 : List Record := records 48 0x248d619146b0cb225865512c32889619344b0cc215865d0ac33481619940b0cc2058674fac3387d619b3eb0ce9e58670f2c30ca9598554acc22a5660d52b304a9598154acc02a5661d4ab30ca5598452acc1a9566094ab302a5598b50acc5285662542b310a1598750acc328566353ab3189d598b4eacc5275664932b3229959904cacc7a65664d2ab3249559914aacca245664d22b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b112 : chunk5_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk5_b112 state4_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b112 : accumulate 1186068342 4194304 chunk5_b112 state4_b112 = state5_b112 := by
  decide +kernel

private def chunk6_b112 : List Record := records 48 0x1a91699246b4c8a35a6411ad31e8d699444b4c9a25a64912d32289699742b4cb215a6550ad33081699c3eb4cd9f5a670f2d33679698054b0c1a9586094ac302a5618052b0c3a85861942c30aa1618450b0c1a85860942c302a1618a4eb0c4a7586213ac30e9d61864eb0c7265863532c3189961914ab0c8255863d2ac31c95618d4ab0c9245864522c32091618f48b0ca235864d1ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b112 : chunk6_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk6_b112 state5_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b112 : accumulate 1186068342 4194304 chunk6_b112 state5_b112 = state6_b112 := by
  decide +kernel

private def chunk7_b112 : List Record := records 48 0x109971874cb8c7255c6352ae31895718b4ab8c7245c63522e3228d719046b8c7a35c6391ae32689719244b8c8a25c64112e32e85719642b8caa15c6510ae32e81719640b8cd9f5c668fae33879719b3cb8cd1e5c61142d306a1698250b4c0a85a60142d3109d69874eb4c3275a6153ad3089d69834eb4c1275a63132d31699698a4cb4c4a65a6392ad31a95699048b4c7a45a63922d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b112 : chunk7_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk7_b112 state6_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b112 : accumulate 1186068342 4194304 chunk7_b112 state6_b112 = state7_b112 := by
  decide +kernel

private def chunk8_b112 : List Record := records 48 0x49579814abcc4245e61d22f30c91798548bcc2245e60d22f30491798b46bcc5235e6251af3108d798746bcc3235e63512f31689799042bcc7215e64d02f32481799140bcc8205e63d02f32e7d79953ebccc1e5e65cf2f32c79799a3abccc9d5e660eaf33671799a38bccc9c5e668daf302a1718050b8c3275c6153ae3089d71834eb8c1275c6053ae3009d718b4cb8c5265c62532e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b112 : chunk8_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk8_b112 state7_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b112 : accumulate 1186068342 4194304 chunk8_b112 state7_b112 = state8_b112 := by
  decide +kernel

private def chunk9_b112 : List Record := records 48 0x108189913ec4c81f6263cfb13227989903cc4cb1d62650eb132c71899538c4ca1c62664d3133069899832c4c1a3606091b03028d818644c0c2a26060d13030289818942c0c3a1606310303247d81913ec0c81f6064cf303247981913cc0cb1d60654eb032875819838c0cb9c60658e303306d819736c0cc9a60660d303069979824cbcc0a65e60132f30e9579864abcc2255e60d2af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b112 : chunk9_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk9_b112 state8_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b112 : accumulate 1186068342 4194304 chunk9_b112 state8_b112 = state9_b112 := by
  decide +kernel

private def chunk10_b112 : List Record := records 48 0x1e71999336ccc91b66654d3332869999334cccb1966654cb332865999730ccc0226461d0b230885918342c8c4a06461d03230c81918540c8c79f64638fb231a7d91903cc8c79e64638f3231a7991933ac8c91d64644eb232671919736c8cb1b64654db23286d919534c8cc196465ccb23008d898344c4c1226260513130089898942c4c4216261d0b130a85898c40c4c520626250313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b112 : chunk10_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk10_b112 state9_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b112 : accumulate 1186068342 4194304 chunk10_b112 state9_b112 = state10_b112 := by
  decide +kernel

private def chunk11_b112 : List Record := records 48 0x2069a98f34d4c8996a640cb532261a99030d4ca976a650bb532a59a9942cd4ca156a620fb430e7da1863ed0c29f6860cfb431279a1863cd0c59d68628eb431c71a18c38d0c59c6863cdb431c6da19034d0c79a68648cb432265a18f32d0c99868648c3432261a1952ed0c0216661103330281998c3eccc59f66628fb331879998b3cccc51e66624f3332075998f3accc89c66640e333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b112 : chunk11_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk11_b112 state10_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b112 : accumulate 1186068342 4194304 chunk11_b112 state10_b112 = state11_b112 := by
  decide +kernel

private def chunk12_b112 : List Record := records 48 0xa51c18826e0c3937062c93830869b98234dcc2196e620c3730861b9892edcc6166e62cb3731c51b98d26dcc6136e63c93731c49b98d24dcc11c6c604e363086db18336d8c11b6c61cd3631265b18732d8c3196c614cb631661b18a30d8c3986c638b3631a59b18f28d8c6946c6489b63204db1833ed4c11f6a604fb53007da9843cd4c11e6a604f3531675a98a3ad4c41d6a62cdb53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b112 : chunk12_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk12_b112 state11_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b112 : accumulate 1186068342 4194304 chunk12_b112 state11_b112 = state12_b112 := by
  decide +kernel

private def chunk13_b112 : List Record := records 48 0x1132d6023142a60281129602551ac5e264ead5c2714295827d32a562289c42186a190f310c8ba37e46d23d216add91354e8852f724396b9240a1c9145cdc88326a44d8b5232b9a92254d493a96a48d6b120015d98308ecc004766081bb30429d18512e8c288746143ba3064dc98126e4c2127260893931435c9891ae4c58c726286393142dc9812ee0c41670618b3830859c1882ae0c39570614ab83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b112 : chunk13_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk13_b112 state12_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b112 : accumulate 1186068342 4194304 chunk13_b112 state12_b112 = state13_b112 := by
  decide +kernel

private def chunk14_b112 : List Record := records 9 0x327d23710a65834138813b41226d6b210c896321148d5b213a8143210e85731116797311

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid14_b112 : chunk14_b112.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state14_b112 : ℕ := eval% accumulate 1186068342 4194304 chunk14_b112 state13_b112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge14_b112 : accumulate 1186068342 4194304 chunk14_b112 state13_b112 = state14_b112 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b112 :
    records 681 input112 = chunk0_b112 ++ (chunk1_b112 ++ (chunk2_b112 ++ (chunk3_b112 ++ (chunk4_b112 ++ (chunk5_b112 ++ (chunk6_b112 ++ (chunk7_b112 ++ (chunk8_b112 ++ (chunk9_b112 ++ (chunk10_b112 ++ (chunk11_b112 ++ (chunk12_b112 ++ (chunk13_b112 ++ (chunk14_b112)))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid112 : (records 681 input112).all (valid 7) = true := by
  rw [partition_b112]
  simp only [List.all_append, valid0_b112, valid1_b112, valid2_b112, valid3_b112, valid4_b112, valid5_b112, valid6_b112, valid7_b112, valid8_b112, valid9_b112, valid10_b112, valid11_b112, valid12_b112, valid13_b112, valid14_b112, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b112 : state14_b112 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered112 :
    accumulate 1186068342 4194304 (records 681 input112) 0 = mask 4194304 := by
  calc
    accumulate 1186068342 4194304 (records 681 input112) 0 = state14_b112 := by
      rw [partition_b112, accumulate_append, edge0_b112, accumulate_append, edge1_b112, accumulate_append, edge2_b112, accumulate_append, edge3_b112, accumulate_append, edge4_b112, accumulate_append, edge5_b112, accumulate_append, edge6_b112, accumulate_append, edge7_b112, accumulate_append, edge8_b112, accumulate_append, edge9_b112, accumulate_append, edge10_b112, accumulate_append, edge11_b112, accumulate_append, edge12_b112, accumulate_append, edge13_b112, edge14_b112]
    _ = mask 4194304 := lastMask_b112

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage112 (q : ℕ) (lo : 1186068342 ≤ q) (hi : q < 1190262646) :
    Reach weight (range 132) 7 q :=
  certificate 1186068342 4194304 681 input112 witnessValid112 witnessCovered112 q lo hi

private def input113 : ℕ := 0xd1a87023c92e6c264d296c2651236c22ca2e6a200fad682193aa642391aa642752266226ce2c6026d12a602393ac5e2653a95c24932c5a2893285826d42a562893a856281429542652bd23c91d91156e88ca97443173923ab1b12354d48f2e664658b2248b191225ec4922f604a162f20019d98516e8c18b746085ba30a25d1802ae4c2137261093930c45c98222e4c3107261483930c3dc9851ee4c58d7262c63930261c1872ee0c09770614ab830e51c18628e0c6127062893830469b98532dcc4986e61cc373125db98c2adcc6946e6409b731e49b98e24dcc8116e63c8b730075b18338d8c09c6c614db63086db18336d8c01b6c620d3630e69b18534d8c21a6c620cb630e65b18632d8c5986c628c363185db18f2cd8c6966c63cab631c55b19128d8c8146c634a363244db19126d8c8136c63c9b631079a9843cd4c59d6a628eb531075a98d38d4c51c6a638db531a6da99134d4c81a6a634d3532465a98f32d4c9986a654bb532a59a9942cd4ca156a620fb430e7da1863ed0c29f68624f3430a79a18c3ad0c51d68638e3431a71a18f36d0c71b68640d3431e69a19332d0c91968644cb432065a18f32d0c99868658bb432a59a18540ccc1a06660903330281998c3eccc59f66628fb331a79998c3cccc59e66628f3332075998f3accc71d66634eb332671999138ccc81c6663ce333266d999236ccc89b66654d3332869999334cccb9966654cb332865999630ccca986660913230289918044c8c3a1646150b230885918342c8c4a06462103230c8191903ec8c79f64638fb231a7d91913cc8c79e64638f3231a7991933ac8c91d64658e3232a71919438c8c99c6465cdb232c6d919536c8cc1a6465cd323048d898146c4c0236261513130889898344c4c1226260113131685898a42c4c4a16261d0b131881898b40c4c4a062648fb13227d89903ec4c79f6264cf313247989903cc4c79e6265ceb132c7589953ac4ca1d6265ce3132c71899538c4cb9b62660d3133065898446c0c1a3606051b03008d818744c0c3226061513030889818344c0c1226060513031885818b42c0c521606250b031085818e40c0c62060648fb03227d81943cc0c99e60648f3032e7581963ac0ca9d60660e3032e71819836c0cc9a60660d303089979824cbcc0a65e60132f3109579874abcc2a55e6112af3069579824abcc0a55e62522f31091798748bcc2a45e61122f3168d798946bcc4235e61d1af31c89798d44bcc6225e62d12f32485799142bcc8215e63d0af32681799240bcc8a05e64102f3307d79973ebccb9e5e668eaf33275799b38bccd1c5e60d42e304a1718150b8c0285c61d3ae30c9d71854eb8c2275c60d3ae3049d71814eb8c6265c62d32e3149971894cb8c7255c6352ae31895718f48b8c7245c63522e3248d719146b8c8235c63d1ae32689719244b8c8a25c65d0ae32c85719542b8ca215c66102e32e81719c3eb8cd9f5c668fae33879719b3cb8c0295a61142d306a1698250b4c0a85a60142d3109d69874eb4c3275a6153ad3089d698d4cb4c6265a62d32d3149969904ab4c7a55a6392ad31a95699048b4c7a45a63922d31a91699346b4c9235a6451ad3208d698f46b4ca225a64d12d32489699742b4cb215a6550ad33081699c3eb4cd9f5a674f2d33879699b3cb4c12a5860552c300a9618452b0c1a9586094ac302a5618052b0c4285861d42c30ca1618550b0c2285860d42c304a1618150b0c5a7586293ac3129d61884eb0c3a75863d32c31c99618d4cb0c626586492ac3229561904ab0c7a55864922c32291619048b0c7a4586511ac3268d619246b0cba25865912c32a89619444b0cc215866902c33281619840b0ce9f58670fac33a79618654acc2aa5661152b306a9598254acc0aa566214ab30ea5598652acc2a9566114ab306a5598252acc5a85662942b312a1598850acc3a8566393ab31a9d598c4eacc5a75664932b3229959904cacc7a6566512ab3269559924aaccaa45665122b32691599746accb23566551ab3288d599844accba2566690ab33285599c40accda05666902b33c7d598b52a8c529546254aa310a5518752a8c7285463542a318a1518b50a8c8a7546413aa31e9d518e4ea8c6a75465532a3289951934ca8c9265465d2aa32c9551954aa8ca255465d22a32c91519548a8cc235466912a33289519844a8ce215466d0aa33a81519c40a8c72852635429318a149924ea4c8a7526413a931e9d49964ca4caa6526513293269949974aa4cb25526552a933091499748a4cb24526651a93308d499a44a4cca2526750a933885499b42a4cea0526513a83269d41924ea0c8a75065d32832c9941954ca0cca5506612a833491419948a0cc245066d1a83348d419946a0ce225066d12833a85419f40a0cf205066532733099399a4a9ccca54e66d227334913999489ccea34e6711a73368d399d449ccfa14e6790a733a95319c4a98cda54c67522633891319f4698cf234c67d12633c8931a04298cfa44a67922533e8d299e4694d0214a67d1a43408521a1448cd02246629da0976821da0776819da0576811da0376809da0176801da107483dd20e74835d20c7482dd20a74825d21772859ca1572851ca1372849ca1172869c21970861c21770875ba1c6e86dba1a6e865ba1d6c871b21b6c881aa1f6a879aa20688859a206688d9222648859225628918a23628898a256089182236088982275e8997a255e8a972295c8a172275c8a96a295a8a16a2b588a96229588a1622a568a55a3b500d9843560ed5833560ad5823561ed1873461ad18634616d18a33626cd893362ec98b3262ac98cb1630c58bb1632c18c30636bd8e2e636b98f2d63ab58e2d640b18fac63cb1902b63ead902a644a590a964aa1922864c9d92a764a999bbb67

private def chunk0_b113 : List Record := records 48 0x29588a1622a568a55a3b500d9843560ed5833560ad5823561ed1873461ad18634616d18a33626cd893362ec98b3262ac98cb1630c58bb1632c18c30636bd8e2e636b98f2d63ab58e2d640b18fac63cb1902b63ead902a644a590a964aa1922864c9d92a764a999bbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b113 : chunk0_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk0_b113 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b113 : accumulate 1190262646 4194304 chunk0_b113 0 = state0_b113 := by
  decide +kernel

private def chunk1_b113 : List Record := records 48 0x2ee50b3942ae50a39426e50939422e50d38432e10c3842ee10eb7438dd0db7434dd0cb743ad90e36436d9103543ed50f35440d110b3440cd11b2444c910b244ac51231446c5113144ac11230446c1113044ebd132f44abd152e452b9142e44eb9152d452b5142d456b1152c4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b113 : chunk1_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk1_b113 state0_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b113 : accumulate 1190262646 4194304 chunk1_b113 state0_b113 = state1_b113 := by
  decide +kernel

private def chunk2_b113 : List Record := records 48 0x194a9ccda44e66922733291399d469cce234e66d1a733a89399f429ccf214e6752a633895319b4a98cea44c67122633e8d319e4698cfa24c67912634085319f4894cf244a67d1a533c8d29a04294cfa3486810a43428919a0448cc53b412ed043b40eed033b40aed023b406ed013b402ed003b420e907ba41ce906ba418e905ba414e904ba4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b113 : chunk2_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk2_b113 state1_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b113 : accumulate 1190262646 4194304 chunk2_b113 state1_b113 = state2_b113 := by
  decide +kernel

private def chunk3_b113 : List Record := records 48 0x1ca1498d50a4c628526493a93229d49904ea4c7a75265932932a9949944ca4c9a65265d2a932c9549954aa4cc245265d22932c91499946a4cc235266912933289499d42a4ce215266d0a933a8149944ea0c9a7506493a83229d41974ca0cb26506553283329541984aa0cd245066522833091419b46a0cd23506651a833889419b44a0cea15067d02833c8141994c9ccc264e6692a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b113 : chunk3_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk3_b113 state2_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b113 : accumulate 1190262646 4194304 chunk3_b113 state2_b113 = state3_b113 := by
  decide +kernel

private def chunk4_b113 : List Record := records 48 0x2a91599448acc9a45665d1ab32c8d599546acca235666112b32e89599a42accca15667102b33681599a40accf1f5662d4aa314a5518952a8c4295461d4aa31ca1518d50a8c6285462d42a3229d51904ea8c7a7546393aa31a9d51954ca8ca265464d32a3249951974aa8cb25546552aa32895519748a8cb245465522a3308d519a44a8cca25466112a33885519b42a8cea05467102a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b113 : chunk4_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk4_b113 state3_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b113 : accumulate 1190262646 4194304 chunk4_b113 state3_b113 = state4_b113 := by
  decide +kernel

private def chunk5_b113 : List Record := records 48 0x1e95619248b0c8a45864122c31e91619446b0c9a3586491ac32e89619644b0caa25865112c33085619a40b0cca05866102c33a7d619c3eb0ce9e5861952b30aa9598454acc1aa5660952b302a9598852acc3a9566194ab30aa5598452acc1a9566094ab316a1598a50acc4a85662142b30ea1598e4eacc6a7566313ab3169d59924cacc8a65664132b31e9959944aacc9a5566492ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b113 : chunk5_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk5_b113 state4_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b113 : accumulate 1190262646 4194304 chunk5_b113 state4_b113 = state5_b113 := by
  decide +kernel

private def chunk6_b113 : List Record := records 48 0x1e91698e48b4c6a45a64d1ad3248d699146b4c8235a63d1ad32889699344b4c9225a65d0ad32c85699542b4cc205a670fad3367d699d3cb4ce1e5a66cf2d304a9618154b0c02a586114ac306a5618252b0c0a9586014ac310a1618750b0c3285861542c308a1618350b0c1285860542c3169d618a4eb0c4a7586213ac30e9d618f4cb0c7265863532c3189961924ab0c8a5586412ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b113 : chunk6_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk6_b113 state5_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b113 : accumulate 1190262646 4194304 chunk6_b113 state5_b113 = state6_b113 := by
  decide +kernel

private def chunk7_b113 : List Record := records 48 0x1899718b4cb8c5265c62532e31c95718d4ab8c6255c63d22e31c91718d48b8c9235c6451ae3208d718f46b8c9a25c64912e32289719742b8cb215c6550ae32885719840b8cba05c670fae3367d719a3eb8ce1e5c66cf2e300a5698450b4c1a85a60942d302a1698050b4c4275a61d3ad30c9d69854eb4c2275a63532d31899698b4cb4c5265a6412ad31e95698e4ab4c6a55a64122d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b113 : chunk7_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk7_b113 state6_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b113 : accumulate 1190262646 4194304 chunk7_b113 state6_b113 = state7_b113 := by
  decide +kernel

private def chunk8_b113 : List Record := records 48 0x29979804cbcc4255e61d2af30a9579844abcc1a55e6092af30295798948bcc4245e61d22f30a91798448bcc5a35e6251af3108d798746bcc7225e63512f31889798b44bcc9215e6450af32085798f42bcc9a05e64902f32281799040bccc1f5e65cfaf32e79799a3abccc9d5e66ce2f33471798350b8c1285c60542e300a171874eb8c3275c6153ae3089d71834eb8c1275c6053ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b113 : chunk8_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk8_b113 state7_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b113 : accumulate 1190262646 4194304 chunk8_b113 state7_b113 = state8_b113 := by
  decide +kernel

private def chunk9_b113 : List Record := records 48 0x1e7d89933cc4c91e62640f3131e7989973ac4cb1d62654eb132875899738c4cb1c62654e3132e6d899834c4cc19626111b03068d818146c0c0236061d13030c89818544c0c2226060d13030489818144c0c6216062d0b031485818942c0c421606390303188181923ec0c89f60650f303267981923cc0cb9d60658eb032a75819838c0cb9c60660db033269819834c0c2265e60932f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b113 : chunk9_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk9_b113 state8_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b113 : accumulate 1190262646 4194304 chunk9_b113 state8_b113 = state9_b113 := by
  decide +kernel

private def chunk10_b113 : List Record := records 48 0x2a61998244c8c0a26460113230e85918542c8c2216460d0b231281918840c8c32064640fb231e7d918e3ec8c69f64644f3231e79918e3cc8c69e6464ceb232475919638c8ca9c64650e3232671919736c8cb1b64654db233069919734c8c123626051b13008d898544c4c2226260d13130489898044c4c5a1626290b131285898742c4c6206262d0313128189923ec4c89f62640fb13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b113 : chunk10_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk10_b113 state9_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b113 : accumulate 1190262646 4194304 chunk10_b113 state9_b113 = state10_b113 := by
  decide +kernel

private def chunk11_b113 : List Record := records 48 0xa7da1893cd0c29e68630eb431475a18e38d0c69c6863cdb431c6da19034d0c79a6864ccb432465a19132d0c8196863ccb432661a1962ed0ca966861503330681998240ccc0a066630fb33167d998a3eccc69e66630f3331679998a3cccc81d6663ceb331c75998d3accc99c66644e3332071998f38ccc99b66648db33226d999534ccca1a6664cd3332e65999532ccca1966658c333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b113 : chunk11_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk11_b113 state10_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b113 : accumulate 1190262646 4194304 chunk11_b113 state10_b113 = state11_b113 := by
  decide +kernel

private def chunk12_b113 : List Record := records 48 0x271b18536d8c21b6c60cdb63006db18834d8c39a6c614d3630869b18832d8c3996c618cb631661b18a30d8c6176c63cb3631a59b18f2ad8c7156c644a3632051b18d28d8c9136c6449b63204db18f26d8c41e6a610f3531675a98a3ad4c41d6a634e3531471a98e36d4c69b6a644d3532069a98d34d4c9196a63ccb532661a9952ed4ca966a650b3532855a9883ed0c39f68618fb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b113 : chunk12_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk12_b113 state11_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b113 : accumulate 1190262646 4194304 chunk12_b113 state11_b113 = state12_b113 := by
  decide +kernel

private def chunk13_b113 : List Record := records 48 0x32a5d10c5ce48eac6c48d53523cb9991962c8922c644897b1248bd812858bc8006766145ba3062dd18216e8c28974600ab93084dc98424e4c311726088b930c41c98520e4c30f726147b931635c98b18e4c0987061cbb83025dc1852ae0c39470618a3831849c18a24e0c11a6e614cb731261b98730dcc4976e630ab731a51b99026dcc7926e63893732045b98f22dcc01d6c60ce363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b113 : chunk13_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk13_b113 state12_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b113 : accumulate 1190262646 4194304 chunk13_b113 state12_b113 = state13_b113 := by
  decide +kernel

private def chunk14_b113 : List Record := records 21 0x346a1c08f24b9b09934a5b099448db08b28b9a8803eb5a0864ea9908e46a9909d4899889b38b1809b44a9808e4eb178994ea570924cb168a24ca1609b50a958a24ea158a050a550994af48f24764455ba2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid14_b113 : chunk14_b113.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state14_b113 : ℕ := eval% accumulate 1190262646 4194304 chunk14_b113 state13_b113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge14_b113 : accumulate 1190262646 4194304 chunk14_b113 state13_b113 = state14_b113 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b113 :
    records 693 input113 = chunk0_b113 ++ (chunk1_b113 ++ (chunk2_b113 ++ (chunk3_b113 ++ (chunk4_b113 ++ (chunk5_b113 ++ (chunk6_b113 ++ (chunk7_b113 ++ (chunk8_b113 ++ (chunk9_b113 ++ (chunk10_b113 ++ (chunk11_b113 ++ (chunk12_b113 ++ (chunk13_b113 ++ (chunk14_b113)))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid113 : (records 693 input113).all (valid 7) = true := by
  rw [partition_b113]
  simp only [List.all_append, valid0_b113, valid1_b113, valid2_b113, valid3_b113, valid4_b113, valid5_b113, valid6_b113, valid7_b113, valid8_b113, valid9_b113, valid10_b113, valid11_b113, valid12_b113, valid13_b113, valid14_b113, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b113 : state14_b113 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered113 :
    accumulate 1190262646 4194304 (records 693 input113) 0 = mask 4194304 := by
  calc
    accumulate 1190262646 4194304 (records 693 input113) 0 = state14_b113 := by
      rw [partition_b113, accumulate_append, edge0_b113, accumulate_append, edge1_b113, accumulate_append, edge2_b113, accumulate_append, edge3_b113, accumulate_append, edge4_b113, accumulate_append, edge5_b113, accumulate_append, edge6_b113, accumulate_append, edge7_b113, accumulate_append, edge8_b113, accumulate_append, edge9_b113, accumulate_append, edge10_b113, accumulate_append, edge11_b113, accumulate_append, edge12_b113, accumulate_append, edge13_b113, edge14_b113]
    _ = mask 4194304 := lastMask_b113

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage113 (q : ℕ) (lo : 1190262646 ≤ q) (hi : q < 1194456950) :
    Reach weight (range 132) 7 q :=
  certificate 1190262646 4194304 693 input113 witnessValid113 witnessCovered113 q lo hi

private def input114 : ℕ := 0x2cca37a258ca672220c2c6e251327682591a76821ccb16420d0af642092af602112ae602153ac6026d2a8602194ac5e264fad5c27d1a95c28d2275c20552b5a2712ab5828512b5827922a5828532a5627d32a562285c52126e190a470486297c46d13e23a91e91b48f489aa764415ba232b5b91560d892296c4756b522ac9991f60c882057660823b30831d18318e8c28b7460c5ba3042dd18812e8c38974608a3931045c98620e4c290726287b93123dc9851ee4c48e7262c6b931435c98032e0c1987061cbb83065dc1862ce0c41570628a3831051c18c26e0c4937063893831a49c18c24e0c6917062c8b831a41c18d1ee0c60f70614cb730865b98132dcc4986e61cc3730a61b9892edcc6966e638a3731851b99026dcc8926e63c93730275b1803ad8c29c6c60ce3630c6db18536d8c41a6c614d3631465b18832d8c3196c630c3631661b18a30d8c7976c638bb631a5db18c2ed8c8166c63cb3631c59b18f2ad8c7156c634ab632251b19028d8c7946c638a363244db19026d8c7936c618fb530e79a9853cd4c21e6a630eb531675a98a3ad4c61c6a644d3532069a98f34d4c8996a640cb531e65a99430d4c9986a644c3532c5da9942ed4ca966a624fb43107da1873ed0c31f68614fb431479a1893cd0c31e68638eb431a75a18c3ad0c71c68634e3431e6da19134d0c81a6863cd3432665a19232d0cb1868650c3432661a1952ed0c121666050b330a81998440ccc120666010333187d998b3eccc51f66638f3331a79998b3cccc91d66644eb331e75999338ccc91c66644e3332071999336ccc91b6665cd3332c69999534ccca1a6664cd3332e65999632ccca9966650cb332e61998344c8c0a2646210b230e85918642c8c2a1646110b230685918b40c8c3a064644fb23207d918f3ec8c71f64648f323227991903cc8c79e64638f3232a7591943ac8c99d64648eb232e71919638c8ca9c64650e3232c6d919536c8ca1b64660d3233065918246c4c0a36261913130a89898344c4c1226260513130089898b42c4c521626250b131085898742c4c6a0626310313267d89923ec4c89f6263cfb13267989923cc4cb9d62658eb132a7589943ac4cb9b62664d3133069898048c0c2236060d1b03008d818744c0c3226061113030689818c42c0c521606250b031c81818c40c0c5a060644fb03287981923cc0cb1d60654eb033071819936c0cc1b60664d303069979824cbcc0265e6212af30e9579864abcc2a55e6112af30695798948bcc4245e61d22f30c91798548bcc6235e62d1af3148d798946bcc4235e63912f31a89798c44bcc9215e6450af32085799340bcc9205e64502f3307d79973ebccc1e5e668eaf33275799b38bccd1c5e61142e306a1718250b8c0a85c60142e3109d71874eb8c2a75c6113ae3069d718c4cb8c5a65c62932e31299718e4ab8c6a55c6312ae32091718f48b8c7245c63522e3248d719146b8c8235c63d1ae32889719344b8c9225c64512e32e85719642b8caa15c66102e3387d719b3eb8ce1e5c66cf2e300a5698550b4c2285a60d42d304a1698150b4c0285a6253ad3109d69874eb4c3275a6153ad3089d698e4cb4c6a65a63132d31699698a4cb4c8255a63d2ad31c95699148b4c8245a63d22d31c91698d48b4c9a35a6491ad3228d699046b4cb225a65512d32889699344b4cc215a65d0ad32c85699940b4cc205a674fad3387d699d3cb4ce1e5a66cf2d306a9618254b0c0aa5860152c308a5618352b0c129586054ac300a5618850b0c3a85861942c30aa1618450b0c1a85862d3ac3149d61894eb0c4275861d3ac32099618f4cb0c7265863532c3249561914ab0c8255863d2ac32691619248b0c8a45864122c31e91619546b0ca235864d1ac32e89619644b0caa25865112c33285619842b0cd205866502c33a7d619d3cb0c3aa5661952b30aa9598454acc1aa5660952b302a9598952acc4295661d4ab30ca5598552acc2295660d4ab318a1598b50acc5285662542b310a1598e4eacc6a7566313ab3169d59934cacc9265664532b32099598f4caccaa5566512ab3269559924aaccb245665522b32891599348accba3566591ab32a8d599844accda1566690ab33285599c40accda056678fab318a5518b52a8c529546254aa310a5518e50a8c6a85463142a3229d51904ea8c7a7546393aa32c9951954ca8ca265464d32a32e9551964aa8caa5546512aa32e91519648a8caa4546651aa3308d519a44a8cca2546750aa33885519b42a8cea05467102a320a1498f50a4c72852635429318a149924ea4c8a7526413a931e9d49974ca4cb26526553293289949934ca4cba5526592a932a95499848a4cba4526691a93328d499846a4cda25266912933289499d42a4ce215266d0a933a8149954ea0ca275064d3a83249d41984ca0cba6506593283329541984aa0cd245066522833091419b46a0cd23506651a833a89419c44a0cda2506790a833a85419f40a0cf205066532733099399b4a9ccd254e6652a733891399b489ccd244e6751a73388d399b469ccea24e67d0a733c85399d4a98ce254c67522633e8d319e4698cfa24c67912634085319f4894cf244a67d1a533c8d29a04294d0224868512334089198b76829da0976821da0776819da0576811da0376809da0176801da1174841d20f74839d20d74831d20b74829d21772859ca1572851ca1372849ca1a70865c2187085dc21d6e871ba1b6e869ba196e875b21c6c86db2206a87daa2168881a222668859a206688d9222648958a246288d8a226289582246088d82275e8997a2a5c8a572285c89d722a5a8a56a285a8ad622a588a5622a568ed4036612d5843560ed5833560ad5883461ed1873461ad18634616d18a33626cd893362ec98b3262ac98cb1630c58cb0630c18e2f636bd8e2e636b98f2d63ab58e2d640b18fac63cb1902b642a9902a646a5912964aa1932764a9d9bbb67

private def chunk0_b114 : List Record := records 48 0x285a8ad622a588a5622a568ed4036612d5843560ed5833560ad5883461ed1873461ad18634616d18a33626cd893362ec98b3262ac98cb1630c58cb0630c18e2f636bd8e2e636b98f2d63ab58e2d640b18fac63cb1902b642a9902a646a5912964aa1932764a9d9bbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b114 : chunk0_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk0_b114 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b114 : accumulate 1194456950 4194304 chunk0_b114 0 = state0_b114 := by
  decide +kernel

private def chunk1_b114 : List Record := records 48 0x1ee9073a41ae9063a416e9053a42ee50b3942ae50a39426e50939434e10cb8430e10bb843add0e37436dd0d37432dd0eb6438d90db6440d50fb5442d11034444cd10b3440cd11b2444c912b1448c511b1444c512b0448c111b044ebd132f454b914ae450b913ae454b514ad4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b114 : chunk1_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk1_b114 state0_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b114 : accumulate 1194456950 4194304 chunk1_b114 state0_b114 = state1_b114 := by
  decide +kernel

private def chunk2_b114 : List Record := records 48 0xf21506750a833e81419e40a0cca64e66132733695399a4a9ccca54e67122733691399a489ccea34e6711a73368d399d449ccfa14e6790a733a95319c4a98cea44c67d1a633c8d319f4498cf224c6810a633e91299e4894cfa34a6791a53408529a04490d0a246681123316ed053b412ed043b40eed033b40aed023b406ed013b402ed003b422e9083a4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b114 : chunk2_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk2_b114 state1_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b114 : accumulate 1194456950 4194304 chunk2_b114 state1_b114 = state2_b114 := by
  decide +kernel

private def chunk3_b114 : List Record := records 48 0x3881519050a4c7a85263942931aa1498c50a4c927526453a93209d498f4ea4cba65265932932a9949944ca4c9a65265d2a932c9549954aa4cc245265d2293348d499946a4cc235266d12933489499944a4cea1526710a933685499d40a4caa7506513a83269d41924ea0cc265065d32832c9941994aa0cc255066922833291419848a0cda3506691a83328d419d44a0ce225066d1283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b114 : chunk3_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk3_b114 state2_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b114 : accumulate 1194456950 4194304 chunk3_b114 state2_b114 = state3_b114 := by
  decide +kernel

private def chunk4_b114 : List Record := records 48 0x289559934aacc9255665922b32a91599448acc9a45665d1ab32c8d599546accc225666d0ab33485599942acce205666d02b33c7d598c52a8c5a9546294aa312a5518852a8c7285463542a318a151914ea8c8275463d3aa31c9d51964ca8caa65465132a3269951974aa8cb25546552aa32895519748a8cb245465522a3328d519846a8cd225466512a33a85519c42a8cda15467502a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b114 : chunk4_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk4_b114 state3_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b114 : accumulate 1194456950 4194304 chunk4_b114 state3_b114 = state4_b114 := by
  decide +kernel

private def chunk5_b114 : List Record := records 48 0x1e95619348b0c9245864522c32091618f48b0caa3586511ac3268d619744b0cb225865512c32889619942b0cc215866902c33281619d3eb0ce9e5861d52b30ca9598554acc22a5660d52b304a9598154acc4a9566214ab30ea5598652acc2a9566114ab306a5598c50acc5a85662942b312a1598850acc727566353ab3189d598b4eacc9a65664932b3229959904cacc7a6566552ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b114 : chunk5_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk5_b114 state4_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b114 : accumulate 1194456950 4194304 chunk5_b114 state4_b114 = state5_b114 := by
  decide +kernel

private def chunk6_b114 : List Record := records 48 0x1e91698e48b4c6a45a64d1ad3248d699146b4c8235a65912d32a89699444b4c9a25a6610ad32e85699642b4cca05a66102d33a7d699c3eb4ce9e5a670f2d33679698354b0c12a5860552c300a9618452b0c1a9586094ac302a5618052b0c4285861d42c30ca1618550b0c2285860d42c3169d618a4eb0c4a7586213ac30e9d61904cb0c7a65863932c31a9961924ab0c8a5586412ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b114 : chunk6_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk6_b114 state5_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b114 : accumulate 1194456950 4194304 chunk6_b114 state5_b114 = state6_b114 := by
  decide +kernel

private def chunk7_b114 : List Record := records 48 0x149971894cb8c7255c6352ae31895719048b8c7a45c63922e31a91719246b8c8a35c6411ae31e8d719444b8c9a25c64912e32289719742b8cb215c6550ae33081719c3eb8cd9f5c670f2e33679718052b4c2a85a61142d306a1698250b4c0a85a60142d3129d69884eb4c3a75a6193ad30a9d69844eb4c7265a63532d31899698b4cb4c5265a6412ad31e95698e4ab4c8a45a64122d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b114 : chunk7_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk7_b114 state6_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b114 : accumulate 1194456950 4194304 chunk7_b114 state6_b114 = state7_b114 := by
  decide +kernel

private def chunk8_b114 : List Record := records 48 0x326981834cbcc1265e60132f3109579874abcc3255e6152af3089579834abcc4a45e62122f30e91798648bcc2a45e6311af3168d798a46bcc4a35e6211af31c89798d44bcc6225e6490af32285799042bcc9a05e64902f3228179983ebccb9f5e660f2f3347579993abccd9c5e668e2f308a1718350b8c1285c60542e300a171884eb8c3a75c6153ae3089d71834eb8c6265c62d32e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b114 : chunk8_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk8_b114 state7_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b114 : accumulate 1194456950 4194304 chunk8_b114 state7_b114 = state8_b114 := by
  decide +kernel

private def chunk9_b114 : List Record := records 48 0xc89898544c4c1a26260913130289898044c4c5a1626290b131285898842c4c3a1626350313188189933ec4c91f62644fb131e7d89933cc4c91e6265ceb132c7589953ac4ca1d6265cdb133269899834c4c024606111b03068d818046c0c3a26061913030889818344c0c621606290b031285818e40c0c6206062d0303227d81943cc0c91e60658eb032a75819838c0cc9b60660db03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b114 : chunk9_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk9_b114 state8_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b114 : accumulate 1194456950 4194304 chunk9_b114 state8_b114 = state9_b114 := by
  decide +kernel

private def chunk10_b114 : List Record := records 48 0x2271999038ccc99b66648db332e69999634ccca9a66650d3332669999732cccb1966654cb332865999730ccc1a26460513231085918742c8c321646150b230885918342c8c5a06461d0323227d91903ec8c79f64638fb23247991913cc8c81e6463cf3231c7991953ac8ca1d6464ceb232475919738c8cb1c64654e3232871919636c8ca9b64650db233069919832c8c123626051b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b114 : chunk10_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk10_b114 state9_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b114 : accumulate 1194456950 4194304 chunk10_b114 state9_b114 = state10_b114 := by
  decide +kernel

private def chunk11_b114 : List Record := records 48 0x2065a98f32d4ca186a64cc3532261a9962ed4ca176a654b353127da1883ed0c39f68618fb430a7da18a3cd0c49e68618f3431c75a18d3ad0c61d68638e3431a71a18f36d0c89a68640d3431e69a19332d0c91968658c3432861a19330d0ca97686090b330285998540ccc2206660903330081998c3eccc59f66628fb331c79998d3cccc59e66648eb332275998f3accc99c66648e333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b114 : chunk11_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk11_b114 state10_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b114 : accumulate 1194456950 4194304 chunk11_b114 state10_b114 = state11_b114 := by
  decide +kernel

private def chunk12_b114 : List Record := records 48 0x1c51b98c28dcc8136e64493731e49b9813ad8c01d6c614e3630671b18636d8c29b6c620d3630a69b18a32d8c4196c618cb631861b18b30d8c5186c63cbb631c5db18d2ed8c6176c640b3631e59b18e2cd8c7956c638ab631a55b19128d8c8146c63ca3631c51b19226d8c8136c63c9b630c7da9873cd4c29e6a610f3531875a98b3ad4c51d6a630e3532269a99034d4c79a6a644cb53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b114 : chunk12_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk12_b114 state11_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b114 : accumulate 1194456950 4194304 chunk12_b114 state11_b114 = state12_b114 := by
  decide +kernel

private def chunk13_b114 : List Record := records 48 0x3ab5a91564cc8fb0644102bb30411d98418e8c18c746145ba3062dd18216e8c4097461c4ba30451c98822e4c310726148393143dc9891ee4c28f7262473931635c98a1ae4c0197060cc3830e5dc1832ee0c31670620ab831451c18828e0c613706249b831c49c18d24e0c612706348b831645c18d20e0c68f706307b830a65b98432dcc0996e624c3730e61b98530dcc4976e634b373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b114 : chunk13_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk13_b114 state12_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b114 : accumulate 1194456950 4194304 chunk13_b114 state12_b114 = state13_b114 := by
  decide +kernel

private def chunk14_b114 : List Record := records 33 0x16651bd12c6533911061637128993b412c8d3b410e658b2106857b2104957b01089573010a9d6301369543010ca562f1327d6ae13e8d4ae146913ae102a95ad138955ac142895ac13c9152c1429952b13e9952b1142e2909370c8523824314be23689f11d48f48da47a44d53b220add1195adc8ab06c4914b62

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid14_b114 : chunk14_b114.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state14_b114 : ℕ := eval% accumulate 1194456950 4194304 chunk14_b114 state13_b114

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge14_b114 : accumulate 1194456950 4194304 chunk14_b114 state13_b114 = state14_b114 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b114 :
    records 705 input114 = chunk0_b114 ++ (chunk1_b114 ++ (chunk2_b114 ++ (chunk3_b114 ++ (chunk4_b114 ++ (chunk5_b114 ++ (chunk6_b114 ++ (chunk7_b114 ++ (chunk8_b114 ++ (chunk9_b114 ++ (chunk10_b114 ++ (chunk11_b114 ++ (chunk12_b114 ++ (chunk13_b114 ++ (chunk14_b114)))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid114 : (records 705 input114).all (valid 7) = true := by
  rw [partition_b114]
  simp only [List.all_append, valid0_b114, valid1_b114, valid2_b114, valid3_b114, valid4_b114, valid5_b114, valid6_b114, valid7_b114, valid8_b114, valid9_b114, valid10_b114, valid11_b114, valid12_b114, valid13_b114, valid14_b114, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b114 : state14_b114 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered114 :
    accumulate 1194456950 4194304 (records 705 input114) 0 = mask 4194304 := by
  calc
    accumulate 1194456950 4194304 (records 705 input114) 0 = state14_b114 := by
      rw [partition_b114, accumulate_append, edge0_b114, accumulate_append, edge1_b114, accumulate_append, edge2_b114, accumulate_append, edge3_b114, accumulate_append, edge4_b114, accumulate_append, edge5_b114, accumulate_append, edge6_b114, accumulate_append, edge7_b114, accumulate_append, edge8_b114, accumulate_append, edge9_b114, accumulate_append, edge10_b114, accumulate_append, edge11_b114, accumulate_append, edge12_b114, accumulate_append, edge13_b114, edge14_b114]
    _ = mask 4194304 := lastMask_b114

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage114 (q : ℕ) (lo : 1194456950 ≤ q) (hi : q < 1198651254) :
    Reach weight (range 132) 7 q :=
  certificate 1194456950 4194304 705 input114 witnessValid114 witnessCovered114 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1181874038≤q) (hi : q<1198651254) :
    Reach weight (range 132) 7 q := by
  by_cases t111 : q<1186068342
  · exact coverage111 q (by omega) t111
  by_cases t112 : q<1190262646
  · exact coverage112 q (by omega) t112
  by_cases t113 : q<1194456950
  · exact coverage113 q (by omega) t113
  exact coverage114 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
