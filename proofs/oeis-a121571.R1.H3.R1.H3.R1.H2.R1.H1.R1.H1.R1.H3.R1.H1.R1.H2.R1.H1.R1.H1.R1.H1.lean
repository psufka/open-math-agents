import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

namespace Index81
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

end Index81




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
  rw [Index81.index_iff,Limits.bounded k c cap q check bound,row]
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

namespace FourthSwapNumeral.R81
open FourthWindowWitness
abbrev firstStart : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW1 : List Nat := [53153165,53195159,53272362,53307739,53372452,53479898,53543581,53579032,53622998,53635442,53657361,53683633,53690835,53708447,53720992,53727079,53729550,53733515,53737476,53738377,53740158,53740781,53740976,53741205,53741263,53741314]
abbrev firstH1 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW2 : List Nat := [52514241,52657388,53061960]
abbrev firstH2 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW3 : List Nat := [51687639,52185903,52273510]
abbrev firstH3 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW4 : List Nat := [50800025,51209769,51575134]
abbrev firstH4 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW5 : List Nat := [49463717,50009053,50500506]
abbrev firstH5 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW6 : List Nat := [47960124,48196060,49269311]
abbrev firstH6 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW7 : List Nat := [47465747]
abbrev firstH7 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW8 : List Nat := [47206994]
abbrev firstH8 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW9 : List Nat := [45482493]
abbrev firstH9 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW10 : List Nat := [43437268]
abbrev firstH10 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW11 : List Nat := [42677833]
abbrev firstH11 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW12 : List Nat := [42282747]
abbrev firstH12 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW13 : List Nat := [41460926]
abbrev firstH13 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW14 : List Nat := [40146288]
abbrev firstH14 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW15 : List Nat := [39685480]
abbrev firstH15 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW16 : List Nat := [37203299]
abbrev firstH16 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW17 : List Nat := [35564364]
abbrev firstH17 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW18 : List Nat := [33806530]
abbrev firstH18 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW19 : List Nat := [31924181]
abbrev firstH19 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW20 : List Nat := [31268072]
abbrev firstH20 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW21 : List Nat := [29210743]
abbrev firstH21 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW22 : List Nat := [27762826]
abbrev firstH22 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW23 : List Nat := [27015291]
abbrev firstH23 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW24 : List Nat := [23032779]
abbrev firstH24 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW25 : List Nat := [16729349]
abbrev firstH25 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW26 : List Nat := [14762358]
abbrev firstH26 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW27 : List Nat := [13749970]
abbrev firstH27 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW28 : List Nat := [11666161]
abbrev firstH28 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW29 : List Nat := [3726271]
abbrev firstH29 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstW30 : List Nat := [0]
abbrev firstH30 : List Nat := [367999712,361331339,353258148,342301960,326833650,304986946,278074609,245846196,209930592,168263395]
abbrev firstSteps : List Segment := [(firstW1,firstH1),(firstW2,firstH2),(firstW3,firstH3),(firstW4,firstH4),(firstW5,firstH5),(firstW6,firstH6),(firstW7,firstH7),(firstW8,firstH8),(firstW9,firstH9),(firstW10,firstH10),(firstW11,firstH11),(firstW12,firstH12),(firstW13,firstH13),(firstW14,firstH14),(firstW15,firstH15),(firstW16,firstH16),(firstW17,firstH17),(firstW18,firstH18),(firstW19,firstH19),(firstW20,firstH20),(firstW21,firstH21),(firstW22,firstH22),(firstW23,firstH23),(firstW24,firstH24),(firstW25,firstH25),(firstW26,firstH26),(firstW27,firstH27),(firstW28,firstH28),(firstW29,firstH29),(firstW30,firstH30)]
abbrev secondStart : List Nat := [168263395,209930592,245846196,278074609,304986946,326833650,342301960,353258148,361331339,367999712]
abbrev secondW1 : List Nat := [6668373]
abbrev secondH1 : List Nat := [125170605,174931768,216598965,252514569,284742982,311655319,333502023,348970333,359926521,367999712]
abbrev secondW2 : List Nat := [8073191]
abbrev secondH2 : List Nat := [79247780,133243796,183004959,224672156,260587760,292816173,319728510,341575214,357043524,367999712]
abbrev secondW3 : List Nat := [10956188]
abbrev secondH3 : List Nat := [27349738,90203968,144199984,193961147,235628344,271543948,303772361,330684698,352531402,367999712]
abbrev secondW4 : List Nat := [15468310]
abbrev secondH4 : List Nat := [0,42818048,105672278,159668294,209429457,251096654,287012258,319240671,346153008,367999712]
abbrev secondW5 : List Nat := [21846704]
abbrev secondH5 : List Nat := [0,0,64664752,127518982,181514998,231276161,272943358,308858962,341087375,367999712]
abbrev secondW6 : List Nat := [26912337]
abbrev secondH6 : List Nat := [0,0,16894810,91577089,154431319,208427335,258188498,299855695,335771299,367999712]
abbrev secondW7 : List Nat := [32228413]
abbrev secondH7 : List Nat := [0,0,0,49123223,123805502,186659732,240655748,290416911,332084108,367999712]
abbrev secondW8 : List Nat := [35915604]
abbrev secondH8 : List Nat := [0,0,0,7886934,85038827,159721106,222575336,276571352,326332515,367999712]
abbrev secondW9 : List Nat := [41667197]
abbrev secondH9 : List Nat := [0,0,0,0,49554131,126706024,201388303,264242533,318238549,367999712]
abbrev secondW10 : List Nat := [49761163]
abbrev secondH10 : List Nat := [0,0,0,0,9276830,99315294,176467187,251149466,314003696,367999712]
abbrev secondW11 : List Nat := [53996016]
abbrev secondH11 : List Nat := [0,0,0,0,0,63272846,153311310,230463203,305145482,367999712]
abbrev secondW12 : List Nat := [62854230]
abbrev secondH12 : List Nat := [0,0,0,0,0,33401212,126127076,216165540,293317433,367999712]
abbrev secondW13 : List Nat := [74682279]
abbrev secondH13 : List Nat := [0,0,0,0,0,7069049,108083491,200809355,290847819,367999712]
abbrev secondW14 : List Nat := [77151893]
abbrev secondH14 : List Nat := [0,0,0,0,0,0,84220942,185235384,277961248,367999712]
abbrev secondW15 : List Nat := [90038464]
abbrev secondH15 : List Nat := [0,0,0,0,0,0,67527105,174259406,275273848,367999712]
abbrev secondW16 : List Nat := [92725864]
abbrev secondH16 : List Nat := [0,0,0,0,0,0,44648613,160252969,266985270,367999712]
abbrev secondW17 : List Nat := [101014442]
abbrev secondH17 : List Nat := [0,0,0,0,0,0,17663109,145663055,261267411,367999712]
abbrev secondW18 : List Nat := [106732301]
abbrev secondH18 : List Nat := [0,0,0,0,0,0,0,124395410,252395356,367999712]
abbrev secondW19 : List Nat := [115604356]
abbrev secondH19 : List Nat := [0,0,0,0,0,0,0,105552859,239999766,367999712]
abbrev secondW20 : List Nat := [127999946]
abbrev secondH20 : List Nat := [0,0,0,0,0,0,0,95818845,233552805,367999712]
abbrev secondW21 : List Nat := [134446907]
abbrev secondH21 : List Nat := [0,0,0,0,0,0,0,85828693,230265752,367999712]
abbrev secondW22 : List Nat := [137733960]
abbrev secondH22 : List Nat := [0,0,0,0,0,0,0,57957425,223562653,367999712]
abbrev secondW23 : List Nat := [144437059]
abbrev secondH23 : List Nat := [0,0,0,0,0,0,0,21764414,202394484,367999712]
abbrev secondW24 : List Nat := [165605228]
abbrev secondH24 : List Nat := [0,0,0,0,0,0,0,0,187369642,367999712]
abbrev secondW25 : List Nat := [180630070]
abbrev secondH25 : List Nat := [0,0,0,0,0,0,0,0,179574167,367999712]
abbrev secondW26 : List Nat := [188425545]
abbrev secondH26 : List Nat := [0,0,0,0,0,0,0,0,163401461,367999712]
abbrev secondW27 : List Nat := [204598251]
abbrev secondH27 : List Nat := [0,0,0,0,0,0,0,0,155017894,367999712]
abbrev secondW28 : List Nat := [212981818]
abbrev secondH28 : List Nat := [0,0,0,0,0,0,0,0,142062017,367999712]
abbrev secondW29 : List Nat := [225937695]
abbrev secondH29 : List Nat := [0,0,0,0,0,0,0,0,114740134,367999712]
abbrev secondW30 : List Nat := [253259578]
abbrev secondH30 : List Nat := [0,0,0,0,0,0,0,0,109998895,367999712]
abbrev secondW31 : List Nat := [258000817]
abbrev secondH31 : List Nat := [0,0,0,0,0,0,0,0,64815337,367999712]
abbrev secondW32 : List Nat := [303184375]
abbrev secondH32 : List Nat := [0,0,0,0,0,0,0,0,48715929,367999712]
abbrev secondW33 : List Nat := [319283783]
abbrev secondH33 : List Nat := [0,0,0,0,0,0,0,0,20680861,367999712]
abbrev secondW34 : List Nat := [347318851]
abbrev secondH34 : List Nat := [0,0,0,0,0,0,0,0,3118757,367999712]
abbrev secondW35 : List Nat := [364880955]
abbrev secondH35 : List Nat := [0,0,0,0,0,0,0,0,0,367999712]
abbrev secondW36 : List Nat := [1343680062,1314530161,1271663376,1216084086,1188959287,1149089799,1110187442,1059794824,999126125,952404271,896209115,852975289,821531477,801028172,741675177,732091955,703861323,676398238,658508991,649688660,606809434,557976809,550109154,534601765,511903116,489867686,482667666,461496256,440957825,408099172,389186733,383013614]
abbrev secondH36 : List Nat := [0,0,0,0,0,0,0,0,0,367999712]
abbrev secondSteps : List Segment := [(secondW1,secondH1),(secondW2,secondH2),(secondW3,secondH3),(secondW4,secondH4),(secondW5,secondH5),(secondW6,secondH6),(secondW7,secondH7),(secondW8,secondH8),(secondW9,secondH9),(secondW10,secondH10),(secondW11,secondH11),(secondW12,secondH12),(secondW13,secondH13),(secondW14,secondH14),(secondW15,secondH15),(secondW16,secondH16),(secondW17,secondH17),(secondW18,secondH18),(secondW19,secondH19),(secondW20,secondH20),(secondW21,secondH21),(secondW22,secondH22),(secondW23,secondH23),(secondW24,secondH24),(secondW25,secondH25),(secondW26,secondH26),(secondW27,secondH27),(secondW28,secondH28),(secondW29,secondH29),(secondW30,secondH30),(secondW31,secondH31),(secondW32,secondH32),(secondW33,secondH33),(secondW34,secondH34),(secondW35,secondH35),(secondW36,secondH36)]
end FourthSwapNumeral.R81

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


namespace R81Clip
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint FourthWindowWitness FourthExchange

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
    rw [show max lo win.offset-win.offset+(q-max lo win.offset)=q-win.offset by omega]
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

abbrev cap : ℕ := 297811967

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

private theorem dense_cons (cost : ℕ → ℕ) (dense : List ℕ) (i : ℕ) (tail : List ℕ) :
    FourthExchange.Balanced.runRows cost 5 cap dense (i::tail) =
      FourthQuotientCount.advance 5 cap (cost i)
        (FourthExchange.Balanced.runRows cost 5 cap dense tail) := by
  rw [FourthExchange.Balanced.runRows, strictRows_eq]

theorem append_dense (cost : ℕ → ℕ) (old newer : List ℕ) (dense : List ℕ) :
    FourthExchange.Balanced.runRows cost 8 cap dense (newer ++ old) =
      FourthExchange.Balanced.runRows cost 8 cap (FourthExchange.Balanced.runRows cost 8 cap dense old) newer := by
  induction newer with
  | nil => rfl
  | cons i more ih => rw [List.cons_append,dense_cons,dense_cons,ih]

theorem check_run (cost : ℕ → ℕ) (ids : List ℕ) (steps : List Step)
    (s : Saved) (dense lo hi : List ℕ)
    (weights : ids.map cost = steps.map Step.weight)
    (valid : legal lo hi steps=true) (prior : Corr s dense lo hi) :
    Corr (run s steps) (FourthExchange.Balanced.runRows cost 8 cap dense ids.reverse)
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
      rw [List.reverse_cons,append_dense,dense_cons,pair.1]
      exact ih is (runOne s t) _ t.lo t.hi pair.2 ok.2 start

theorem start (lo hi : List ℕ) : Corr seed [1] lo hi := by
  intro k q _ _ _ _
  cases k with
  | zero => simp [seed,row,unpack,expanded,lookup]
  | succ k => simp [seed,row,unpack,expanded,empty,lookup]

private theorem pack_unpack_local (s : Saved) : pack (unpack s) = s := by
  induction s with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨a,b⟩ := w
    change (a,b) :: pack (unpack rest) = (a,b) :: rest
    rw [ih]

theorem flip (s : Saved) (dense lo hi : List ℕ) (prior : Corr s dense
    (FourthExchange.BalancedWindows.reverseLimits 8 lo) (FourthExchange.BalancedWindows.reverseLimits 8 hi)) :
    Corr (FourthExchange.Numeric.reverseSaved 8 s) (FourthExchange.Balanced.reverseRows 8 dense) lo hi := by
  intro k q hk hq lower upper
  have ix : k<9 := by omega
  have rk : 8-k<9 := by omega
  have again : 8-(8-k)=k := by omega
  have reverse_limit (xs : List ℕ) : limit (FourthExchange.BalancedWindows.reverseLimits 8 xs) (8-k)=limit xs k := by
    simp [limit,FourthExchange.BalancedWindows.reverseLimits,List.getElem?_range rk,again]
  have hit := prior (8-k) q (by omega) hq
    (by rw [reverse_limit]; exact lower) (by rw [reverse_limit]; exact upper)
  have table : unpack (FourthExchange.Numeric.reverseSaved 8 s) =
      FourthExchange.BalancedWindows.reverseTable 8 (unpack s) := by
    calc
      _ = unpack (FourthExchange.Numeric.reverseSaved 8 (pack (unpack s))) :=
        congrArg (fun t => unpack (FourthExchange.Numeric.reverseSaved 8 t)) (pack_unpack_local s).symm
      _ = _ := by rw [FourthExchange.Numeric.reverse_pack, unpack_pack]
  rw [table]
  simpa [FourthExchange.BalancedWindows.reverseTable,FourthExchange.Balanced.reverseRows,row,lookup,List.getElem?_range ix] using hit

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

private theorem transfer_rows {s t : Saved} {dense lo hi : List ℕ}
    (same : ∀ k≤5, row (unpack s) k = row (unpack t) k)
    (corr : Corr t dense lo hi) : Corr s dense lo hi := by
  intro k q hk hq lower upper
  rw [same k hk]
  exact corr k q hk hq lower upper

end R81Clip

namespace R81Clip
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint FourthWindowWitness FourthExchange
open FourthExchange.PureReverse

private def initLo : List ℕ := [0,0,4200434,57941639,111682902,165424216]
private def initHi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
private theorem initOK : Corr seed [1] initLo initHi := start _ _

private def low01Steps : List Step := [⟨53741314,[0,0,4200772,57941748,111682953,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53741263,[0,0,4201254,57942035,111683011,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53741205,[0,0,4202301,57942459,111683240,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53740976,[0,0,4204900,57943277,111683435,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53740781,[0,0,4208205,57945681,111684058,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low01Lo : List ℕ := [0,0,4208205,57945681,111684058,165424216]
private def low01Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low01State : Saved := eval% run seed low01Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low01Edge : run seed low01Steps=low01State := by decide +kernel
private def low01Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap [1] ([0,1,2,3,4] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low01Good : Corr low01State low01Dense low01Lo low01Hi := by
  have weights : ([0,1,2,3,4] : List ℕ).map (Limits.down 65) = low01Steps.map Step.weight := by decide +kernel
  have demand : legal initLo initHi low01Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [0,1,2,3,4] low01Steps seed [1] initLo initHi weights demand initOK
  rw [low01Edge] at model
  exact model

private def low02Steps : List Step := [⟨53740158,[0,0,4214848,57948363,111685839,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53738377,[0,0,4223675,57953225,111686740,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53737476,[0,0,4234072,57961151,111690701,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53733515,[0,0,4246595,57967587,111694666,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53729550,[0,0,4267698,57976145,111697137,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53727079,[0,0,4303942,57994777,111703224,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53720992,[0,0,4341301,58024934,111715769,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53708447,[0,0,4392387,58049748,111733381,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53690835,[0,0,4447780,58083222,111740583,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low02Lo : List ℕ := [0,0,4447780,58083222,111740583,165424216]
private def low02Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low02State : Saved := eval% run low01State low02Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low02Edge : run low01State low02Steps=low02State := by decide +kernel
private def low02Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low01Dense ([5,6,7,8,9,10,11,12,13] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low02Good : Corr low02State low02Dense low02Lo low02Hi := by
  have weights : ([5,6,7,8,9,10,11,12,13] : List ℕ).map (Limits.down 65) = low02Steps.map Step.weight := by decide +kernel
  have demand : legal low01Lo low01Hi low02Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [5,6,7,8,9,10,11,12,13] low02Steps low01State low01Dense low01Lo low01Hi weights demand low01Good
  rw [low02Edge] at model
  exact model

private def low03Steps : List Step := [⟨53683633,[0,0,4508415,58131413,111766855,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53657361,[0,0,4586744,58165776,111788774,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53635442,[0,0,4678605,58222186,111801218,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53622998,[0,0,4821705,58301603,111845184,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53579032,[0,0,5028285,58400737,111880635,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53543581,[0,0,5264127,58571866,111944318,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53479898,[0,0,5471663,58744025,112051764,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53372452,[0,0,5648956,58844115,112116477,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53307739,[0,0,5803530,58956695,112151854,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low03Lo : List ℕ := [0,0,5803530,58956695,112151854,165424216]
private def low03Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low03State : Saved := eval% run low02State low03Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low03Edge : run low02State low03Steps=low03State := by decide +kernel
private def low03Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low02Dense ([14,15,16,17,18,19,20,21,22] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low03Good : Corr low03State low03Dense low03Lo low03Hi := by
  have weights : ([14,15,16,17,18,19,20,21,22] : List ℕ).map (Limits.down 65) = low03Steps.map Step.weight := by decide +kernel
  have demand : legal low02Lo low02Hi low03Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [14,15,16,17,18,19,20,21,22] low03Steps low02State low02Dense low02Lo low02Hi weights demand low02Good
  rw [low03Edge] at model
  exact model

private def low04Steps : List Step := [⟨53272362,[0,0,6013932,59075892,112229057,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53195159,[0,0,6551703,59209091,112271051,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53153165,[0,0,7190627,59704868,112362256,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨53061960,[0,0,7979077,60252587,112766828,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨52657388,[0,0,8450562,60636465,112909975,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨52514241,[0,0,9277164,60964803,113150706,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨52273510,[0,0,9975540,61550674,113238313,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨52185903,[0,0,10951674,62161443,113736577,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨51687639,[0,0,11839288,62639313,113849082,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low04Lo : List ℕ := [0,0,11839288,62639313,113849082,165424216]
private def low04Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low04State : Saved := eval% run low03State low04Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low04Edge : run low03State low04Steps=low04State := by decide +kernel
private def low04Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low03Dense ([23,24,25,26,27,28,29,30,31] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low04Good : Corr low04State low04Dense low04Lo low04Hi := by
  have weights : ([23,24,25,26,27,28,29,30,31] : List ℕ).map (Limits.down 65) = low04Steps.map Step.weight := by decide +kernel
  have demand : legal low03Lo low03Hi low04Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [23,24,25,26,27,28,29,30,31] low04Steps low03State low03Dense low03Lo low03Hi weights demand low03Good
  rw [low04Edge] at model
  exact model

private def low05Steps : List Step := [⟨51575134,[0,0,12913916,63414422,114214447,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨51209769,[0,0,14114632,64123685,114624191,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨50800025,[0,0,15450940,64914657,114923710,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨50500506,[0,0,16682135,65951446,115415163,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨50009053,[0,0,18495128,66691188,115960499,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨49463717,[0,0,19998721,67958845,116154905,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low05Lo : List ℕ := [0,0,19998721,67958845,116154905,165424216]
private def low05Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low05State : Saved := eval% run low04State low05Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low05Edge : run low04State low05Steps=low05State := by decide +kernel
private def low05Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low04Dense ([32,33,34,35,36,37] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low05Good : Corr low05State low05Dense low05Lo low05Hi := by
  have weights : ([32,33,34,35,36,37] : List ℕ).map (Limits.down 65) = low05Steps.map Step.weight := by decide +kernel
  have demand : legal low04Lo low04Hi low05Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [32,33,34,35,36,37] low05Steps low04State low04Dense low04Lo low04Hi weights demand low04Good
  rw [low05Edge] at model
  exact model

private def low06Steps : List Step := [⟨49269311,[0,0,21802285,69268032,117228156,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨48196060,[0,0,22791351,69998345,117464092,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨47960124,[0,0,25268982,70751475,117958469,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low06Lo : List ℕ := [0,0,25268982,70751475,117958469,165424216]
private def low06Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low06State : Saved := eval% run low05State low06Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low06Edge : run low05State low06Steps=low06State := by decide +kernel
private def low06Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low05Dense ([38,39,40] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low06Good : Corr low06State low06Dense low06Lo low06Hi := by
  have weights : ([38,39,40] : List ℕ).map (Limits.down 65) = low06Steps.map Step.weight := by decide +kernel
  have demand : legal low05Lo low05Hi low06Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [38,39,40] low06Steps low05State low05Dense low05Lo low05Hi weights demand low05Good
  rw [low06Edge] at model
  exact model

private def low07Steps : List Step := [⟨47465747,[0,0,29297461,72734729,118217222,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨47206994,[0,0,33826622,76504455,119941723,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low07Lo : List ℕ := [0,0,33826622,76504455,119941723,165424216]
private def low07Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low07State : Saved := eval% run low06State low07Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low07Edge : run low06State low07Steps=low07State := by decide +kernel
private def low07Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low06Dense ([41,42] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low07Good : Corr low07State low07Dense low07Lo low07Hi := by
  have weights : ([41,42] : List ℕ).map (Limits.down 65) = low07Steps.map Step.weight := by decide +kernel
  have demand : legal low06Lo low06Hi low07Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [41,42] low07Steps low06State low06Dense low06Lo low06Hi weights demand low06Good
  rw [low07Edge] at model
  exact model

private def low08Steps : List Step := [⟨45482493,[0,0,37026368,79309115,121986948,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨43437268,[0,0,39002710,80463636,122746383,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low08Lo : List ℕ := [0,0,39002710,80463636,122746383,165424216]
private def low08Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low08State : Saved := eval% run low07State low08Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low08Edge : run low07State low08Steps=low08State := by decide +kernel
private def low08Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low07Dense ([43,44] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low08Good : Corr low08State low08Dense low08Lo low08Hi := by
  have weights : ([43,44] : List ℕ).map (Limits.down 65) = low08Steps.map Step.weight := by decide +kernel
  have demand : legal low07Lo low07Hi low08Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [43,44] low08Steps low07State low07Dense low07Lo low07Hi weights demand low07Good
  rw [low08Edge] at model
  exact model

private def low09Steps : List Step := [⟨42677833,[0,1848775,41534255,81680543,123141469,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨42282747,[0,6928223,44131522,83817002,123963290,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low09Lo : List ℕ := [0,6928223,44131522,83817002,123963290,165424216]
private def low09Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low09Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low08State low09Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Rank0Eq : rankPair (rankAfter low08State low09Steps.reverse 0)=low09Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low09Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low08State low09Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Rank1Eq : rankPair (rankAfter low08State low09Steps.reverse 1)=low09Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low09Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low08State low09Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Rank2Eq : rankPair (rankAfter low08State low09Steps.reverse 2)=low09Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low09Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low08State low09Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Rank3Eq : rankPair (rankAfter low08State low09Steps.reverse 3)=low09Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low09Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low08State low09Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Rank4Eq : rankPair (rankAfter low08State low09Steps.reverse 4)=low09Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low09Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low08State low09Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Rank5Eq : rankPair (rankAfter low08State low09Steps.reverse 5)=low09Rank5 := by decide +kernel
private def low09State : Saved := [low09Rank0,low09Rank1,low09Rank2,low09Rank3,low09Rank4,low09Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Rows (k : ℕ) (hk : k≤5) :
    row (unpack low09State) k = row (unpack (run low08State low09Steps)) k := by
  have point : row (unpack low09State) k = rankAfter low08State low09Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low09Rank0.1,low09Rank0.2⟩ : Window) = rankAfter low08State low09Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low09Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low09Rank1.1,low09Rank1.2⟩ : Window) = rankAfter low08State low09Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low09Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low09Rank2.1,low09Rank2.2⟩ : Window) = rankAfter low08State low09Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low09Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low09Rank3.1,low09Rank3.2⟩ : Window) = rankAfter low08State low09Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low09Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low09Rank4.1,low09Rank4.2⟩ : Window) = rankAfter low08State low09Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low09Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low09Rank5.1,low09Rank5.2⟩ : Window) = rankAfter low08State low09Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low09Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low08State low09Steps k hk)
private def low09Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low08Dense ([45,46] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low09Good : Corr low09State low09Dense low09Lo low09Hi := by
  have weights : ([45,46] : List ℕ).map (Limits.down 65) = low09Steps.map Step.weight := by decide +kernel
  have demand : legal low08Lo low08Hi low09Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [45,46] low09Steps low08State low08Dense low08Lo low08Hi weights demand low08Good
  exact transfer_rows low09Rows model

private def low10Steps : List Step := [⟨41460926,[0,12824785,48389149,85592448,125277928,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨40146288,[0,19164543,52971073,88535437,125738736,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low10Lo : List ℕ := [0,19164543,52971073,88535437,125738736,165424216]
private def low10Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low10Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low09State low10Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Rank0Eq : rankPair (rankAfter low09State low10Steps.reverse 0)=low10Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low10Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low09State low10Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Rank1Eq : rankPair (rankAfter low09State low10Steps.reverse 1)=low10Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low10Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low09State low10Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Rank2Eq : rankPair (rankAfter low09State low10Steps.reverse 2)=low10Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low10Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low09State low10Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Rank3Eq : rankPair (rankAfter low09State low10Steps.reverse 3)=low10Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low10Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low09State low10Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Rank4Eq : rankPair (rankAfter low09State low10Steps.reverse 4)=low10Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low10Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low09State low10Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Rank5Eq : rankPair (rankAfter low09State low10Steps.reverse 5)=low10Rank5 := by decide +kernel
private def low10State : Saved := [low10Rank0,low10Rank1,low10Rank2,low10Rank3,low10Rank4,low10Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Rows (k : ℕ) (hk : k≤5) :
    row (unpack low10State) k = row (unpack (run low09State low10Steps)) k := by
  have point : row (unpack low10State) k = rankAfter low09State low10Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low10Rank0.1,low10Rank0.2⟩ : Window) = rankAfter low09State low10Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low10Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low10Rank1.1,low10Rank1.2⟩ : Window) = rankAfter low09State low10Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low10Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low10Rank2.1,low10Rank2.2⟩ : Window) = rankAfter low09State low10Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low10Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low10Rank3.1,low10Rank3.2⟩ : Window) = rankAfter low09State low10Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low10Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low10Rank4.1,low10Rank4.2⟩ : Window) = rankAfter low09State low10Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low10Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low10Rank5.1,low10Rank5.2⟩ : Window) = rankAfter low09State low10Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low10Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low09State low10Steps k hk)
private def low10Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low09Dense ([47,48] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low10Good : Corr low10State low10Dense low10Lo low10Hi := by
  have weights : ([47,48] : List ℕ).map (Limits.down 65) = low10Steps.map Step.weight := by decide +kernel
  have demand : legal low09Lo low09Hi low10Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [47,48] low10Steps low09State low09Dense low09Lo low09Hi weights demand low09Good
  exact transfer_rows low10Rows model

private def low11Steps : List Step := [⟨39685480,[0,26925842,58850023,92656553,128220917,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨37203299,[3650326,32861069,64129141,96053322,129859852,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low11Lo : List ℕ := [3650326,32861069,64129141,96053322,129859852,165424216]
private def low11Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low11Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low10State low11Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Rank0Eq : rankPair (rankAfter low10State low11Steps.reverse 0)=low11Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low11Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low10State low11Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Rank1Eq : rankPair (rankAfter low10State low11Steps.reverse 1)=low11Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low11Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low10State low11Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Rank2Eq : rankPair (rankAfter low10State low11Steps.reverse 2)=low11Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low11Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low10State low11Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Rank3Eq : rankPair (rankAfter low10State low11Steps.reverse 3)=low11Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low11Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low10State low11Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Rank4Eq : rankPair (rankAfter low10State low11Steps.reverse 4)=low11Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low11Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low10State low11Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Rank5Eq : rankPair (rankAfter low10State low11Steps.reverse 5)=low11Rank5 := by decide +kernel
private def low11State : Saved := [low11Rank0,low11Rank1,low11Rank2,low11Rank3,low11Rank4,low11Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Rows (k : ℕ) (hk : k≤5) :
    row (unpack low11State) k = row (unpack (run low10State low11Steps)) k := by
  have point : row (unpack low11State) k = rankAfter low10State low11Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low11Rank0.1,low11Rank0.2⟩ : Window) = rankAfter low10State low11Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low11Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low11Rank1.1,low11Rank1.2⟩ : Window) = rankAfter low10State low11Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low11Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low11Rank2.1,low11Rank2.2⟩ : Window) = rankAfter low10State low11Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low11Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low11Rank3.1,low11Rank3.2⟩ : Window) = rankAfter low10State low11Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low11Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low11Rank4.1,low11Rank4.2⟩ : Window) = rankAfter low10State low11Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low11Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low11Rank5.1,low11Rank5.2⟩ : Window) = rankAfter low10State low11Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low11Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low10State low11Steps k hk)
private def low11Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low10Dense ([49,50] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low11Good : Corr low11State low11Dense low11Lo low11Hi := by
  have weights : ([49,50] : List ℕ).map (Limits.down 65) = low11Steps.map Step.weight := by decide +kernel
  have demand : legal low10Lo low10Hi low11Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [49,50] low11Steps low10State low10Dense low10Lo low10Hi weights demand low10Good
  exact transfer_rows low11Rows model

private def low12Steps : List Step := [⟨35564364,[11451864,39214690,68425433,99693505,131617686,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨33806530,[18243103,45258394,73021220,102231963,133500035,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low12Lo : List ℕ := [18243103,45258394,73021220,102231963,133500035,165424216]
private def low12Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low12Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low11State low12Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Rank0Eq : rankPair (rankAfter low11State low12Steps.reverse 0)=low12Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low12Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low11State low12Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Rank1Eq : rankPair (rankAfter low11State low12Steps.reverse 1)=low12Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low12Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low11State low12Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Rank2Eq : rankPair (rankAfter low11State low12Steps.reverse 2)=low12Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low12Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low11State low12Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Rank3Eq : rankPair (rankAfter low11State low12Steps.reverse 3)=low12Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low12Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low11State low12Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Rank4Eq : rankPair (rankAfter low11State low12Steps.reverse 4)=low12Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low12Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low11State low12Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Rank5Eq : rankPair (rankAfter low11State low12Steps.reverse 5)=low12Rank5 := by decide +kernel
private def low12State : Saved := [low12Rank0,low12Rank1,low12Rank2,low12Rank3,low12Rank4,low12Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Rows (k : ℕ) (hk : k≤5) :
    row (unpack low12State) k = row (unpack (run low11State low12Steps)) k := by
  have point : row (unpack low12State) k = rankAfter low11State low12Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low12Rank0.1,low12Rank0.2⟩ : Window) = rankAfter low11State low12Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low12Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low12Rank1.1,low12Rank1.2⟩ : Window) = rankAfter low11State low12Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low12Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low12Rank2.1,low12Rank2.2⟩ : Window) = rankAfter low11State low12Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low12Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low12Rank3.1,low12Rank3.2⟩ : Window) = rankAfter low11State low12Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low12Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low12Rank4.1,low12Rank4.2⟩ : Window) = rankAfter low11State low12Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low12Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low12Rank5.1,low12Rank5.2⟩ : Window) = rankAfter low11State low12Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low12Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low11State low12Steps k hk)
private def low12Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low11Dense ([51,52] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low12Good : Corr low12State low12Dense low12Lo low12Hi := by
  have weights : ([51,52] : List ℕ).map (Limits.down 65) = low12Steps.map Step.weight := by decide +kernel
  have demand : legal low11Lo low11Hi low12Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [51,52] low12Steps low11State low11Dense low11Lo low11Hi weights demand low11Good
  exact transfer_rows low12Rows model

private def low13Steps : List Step := [⟨31924181,[27134505,50167284,77182575,104945401,134156144,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨31268072,[41673228,58402577,81435356,108450647,136213473,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low13Lo : List ℕ := [41673228,58402577,81435356,108450647,136213473,165424216]
private def low13Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low13Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low12State low13Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Rank0Eq : rankPair (rankAfter low12State low13Steps.reverse 0)=low13Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low13Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low12State low13Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Rank1Eq : rankPair (rankAfter low12State low13Steps.reverse 1)=low13Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low13Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low12State low13Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Rank2Eq : rankPair (rankAfter low12State low13Steps.reverse 2)=low13Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low13Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low12State low13Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Rank3Eq : rankPair (rankAfter low12State low13Steps.reverse 3)=low13Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low13Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low12State low13Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Rank4Eq : rankPair (rankAfter low12State low13Steps.reverse 4)=low13Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low13Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low12State low13Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Rank5Eq : rankPair (rankAfter low12State low13Steps.reverse 5)=low13Rank5 := by decide +kernel
private def low13State : Saved := [low13Rank0,low13Rank1,low13Rank2,low13Rank3,low13Rank4,low13Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Rows (k : ℕ) (hk : k≤5) :
    row (unpack low13State) k = row (unpack (run low12State low13Steps)) k := by
  have point : row (unpack low13State) k = rankAfter low12State low13Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low13Rank0.1,low13Rank0.2⟩ : Window) = rankAfter low12State low13Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low13Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low13Rank1.1,low13Rank1.2⟩ : Window) = rankAfter low12State low13Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low13Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low13Rank2.1,low13Rank2.2⟩ : Window) = rankAfter low12State low13Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low13Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low13Rank3.1,low13Rank3.2⟩ : Window) = rankAfter low12State low13Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low13Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low13Rank4.1,low13Rank4.2⟩ : Window) = rankAfter low12State low13Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low13Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low13Rank5.1,low13Rank5.2⟩ : Window) = rankAfter low12State low13Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low13Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low12State low13Steps k hk)
private def low13Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low12Dense ([53,54] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low13Good : Corr low13State low13Dense low13Lo low13Hi := by
  have weights : ([53,54] : List ℕ).map (Limits.down 65) = low13Steps.map Step.weight := by decide +kernel
  have demand : legal low12Lo low12Hi low13Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [53,54] low13Steps low12State low12Dense low12Lo low12Hi weights demand low12Good
  exact transfer_rows low13Rows model

private def low14Steps : List Step := [⟨29210743,[56121613,70883971,87613320,110646099,137661390,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨27762826,[70134469,83884439,98646797,115376146,138408925,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low14Lo : List ℕ := [70134469,83884439,98646797,115376146,138408925,165424216]
private def low14Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low14Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low13State low14Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Rank0Eq : rankPair (rankAfter low13State low14Steps.reverse 0)=low14Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low14Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low13State low14Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Rank1Eq : rankPair (rankAfter low13State low14Steps.reverse 1)=low14Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low14Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low13State low14Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Rank2Eq : rankPair (rankAfter low13State low14Steps.reverse 2)=low14Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low14Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low13State low14Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Rank3Eq : rankPair (rankAfter low13State low14Steps.reverse 3)=low14Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low14Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low13State low14Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Rank4Eq : rankPair (rankAfter low13State low14Steps.reverse 4)=low14Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low14Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low13State low14Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Rank5Eq : rankPair (rankAfter low13State low14Steps.reverse 5)=low14Rank5 := by decide +kernel
private def low14State : Saved := [low14Rank0,low14Rank1,low14Rank2,low14Rank3,low14Rank4,low14Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Rows (k : ℕ) (hk : k≤5) :
    row (unpack low14State) k = row (unpack (run low13State low14Steps)) k := by
  have point : row (unpack low14State) k = rankAfter low13State low14Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low14Rank0.1,low14Rank0.2⟩ : Window) = rankAfter low13State low14Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low14Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low14Rank1.1,low14Rank1.2⟩ : Window) = rankAfter low13State low14Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low14Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low14Rank2.1,low14Rank2.2⟩ : Window) = rankAfter low13State low14Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low14Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low14Rank3.1,low14Rank3.2⟩ : Window) = rankAfter low13State low14Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low14Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low14Rank4.1,low14Rank4.2⟩ : Window) = rankAfter low13State low14Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low14Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low14Rank5.1,low14Rank5.2⟩ : Window) = rankAfter low13State low14Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low14Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low13State low14Steps k hk)
private def low14Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low13Dense ([55,56] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low14Good : Corr low14State low14Dense low14Lo low14Hi := by
  have weights : ([55,56] : List ℕ).map (Limits.down 65) = low14Steps.map Step.weight := by decide +kernel
  have demand : legal low13Lo low13Hi low14Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [55,56] low14Steps low13State low13Dense low13Lo low13Hi weights demand low13Good
  exact transfer_rows low14Rows model

private def low15Steps : List Step := [⟨27015291,[85483599,97149760,110899730,125662088,142391437,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨23032779,[104790107,108516378,120182539,133932509,148694867,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low15Lo : List ℕ := [104790107,108516378,120182539,133932509,148694867,165424216]
private def low15Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low15Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low14State low15Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Rank0Eq : rankPair (rankAfter low14State low15Steps.reverse 0)=low15Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low15Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low14State low15Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Rank1Eq : rankPair (rankAfter low14State low15Steps.reverse 1)=low15Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low15Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low14State low15Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Rank2Eq : rankPair (rankAfter low14State low15Steps.reverse 2)=low15Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low15Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low14State low15Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Rank3Eq : rankPair (rankAfter low14State low15Steps.reverse 3)=low15Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low15Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low14State low15Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Rank4Eq : rankPair (rankAfter low14State low15Steps.reverse 4)=low15Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low15Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low14State low15Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Rank5Eq : rankPair (rankAfter low14State low15Steps.reverse 5)=low15Rank5 := by decide +kernel
private def low15State : Saved := [low15Rank0,low15Rank1,low15Rank2,low15Rank3,low15Rank4,low15Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Rows (k : ℕ) (hk : k≤5) :
    row (unpack low15State) k = row (unpack (run low14State low15Steps)) k := by
  have point : row (unpack low15State) k = rankAfter low14State low15Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low15Rank0.1,low15Rank0.2⟩ : Window) = rankAfter low14State low15Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low15Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low15Rank1.1,low15Rank1.2⟩ : Window) = rankAfter low14State low15Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low15Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low15Rank2.1,low15Rank2.2⟩ : Window) = rankAfter low14State low15Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low15Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low15Rank3.1,low15Rank3.2⟩ : Window) = rankAfter low14State low15Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low15Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low15Rank4.1,low15Rank4.2⟩ : Window) = rankAfter low14State low15Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low15Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low15Rank5.1,low15Rank5.2⟩ : Window) = rankAfter low14State low15Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low15Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low14State low15Steps k hk)
private def low15Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low14Dense ([57,58] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low15Good : Corr low15State low15Dense low15Lo low15Hi := by
  have weights : ([57,58] : List ℕ).map (Limits.down 65) = low15Steps.map Step.weight := by decide +kernel
  have demand : legal low14Lo low14Hi low15Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [57,58] low15Steps low14State low14Dense low14Lo low14Hi weights demand low14Good
  exact transfer_rows low15Rows model

private def low16Steps : List Step := [⟨16729349,[121519456,121519456,125245727,136911888,150661858,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨14762358,[151750124,136281814,136281814,140008085,151674246,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low16Lo : List ℕ := [151750124,136281814,136281814,140008085,151674246,165424216]
private def low16Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low16Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low15State low16Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Rank0Eq : rankPair (rankAfter low15State low16Steps.reverse 0)=low16Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low16Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low15State low16Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Rank1Eq : rankPair (rankAfter low15State low16Steps.reverse 1)=low16Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low16Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low15State low16Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Rank2Eq : rankPair (rankAfter low15State low16Steps.reverse 2)=low16Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low16Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low15State low16Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Rank3Eq : rankPair (rankAfter low15State low16Steps.reverse 3)=low16Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low16Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low15State low16Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Rank4Eq : rankPair (rankAfter low15State low16Steps.reverse 4)=low16Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low16Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low15State low16Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Rank5Eq : rankPair (rankAfter low15State low16Steps.reverse 5)=low16Rank5 := by decide +kernel
private def low16State : Saved := [low16Rank0,low16Rank1,low16Rank2,low16Rank3,low16Rank4,low16Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Rows (k : ℕ) (hk : k≤5) :
    row (unpack low16State) k = row (unpack (run low15State low16Steps)) k := by
  have point : row (unpack low16State) k = rankAfter low15State low16Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low16Rank0.1,low16Rank0.2⟩ : Window) = rankAfter low15State low16Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low16Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low16Rank1.1,low16Rank1.2⟩ : Window) = rankAfter low15State low16Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low16Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low16Rank2.1,low16Rank2.2⟩ : Window) = rankAfter low15State low16Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low16Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low16Rank3.1,low16Rank3.2⟩ : Window) = rankAfter low15State low16Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low16Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low16Rank4.1,low16Rank4.2⟩ : Window) = rankAfter low15State low16Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low16Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low16Rank5.1,low16Rank5.2⟩ : Window) = rankAfter low15State low16Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low16Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low15State low16Steps k hk)
private def low16Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low15Dense ([59,60] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low16Good : Corr low16State low16Dense low16Lo low16Hi := by
  have weights : ([59,60] : List ℕ).map (Limits.down 65) = low16Steps.map Step.weight := by decide +kernel
  have demand : legal low15Lo low15Hi low16Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [59,60] low16Steps low15State low15Dense low15Lo low15Hi weights demand low15Good
  exact transfer_rows low16Rows model

private def low17Steps : List Step := [⟨13749970,[187346798,165500094,150031784,150031784,153758055,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨11666161,[225925296,199012959,177166255,161697945,161697945,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low17Lo : List ℕ := [225925296,199012959,177166255,161697945,161697945,165424216]
private def low17Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low17Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low16State low17Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Rank0Eq : rankPair (rankAfter low16State low17Steps.reverse 0)=low17Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low17Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low16State low17Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Rank1Eq : rankPair (rankAfter low16State low17Steps.reverse 1)=low17Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low17Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low16State low17Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Rank2Eq : rankPair (rankAfter low16State low17Steps.reverse 2)=low17Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low17Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low16State low17Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Rank3Eq : rankPair (rankAfter low16State low17Steps.reverse 3)=low17Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low17Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low16State low17Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Rank4Eq : rankPair (rankAfter low16State low17Steps.reverse 4)=low17Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low17Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low16State low17Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Rank5Eq : rankPair (rankAfter low16State low17Steps.reverse 5)=low17Rank5 := by decide +kernel
private def low17State : Saved := [low17Rank0,low17Rank1,low17Rank2,low17Rank3,low17Rank4,low17Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Rows (k : ℕ) (hk : k≤5) :
    row (unpack low17State) k = row (unpack (run low16State low17Steps)) k := by
  have point : row (unpack low17State) k = rankAfter low16State low17Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low17Rank0.1,low17Rank0.2⟩ : Window) = rankAfter low16State low17Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low17Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low17Rank1.1,low17Rank1.2⟩ : Window) = rankAfter low16State low17Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low17Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low17Rank2.1,low17Rank2.2⟩ : Window) = rankAfter low16State low17Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low17Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low17Rank3.1,low17Rank3.2⟩ : Window) = rankAfter low16State low17Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low17Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low17Rank4.1,low17Rank4.2⟩ : Window) = rankAfter low16State low17Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low17Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low17Rank5.1,low17Rank5.2⟩ : Window) = rankAfter low16State low17Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low17Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low16State low17Steps k hk)
private def low17Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low16Dense ([61,62] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low17Good : Corr low17State low17Dense low17Lo low17Hi := by
  have weights : ([61,62] : List ℕ).map (Limits.down 65) = low17Steps.map Step.weight := by decide +kernel
  have demand : legal low16Lo low16Hi low17Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [61,62] low17Steps low16State low16Dense low16Lo low16Hi weights demand low16Good
  exact transfer_rows low17Rows model

private def low18Steps : List Step := [⟨3726271,[261879980,229651567,202739230,180892526,165424216,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩,⟨0,[297795584,261879980,229651567,202739230,180892526,165424216],[297811968,291143595,283070404,272114216,256645906,234799202]⟩]
private def low18Lo : List ℕ := [297795584,261879980,229651567,202739230,180892526,165424216]
private def low18Hi : List ℕ := [297811968,291143595,283070404,272114216,256645906,234799202]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low18Rank0 : ℕ × ℕ := eval% rankPair (rankAfter low17State low18Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Rank0Eq : rankPair (rankAfter low17State low18Steps.reverse 0)=low18Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low18Rank1 : ℕ × ℕ := eval% rankPair (rankAfter low17State low18Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Rank1Eq : rankPair (rankAfter low17State low18Steps.reverse 1)=low18Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low18Rank2 : ℕ × ℕ := eval% rankPair (rankAfter low17State low18Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Rank2Eq : rankPair (rankAfter low17State low18Steps.reverse 2)=low18Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low18Rank3 : ℕ × ℕ := eval% rankPair (rankAfter low17State low18Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Rank3Eq : rankPair (rankAfter low17State low18Steps.reverse 3)=low18Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low18Rank4 : ℕ × ℕ := eval% rankPair (rankAfter low17State low18Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Rank4Eq : rankPair (rankAfter low17State low18Steps.reverse 4)=low18Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def low18Rank5 : ℕ × ℕ := eval% rankPair (rankAfter low17State low18Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Rank5Eq : rankPair (rankAfter low17State low18Steps.reverse 5)=low18Rank5 := by decide +kernel
private def low18State : Saved := [low18Rank0,low18Rank1,low18Rank2,low18Rank3,low18Rank4,low18Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Rows (k : ℕ) (hk : k≤5) :
    row (unpack low18State) k = row (unpack (run low17State low18Steps)) k := by
  have point : row (unpack low18State) k = rankAfter low17State low18Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨low18Rank0.1,low18Rank0.2⟩ : Window) = rankAfter low17State low18Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low18Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨low18Rank1.1,low18Rank1.2⟩ : Window) = rankAfter low17State low18Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low18Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨low18Rank2.1,low18Rank2.2⟩ : Window) = rankAfter low17State low18Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low18Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨low18Rank3.1,low18Rank3.2⟩ : Window) = rankAfter low17State low18Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low18Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨low18Rank4.1,low18Rank4.2⟩ : Window) = rankAfter low17State low18Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low18Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨low18Rank5.1,low18Rank5.2⟩ : Window) = rankAfter low17State low18Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) low18Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match low17State low18Steps k hk)
private def low18Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.down 65) 5 cap low17Dense ([63,64] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem low18Good : Corr low18State low18Dense low18Lo low18Hi := by
  have weights : ([63,64] : List ℕ).map (Limits.down 65) = low18Steps.map Step.weight := by decide +kernel
  have demand : legal low17Lo low17Hi low18Steps=true := by decide +kernel
  have model := check_run (Limits.down 65) [63,64] low18Steps low17State low17Dense low17Lo low17Hi weights demand low17Good
  exact transfer_rows low18Rows model

private def pivotLo : List ℕ := [165424216,180892526,202739230,229651567,261879980,297795584]
private def pivotHi : List ℕ := [234799202,256645906,272114216,283070404,291143595,297811968]
private def pivotState : Saved := FourthExchange.Numeric.reverseSaved 5 low18State
private def pivotDense : List ℕ := FourthExchange.Balanced.reverseRows 5 low18Dense
private theorem pivotGood : Corr pivotState pivotDense pivotLo pivotHi := flip _ _ _ _ low18Good

private def high01Steps : List Step := [⟨6668373,[165424216,180892526,202739230,229651567,261879980,297795584],[214555238,241467575,263314279,278782589,289738777,297811968]⟩,⟨8073191,[165424216,180892526,202739230,229651567,261879980,297795584],[190400016,222628429,249540766,271387470,286855780,297811968]⟩]
private def high01Lo : List ℕ := [165424216,180892526,202739230,229651567,261879980,297795584]
private def high01Hi : List ℕ := [190400016,222628429,249540766,271387470,286855780,297811968]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high01Rank0 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high01Steps.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Rank0Eq : rankPair (rankAfter pivotState high01Steps.reverse 0)=high01Rank0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high01Rank1 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high01Steps.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Rank1Eq : rankPair (rankAfter pivotState high01Steps.reverse 1)=high01Rank1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high01Rank2 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high01Steps.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Rank2Eq : rankPair (rankAfter pivotState high01Steps.reverse 2)=high01Rank2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high01Rank3 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high01Steps.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Rank3Eq : rankPair (rankAfter pivotState high01Steps.reverse 3)=high01Rank3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high01Rank4 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high01Steps.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Rank4Eq : rankPair (rankAfter pivotState high01Steps.reverse 4)=high01Rank4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high01Rank5 : ℕ × ℕ := eval% rankPair (rankAfter pivotState high01Steps.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Rank5Eq : rankPair (rankAfter pivotState high01Steps.reverse 5)=high01Rank5 := by decide +kernel
private def high01State : Saved := [high01Rank0,high01Rank1,high01Rank2,high01Rank3,high01Rank4,high01Rank5]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Rows (k : ℕ) (hk : k≤5) :
    row (unpack high01State) k = row (unpack (run pivotState high01Steps)) k := by
  have point : row (unpack high01State) k = rankAfter pivotState high01Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨high01Rank0.1,high01Rank0.2⟩ : Window) = rankAfter pivotState high01Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high01Rank0Eq.symm).trans
        (unpack_pair _)
    · change (⟨high01Rank1.1,high01Rank1.2⟩ : Window) = rankAfter pivotState high01Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high01Rank1Eq.symm).trans
        (unpack_pair _)
    · change (⟨high01Rank2.1,high01Rank2.2⟩ : Window) = rankAfter pivotState high01Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high01Rank2Eq.symm).trans
        (unpack_pair _)
    · change (⟨high01Rank3.1,high01Rank3.2⟩ : Window) = rankAfter pivotState high01Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high01Rank3Eq.symm).trans
        (unpack_pair _)
    · change (⟨high01Rank4.1,high01Rank4.2⟩ : Window) = rankAfter pivotState high01Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high01Rank4Eq.symm).trans
        (unpack_pair _)
    · change (⟨high01Rank5.1,high01Rank5.2⟩ : Window) = rankAfter pivotState high01Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) high01Rank5Eq.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match pivotState high01Steps k hk)
private def high01Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.up 65) 5 cap pivotDense ([65,66] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high01Good : Corr high01State high01Dense high01Lo high01Hi := by
  have weights : ([65,66] : List ℕ).map (Limits.up 65) = high01Steps.map Step.weight := by decide +kernel
  have demand : legal pivotLo pivotHi high01Steps=true := by decide +kernel
  have model := check_run (Limits.up 65) [65,66] high01Steps pivotState pivotDense pivotLo pivotHi weights demand pivotGood
  exact transfer_rows high01Rows model

private def high02Steps : List Step := [⟨10956188,[165424216,180892526,202739230,229651567,261879980,297795584],[165440600,201356204,233584617,260496954,282343658,297811968]⟩,⟨15468310,[0,180892526,202739230,229651567,261879980,297795584],[0,180908910,216824514,249052927,275965264,297811968]⟩,⟨21846704,[0,0,202739230,229651567,261879980,297795584],[0,0,202755614,238671218,270899631,297811968]⟩,⟨26912337,[0,0,0,229651567,261879980,297795584],[0,0,0,229667951,265583555,297811968]⟩,⟨32228413,[0,0,0,0,261879980,297795584],[0,0,0,0,261896364,297811968]⟩,⟨35915604,[0,0,0,0,0,297795584],[0,0,0,0,0,297811968]⟩]
private def high02Lo : List ℕ := [0,0,0,0,0,297795584]
private def high02Hi : List ℕ := [0,0,0,0,0,297811968]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high02State : Saved := eval% run high01State high02Steps
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def high02Edge : run high01State high02Steps=high02State := by decide +kernel
private def high02Dense : List ℕ := FourthExchange.Balanced.runRows (Limits.up 65) 5 cap high01Dense ([67,68,69,70,71,72] : List ℕ).reverse
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem high02Good : Corr high02State high02Dense high02Lo high02Hi := by
  have weights : ([67,68,69,70,71,72] : List ℕ).map (Limits.up 65) = high02Steps.map Step.weight := by decide +kernel
  have demand : legal high01Lo high01Hi high02Steps=true := by decide +kernel
  have model := check_run (Limits.up 65) [67,68,69,70,71,72] high02Steps high01State high01Dense high01Lo high01Hi weights demand high01Good
  rw [high02Edge] at model
  exact model

private def highPool : List ℕ :=
  (List.range 73).filter (fun j => decide (65 ≤ j))

private def positiveDense (c d : ℕ) :=
  let lows := FourthExchange.Balanced.runRows (Limits.down 65) c d [1] (PureReverse.lowIds 65)
  FourthExchange.Balanced.runRows (Limits.up 65) c d (FourthExchange.Balanced.reverseRows c lows) highPool.reverse

private theorem sum_from_base {q actual base x y : ℕ} (base_eq : actual = base)
    (lo : base ≤ q) (total : x + y = q-base) : q = actual+x+y := by
  calc
    q = base+(q-base) := (Nat.add_sub_of_le lo).symm
    _ = base+(x+y) := congrArg (fun t : ℕ => base+t) total.symm
    _ = (base+x)+y := (Nat.add_assoc _ _ _).symm
    _ = (actual+x)+y := congrArg (fun t : ℕ => (t+x)+y) base_eq.symm

set_option maxRecDepth 12000 in
private theorem positive (d q : ℕ) (lo : 608818960 ≤ q) (hi : q-608818960 ≤ d)
    (within : q ≤ 906630927) (hit : (lookup (positiveDense 5 d) 5).testBit (q-608818960)=true) :
    FourthRep.Reach 65 q := by
  let lows := FourthExchange.Balanced.runRows (Limits.down 65) 5 d [1] (PureReverse.lowIds 65)
  have exactLow : ExactRows (Limits.down 65) (Limits.low 65) 5 d lows := by
    have facts := FourthExchange.Balanced.high_exact (Limits.down 65) 5 d (PureReverse.lowIds 65)
      (List.nodup_reverse.mpr List.nodup_range)
    have lowSet : (PureReverse.lowIds 65).toFinset = Limits.low 65 := by
      simp only [PureReverse.lowIds,List.toFinset_reverse,List.toFinset_range,Limits.low]
    rw [lowSet] at facts
    exact facts
  have nodup : highPool.reverse.Nodup := List.nodup_reverse.mpr (List.nodup_range.filter _)
  have facts := FourthExchange.Balanced.low_exact (Limits.up 65) (Limits.down 65) (Limits.low 65) 5 d lows
    highPool.reverse nodup exactLow
  obtain ⟨a,ha,b,hb,rankOK,equal,total⟩ := (facts 5 (q-608818960) (le_refl _) hi).mp hit
  have bh : a ⊆ Limits.high 65 := by
    intro j hj
    have m := ha hj
    rw [List.toFinset_reverse] at m
    have values := List.mem_filter.mp (List.mem_toFinset.mp m)
    have top : j < 73 := List.mem_range.mp values.1
    have bottom : 65 ≤ j := of_decide_eq_true values.2
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun bad => by
      change j∈range 65 at bad
      have := mem_range.mp bad
      omega⟩
  have weights := Index81.index_iff 65 q
  have valid : Limits.checkBounds 65 8 906630927 = true := by decide +kernel
  apply weights.mpr
  apply (Limits.bounded 65 8 906630927 q valid within).mpr
  have baseline : Limits.initial 65 = 608818960 := by decide +kernel
  refine ⟨b,hb,a,bh,by omega,?_,?_⟩
  · omega
  · have amounts : (∑ j ∈ b, Limits.down 65 j) + (∑ j ∈ a, Limits.up 65 j) = q-608818960 :=
      (Nat.add_comm _ _).trans total
    exact sum_from_base baseline lo amounts

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem dense_shape : high02Dense = positiveDense 5 297811967 := by
  simp only [positiveDense, pivotDense, low18Dense, low17Dense, low16Dense, low15Dense, low14Dense, low13Dense, low12Dense, low11Dense, low10Dense, low09Dense, low08Dense, low07Dense, low06Dense, low05Dense, low04Dense, low03Dense, low02Dense, low01Dense, high02Dense, high01Dense, ← append_dense] <;> rfl

private abbrev terminal := row (unpack high02State) 5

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
    simp [reaches, show (start-offset)+q=start+q-offset by omega]
  · simp only [if_neg before]
    by_cases reach : offset-start ≤ q
    · have within : ¬ width < offset-start := by omega
      have later : offset ≤ start+q := by omega
      have inner : q-(offset-start)<width := by omega
      simp only [if_neg within, FourthWindow.trim_bit _ _ _ hq, Nat.testBit_shiftLeft,
        decide_eq_true reach, decide_eq_true later, Bool.true_and]
      rw [FourthWindow.trim_bit _ _ _ inner]
      rw [show q-(offset-start)=start+q-offset by omega]
    · have earlier : ¬ offset ≤ start+q := by omega
      by_cases far : width < offset-start
      · simp [far, Nat.testBit_shiftLeft, earlier]
      · simp [far,FourthWindow.trim_bit _ _ _ hq,Nat.testBit_shiftLeft,reach,earlier]




private def mask (n : ℕ) : ℕ := (1 <<< n)-1

private theorem fromFull (v offset a n q : ℕ)
    (filled : slice v offset a n = mask n) (la : a ≤ q) (ha : q < a+n) :
    (v <<< offset).testBit q = true := by
  have off : q-a < n := by omega
  have law := sevenWindowSlice_bit v offset a n (q-a) off
  rw [filled,show a+(q-a)=q by omega] at law
  rw [← law]
  simpa only [mask,Nat.one_shiftLeft] using
    (Nat.testBit_two_pow_sub_one n (q-a)).trans (decide_eq_true off)

private theorem reach (q : ℕ) (lo : 906614544 ≤ q) (hi : q < 906630928)
    (bit : (expanded terminal).testBit (q-608818960)=true) :
    FourthRep.Reach 65 q := by
  have corr := high02Good 5 (q-608818960) (by decide) (by change q-608818960 ≤ 297811967; omega)
    (by change 297795584 ≤ q-608818960; omega) (by change q-608818960 < 297811968; omega)
  change (expanded terminal).testBit (q-608818960) = (lookup high02Dense 5).testBit (q-608818960) at corr
  rw [dense_shape] at corr
  exact positive 297811967 q (by omega) (by omega) (by omega) (corr.symm.trans bit)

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

private def holes : List ℕ := (((List.range 553).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x117290b431b1c47031a51260482061c3329040c091455040106103f19025c1c1c060f0d01311c180607041702193416290a01020f0c0d1a3915290b280b06112304121d0a0d3c2e18270120060176061607271711050c121540650f240f071e0f020a34020b01350b070b2e29351944161a012f210e0b0b050d3b0106481034010b0b0c012623200d38102b1516010501501a35011901290a223e6f182b32035e09321b4e03234026293a2144111602060422552c0e0304240f180c020d07870d275c33050835410407037411041e0e0d242b014c240c1d0c44481d04190379433437190c0f2806053c48011719091f2c210e0e300715281e64063a09bd102f040b0e561e01180b1745061b20161e108b2c11396a0b0d34011926542269181c1a4e0d422501110703171c1f0809142826220d010911223507024b2210194e1d52230a9112060f1e221620010d06120e0330191a1e7126280f03131e253d411004320c44220b060308331397393a074912080d19191a031537131732010c09031b0c270a05133c1a090d12090d420415280b390a1c182738062d020b641706180e0b0a1e0d050d211f0e6408202e04330615290339020f050611013c1614033c1d0a0c1c0f174e1c0c04180a0f1c050d4707012c280a2321231d0b1b3f1d29153613022e1b64030a0132171d69353806019c2713170a231b091402103a118210560314040a3a512230030f0701040c23382b16460e183c362f39110923072f28180337170b03181203 >>> (8*i)) &&& 255); (v,v::z.2)) (0,[])).2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem tile1 :
    (slice terminal.bits terminal.offset 297795584 16384 ||| mark holes)=mask 16384 := by decide +kernel

theorem hit : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro q lo hi outside
  have idx : q-906614544 < 16384 := by omega
  have full : (slice terminal.bits terminal.offset 297795584 16384 ||| mark holes).testBit (q-906614544)=true := by
    rw [tile1,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true idx
  rw [Nat.testBit_lor,Bool.or_eq_true] at full
  have inBank : (slice terminal.bits terminal.offset 297795584 16384).testBit (q-906614544)=true :=
    full.resolve_right (fun m => outside ((mark_mem _ _).mp m))
  have bit := sevenWindowSlice_bit terminal.bits terminal.offset 297795584 16384 (q-906614544) idx
  rw [inBank,show 297795584+(q-906614544)=q-608818960 by omega] at bit
  have found := reach q lo hi bit.symm
  change FourthRep.BRep (240*q+81)
  have within : 240*q+81 ≤ FourthRep.B := by change 240*q+81 ≤ 340250525752; omega
  exact (FourthRep.rep_iff within).mpr ⟨16,by decide,65,by decide,q,
    by change q≤1417710523; omega,by omega,found⟩
end R81Clip

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := R81Clip.hit
