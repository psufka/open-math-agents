import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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

namespace Index82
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

end Index82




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
  rw [Index82.index_iff,Limits.bounded k c cap q check bound,row]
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

namespace R82Coverage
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
  forceWindows ((List.range 10).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤9) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<10 by omega),Option.map_some,Option.getD_some]

abbrev cap : ℕ := 402998535

def Corr (s : Saved) (dense lo hi : List ℕ) : Prop :=
  ∀ k q, k ≤ 9 → q ≤ cap → limit lo k ≤ q → q < limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup dense k).testBit q

def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range 10).all fun k => decide (
    (limit t.lo k < limit t.hi k →
        limit lo k ≤ limit t.lo k ∧ limit t.hi k ≤ limit hi k) ∧
    (k < 9 → limit t.lo (k+1) < limit t.hi (k+1) →
        t.weight < limit t.hi (k+1) →
        limit lo k ≤ limit t.lo (k+1) - t.weight ∧
        limit t.hi (k+1) - t.weight ≤ limit hi k))

theorem one (s : Saved) (dense lo hi : List ℕ) (t : Step)
    (legal : fitsOne lo hi t = true) (prior : Corr s dense lo hi) :
    Corr (runOne s t) (FourthQuotientCount.advance 9 cap t.weight dense) t.lo t.hi := by
  intro k q hk hq lower upper
  have demand (i : ℕ) (bound : i ≤ 9) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have bounds := (demand k hk).1 (lt_of_le_of_lt lower upper)
  have old := prior k q hk hq (bounds.1.trans lower) (lt_of_lt_of_le upper bounds.2)
  have ix : k < 10 := by omega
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
      · have jr : j ≤ 9 := by omega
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
    _root_.Balanced.runRows cost 9 cap dense (newer ++ old) =
      _root_.Balanced.runRows cost 9 cap (_root_.Balanced.runRows cost 9 cap dense old) newer := by
  induction newer with
  | nil => rfl
  | cons i more ih => simp only [List.cons_append, _root_.Balanced.runRows_cons, ih]

theorem check_run (cost : ℕ → ℕ) (ids : List ℕ) (steps : List Step)
    (s : Saved) (dense lo hi : List ℕ)
    (weights : ids.map cost = steps.map Step.weight)
    (valid : legal lo hi steps=true) (prior : Corr s dense lo hi) :
    Corr (run s steps) (_root_.Balanced.runRows cost 9 cap dense ids.reverse)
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
      have single : _root_.Balanced.runRows cost 9 cap dense [i] =
          FourthQuotientCount.advance 9 cap (cost i) dense := rfl
      rw [List.reverse_cons,append_dense,single,pair.1]
      exact ih is (runOne s t) _ t.lo t.hi pair.2 ok.2 start

theorem start (lo hi : List ℕ) : Corr seed [1] lo hi := by
  intro k q _ _ _ _
  cases k with
  | zero => simp [seed,row,unpack,expanded,lookup]
  | succ k => simp [seed,row,unpack,expanded,empty,lookup]

theorem flip (s : Saved) (dense lo hi : List ℕ) (prior : Corr s dense
    (_root_.BalancedWindows.reverseLimits 9 lo) (_root_.BalancedWindows.reverseLimits 9 hi)) :
    Corr (reverseSaved 9 s) (_root_.Balanced.reverseRows 9 dense) lo hi := by
  intro k q hk hq lower upper
  have ix : k<10 := by omega
  have rk : 9-k<10 := by omega
  have again : 9-(9-k)=k := by omega
  have reverse_limit (xs : List ℕ) : limit (_root_.BalancedWindows.reverseLimits 9 xs) (9-k)=limit xs k := by
    simp [limit,_root_.BalancedWindows.reverseLimits,List.getElem?_range rk,again]
  have hit := prior (9-k) q (by omega) hq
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

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤9) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤9 := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤9) :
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
    (same : ∀ k≤9, row (unpack s) k = row (unpack t) k)
    (corr : Corr t dense lo hi) : Corr s dense lo hi := by
  intro k q hk hq lower upper
  rw [same k hk]
  exact corr k q hk hq lower upper

end R82Coverage

namespace R82Coverage
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint
open FourthExchange
open scoped Classical

private def initialLo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def initialHi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
private theorem initialGood : Corr seed [1] initialLo initialHi := start _ _
private def down01Steps : List Step := [⟨60409687,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60409636,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60409578,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60409349,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down01Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down01Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down01State : Saved := eval% run seed down01Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down01Edge : run seed down01Steps = down01State := by decide +kernel
private def down01Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 [1] [60409349,60409578,60409636,60409687]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down01Good : Corr down01State down01Dense down01Lo down01Hi := by
  have weights : ([60409687,60409636,60409578,60409349] : List ℕ).map id = down01Steps.map Step.weight := by decide +kernel
  have demand : legal initialLo initialHi down01Steps = true := by decide +kernel
  have proof := check_run id [60409687,60409636,60409578,60409349] down01Steps seed [1] initialLo initialHi weights demand initialGood
  rw [down01Edge] at proof
  exact proof

private def down02Steps : List Step := [⟨60409154,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60408531,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60406750,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60405849,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60401888,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60397923,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60395452,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60389365,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60376820,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60359208,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down02Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down02Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down02State : Saved := eval% run down01State down02Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down02Edge : run down01State down02Steps = down02State := by decide +kernel
private def down02Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down01Dense [60359208,60376820,60389365,60395452,60397923,60401888,60405849,60406750,60408531,60409154]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down02Good : Corr down02State down02Dense down02Lo down02Hi := by
  have weights : ([60409154,60408531,60406750,60405849,60401888,60397923,60395452,60389365,60376820,60359208] : List ℕ).map id = down02Steps.map Step.weight := by decide +kernel
  have demand : legal down01Lo down01Hi down02Steps = true := by decide +kernel
  have proof := check_run id [60409154,60408531,60406750,60405849,60401888,60397923,60395452,60389365,60376820,60359208] down02Steps down01State down01Dense down01Lo down01Hi weights demand down01Good
  rw [down02Edge] at proof
  exact proof

private def down03Steps : List Step := [⟨60352006,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60325734,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60303815,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60291371,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60247405,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60211954,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60148271,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨60040825,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨59976112,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨59940735,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down03Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down03Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down03State : Saved := eval% run down02State down03Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down03Edge : run down02State down03Steps = down03State := by decide +kernel
private def down03Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down02Dense [59940735,59976112,60040825,60148271,60211954,60247405,60291371,60303815,60325734,60352006]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down03Good : Corr down03State down03Dense down03Lo down03Hi := by
  have weights : ([60352006,60325734,60303815,60291371,60247405,60211954,60148271,60040825,59976112,59940735] : List ℕ).map id = down03Steps.map Step.weight := by decide +kernel
  have demand : legal down02Lo down02Hi down03Steps = true := by decide +kernel
  have proof := check_run id [60352006,60325734,60303815,60291371,60247405,60211954,60148271,60040825,59976112,59940735] down03Steps down02State down02Dense down02Lo down02Hi weights demand down02Good
  rw [down03Edge] at proof
  exact proof

private def down04Steps : List Step := [⟨59863532,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨59821538,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨59730333,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨59325761,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨59182614,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨58941883,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨58854276,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨58356012,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨58243507,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨57878142,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down04Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down04Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down04State : Saved := eval% run down03State down04Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down04Edge : run down03State down04Steps = down04State := by decide +kernel
private def down04Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down03Dense [57878142,58243507,58356012,58854276,58941883,59182614,59325761,59730333,59821538,59863532]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down04Good : Corr down04State down04Dense down04Lo down04Hi := by
  have weights : ([59863532,59821538,59730333,59325761,59182614,58941883,58854276,58356012,58243507,57878142] : List ℕ).map id = down04Steps.map Step.weight := by decide +kernel
  have demand : legal down03Lo down03Hi down04Steps = true := by decide +kernel
  have proof := check_run id [59863532,59821538,59730333,59325761,59182614,58941883,58854276,58356012,58243507,57878142] down04Steps down03State down03Dense down03Lo down03Hi weights demand down03Good
  rw [down04Edge] at proof
  exact proof

private def down05Steps : List Step := [⟨57468398,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨57168879,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨56677426,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨56132090,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨55937684,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨54864433,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨54628497,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨54134120,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨53875367,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨52150866,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down05Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down05Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down05State : Saved := eval% run down04State down05Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down05Edge : run down04State down05Steps = down05State := by decide +kernel
private def down05Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down04Dense [52150866,53875367,54134120,54628497,54864433,55937684,56132090,56677426,57168879,57468398]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down05Good : Corr down05State down05Dense down05Lo down05Hi := by
  have weights : ([57468398,57168879,56677426,56132090,55937684,54864433,54628497,54134120,53875367,52150866] : List ℕ).map id = down05Steps.map Step.weight := by decide +kernel
  have demand : legal down04Lo down04Hi down05Steps = true := by decide +kernel
  have proof := check_run id [57468398,57168879,56677426,56132090,55937684,54864433,54628497,54134120,53875367,52150866] down05Steps down04State down04Dense down04Lo down04Hi weights demand down04Good
  rw [down05Edge] at proof
  exact proof

private def down06Steps : List Step := [⟨50105641,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨49346206,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨48951120,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨48129299,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨46814661,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨46353853,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨43871672,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨42232737,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨40474903,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨38592554,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down06Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down06Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down06State : Saved := eval% run down05State down06Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down06Edge : run down05State down06Steps = down06State := by decide +kernel
private def down06Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down05Dense [38592554,40474903,42232737,43871672,46353853,46814661,48129299,48951120,49346206,50105641]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down06Good : Corr down06State down06Dense down06Lo down06Hi := by
  have weights : ([50105641,49346206,48951120,48129299,46814661,46353853,43871672,42232737,40474903,38592554] : List ℕ).map id = down06Steps.map Step.weight := by decide +kernel
  have demand : legal down05Lo down05Hi down06Steps = true := by decide +kernel
  have proof := check_run id [50105641,49346206,48951120,48129299,46814661,46353853,43871672,42232737,40474903,38592554] down06Steps down05State down05Dense down05Lo down05Hi weights demand down05Good
  rw [down06Edge] at proof
  exact proof

private def down07Steps : List Step := [⟨37936445,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨35879116,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨34431199,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down07Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down07Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank0 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank0Edge : rankPair (rankAfter down06State down07Steps.reverse 0) = down07Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank1 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank1Edge : rankPair (rankAfter down06State down07Steps.reverse 1) = down07Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank2 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank2Edge : rankPair (rankAfter down06State down07Steps.reverse 2) = down07Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank3 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank3Edge : rankPair (rankAfter down06State down07Steps.reverse 3) = down07Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank4 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank4Edge : rankPair (rankAfter down06State down07Steps.reverse 4) = down07Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank5 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank5Edge : rankPair (rankAfter down06State down07Steps.reverse 5) = down07Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank6 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank6Edge : rankPair (rankAfter down06State down07Steps.reverse 6) = down07Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank7 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank7Edge : rankPair (rankAfter down06State down07Steps.reverse 7) = down07Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank8 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank8Edge : rankPair (rankAfter down06State down07Steps.reverse 8) = down07Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down07Rank9 : ℕ × ℕ := eval% rankPair (rankAfter down06State down07Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rank9Edge : rankPair (rankAfter down06State down07Steps.reverse 9) = down07Rank9 := by decide +kernel
private def down07State : Saved := [down07Rank0,down07Rank1,down07Rank2,down07Rank3,down07Rank4,down07Rank5,down07Rank6,down07Rank7,down07Rank8,down07Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Rows (k : ℕ) (hk : k≤9) :
    row (unpack down07State) k = row (unpack (run down06State down07Steps)) k := by
  have point : row (unpack down07State) k = rankAfter down06State down07Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨down07Rank0.1,down07Rank0.2⟩ : Window) = rankAfter down06State down07Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank1.1,down07Rank1.2⟩ : Window) = rankAfter down06State down07Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank2.1,down07Rank2.2⟩ : Window) = rankAfter down06State down07Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank3.1,down07Rank3.2⟩ : Window) = rankAfter down06State down07Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank4.1,down07Rank4.2⟩ : Window) = rankAfter down06State down07Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank5.1,down07Rank5.2⟩ : Window) = rankAfter down06State down07Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank6.1,down07Rank6.2⟩ : Window) = rankAfter down06State down07Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank7.1,down07Rank7.2⟩ : Window) = rankAfter down06State down07Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank8.1,down07Rank8.2⟩ : Window) = rankAfter down06State down07Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨down07Rank9.1,down07Rank9.2⟩ : Window) = rankAfter down06State down07Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down07Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down06State down07Steps k hk)
private def down07Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down06Dense [34431199,35879116,37936445]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down07Good : Corr down07State down07Dense down07Lo down07Hi := by
  have weights : ([37936445,35879116,34431199] : List ℕ).map id = down07Steps.map Step.weight := by decide +kernel
  have demand : legal down06Lo down06Hi down07Steps = true := by decide +kernel
  have proof := check_run id [37936445,35879116,34431199] down07Steps down06State down06Dense down06Lo down06Hi weights demand down06Good
  exact transfer_rows down07Rows proof

private def down08Steps : List Step := [⟨33683664,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨29701152,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨23397722,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down08Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down08Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank0 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank0Edge : rankPair (rankAfter down07State down08Steps.reverse 0) = down08Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank1 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank1Edge : rankPair (rankAfter down07State down08Steps.reverse 1) = down08Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank2 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank2Edge : rankPair (rankAfter down07State down08Steps.reverse 2) = down08Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank3 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank3Edge : rankPair (rankAfter down07State down08Steps.reverse 3) = down08Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank4 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank4Edge : rankPair (rankAfter down07State down08Steps.reverse 4) = down08Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank5 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank5Edge : rankPair (rankAfter down07State down08Steps.reverse 5) = down08Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank6 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank6Edge : rankPair (rankAfter down07State down08Steps.reverse 6) = down08Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank7 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank7Edge : rankPair (rankAfter down07State down08Steps.reverse 7) = down08Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank8 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank8Edge : rankPair (rankAfter down07State down08Steps.reverse 8) = down08Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down08Rank9 : ℕ × ℕ := eval% rankPair (rankAfter down07State down08Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rank9Edge : rankPair (rankAfter down07State down08Steps.reverse 9) = down08Rank9 := by decide +kernel
private def down08State : Saved := [down08Rank0,down08Rank1,down08Rank2,down08Rank3,down08Rank4,down08Rank5,down08Rank6,down08Rank7,down08Rank8,down08Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Rows (k : ℕ) (hk : k≤9) :
    row (unpack down08State) k = row (unpack (run down07State down08Steps)) k := by
  have point : row (unpack down08State) k = rankAfter down07State down08Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨down08Rank0.1,down08Rank0.2⟩ : Window) = rankAfter down07State down08Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank1.1,down08Rank1.2⟩ : Window) = rankAfter down07State down08Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank2.1,down08Rank2.2⟩ : Window) = rankAfter down07State down08Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank3.1,down08Rank3.2⟩ : Window) = rankAfter down07State down08Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank4.1,down08Rank4.2⟩ : Window) = rankAfter down07State down08Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank5.1,down08Rank5.2⟩ : Window) = rankAfter down07State down08Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank6.1,down08Rank6.2⟩ : Window) = rankAfter down07State down08Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank7.1,down08Rank7.2⟩ : Window) = rankAfter down07State down08Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank8.1,down08Rank8.2⟩ : Window) = rankAfter down07State down08Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨down08Rank9.1,down08Rank9.2⟩ : Window) = rankAfter down07State down08Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down08Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down07State down08Steps k hk)
private def down08Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down07Dense [23397722,29701152,33683664]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down08Good : Corr down08State down08Dense down08Lo down08Hi := by
  have weights : ([33683664,29701152,23397722] : List ℕ).map id = down08Steps.map Step.weight := by decide +kernel
  have demand : legal down07Lo down07Hi down08Steps = true := by decide +kernel
  have proof := check_run id [33683664,29701152,23397722] down08Steps down07State down07Dense down07Lo down07Hi weights demand down07Good
  exact transfer_rows down08Rows proof

private def down09Steps : List Step := [⟨21430731,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨20418343,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨18334534,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down09Lo : List ℕ := [0,0,0,0,0,0,0,0,0,0]
private def down09Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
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
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank7 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank7Edge : rankPair (rankAfter down08State down09Steps.reverse 7) = down09Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank8 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank8Edge : rankPair (rankAfter down08State down09Steps.reverse 8) = down09Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down09Rank9 : ℕ × ℕ := eval% rankPair (rankAfter down08State down09Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rank9Edge : rankPair (rankAfter down08State down09Steps.reverse 9) = down09Rank9 := by decide +kernel
private def down09State : Saved := [down09Rank0,down09Rank1,down09Rank2,down09Rank3,down09Rank4,down09Rank5,down09Rank6,down09Rank7,down09Rank8,down09Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Rows (k : ℕ) (hk : k≤9) :
    row (unpack down09State) k = row (unpack (run down08State down09Steps)) k := by
  have point : row (unpack down09State) k = rankAfter down08State down09Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨down09Rank7.1,down09Rank7.2⟩ : Window) = rankAfter down08State down09Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank8.1,down09Rank8.2⟩ : Window) = rankAfter down08State down09Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨down09Rank9.1,down09Rank9.2⟩ : Window) = rankAfter down08State down09Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down09Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down08State down09Steps k hk)
private def down09Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down08Dense [18334534,20418343,21430731]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down09Good : Corr down09State down09Dense down09Lo down09Hi := by
  have weights : ([21430731,20418343,18334534] : List ℕ).map id = down09Steps.map Step.weight := by decide +kernel
  have demand : legal down08Lo down08Hi down09Steps = true := by decide +kernel
  have proof := check_run id [21430731,20418343,18334534] down09Steps down08State down08Dense down08Lo down08Hi weights demand down08Good
  exact transfer_rows down09Rows proof

private def down10Steps : List Step := [⟨10394644,[0,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨6668373,[1222385,0,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩,⟨0,[402653184,1222385,0,0,0,0,0,0,0,0],[402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]⟩]
private def down10Lo : List ℕ := [402653184,1222385,0,0,0,0,0,0,0,0]
private def down10Hi : List ℕ := [402998536,401593718,397305903,388505966,373327635,353083671,327523631,298276400,263277576,220184786]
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
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank7 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank7Edge : rankPair (rankAfter down09State down10Steps.reverse 7) = down10Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank8 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank8Edge : rankPair (rankAfter down09State down10Steps.reverse 8) = down10Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def down10Rank9 : ℕ × ℕ := eval% rankPair (rankAfter down09State down10Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rank9Edge : rankPair (rankAfter down09State down10Steps.reverse 9) = down10Rank9 := by decide +kernel
private def down10State : Saved := [down10Rank0,down10Rank1,down10Rank2,down10Rank3,down10Rank4,down10Rank5,down10Rank6,down10Rank7,down10Rank8,down10Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Rows (k : ℕ) (hk : k≤9) :
    row (unpack down10State) k = row (unpack (run down09State down10Steps)) k := by
  have point : row (unpack down10State) k = rankAfter down09State down10Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨down10Rank7.1,down10Rank7.2⟩ : Window) = rankAfter down09State down10Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank8.1,down10Rank8.2⟩ : Window) = rankAfter down09State down10Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨down10Rank9.1,down10Rank9.2⟩ : Window) = rankAfter down09State down10Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) down10Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match down09State down10Steps k hk)
private def down10Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 down09Dense [0,6668373,10394644]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem down10Good : Corr down10State down10Dense down10Lo down10Hi := by
  have weights : ([10394644,6668373,0] : List ℕ).map id = down10Steps.map Step.weight := by decide +kernel
  have demand : legal down09Lo down09Hi down10Steps = true := by decide +kernel
  have proof := check_run id [10394644,6668373,0] down10Steps down09State down09Dense down09Lo down09Hi weights demand down09Good
  exact transfer_rows down10Rows proof

private def pivotLo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def pivotHi : List ℕ := [220184786,263277576,298276400,327523631,353083671,373327635,388505966,397305903,401593718,402998536]
private def pivotState : Saved := reverseSaved 9 down10State
private def pivotDense : List ℕ := _root_.Balanced.reverseRows 9 down10Dense
private theorem pivotGood : Corr pivotState pivotDense pivotLo pivotHi := flip _ _ _ _ down10Good
private def up01Steps : List Step := [⟨1404818,[0,0,0,0,0,0,0,0,1222385,402653184],[174261961,221589604,264682394,299681218,328928449,354488489,374732453,389910784,398710721,402998536]⟩,⟨4287815,[0,0,0,0,0,0,0,0,1222385,402653184],[122363919,178549776,225877419,268970209,303969033,333216264,358776304,379020268,394198599,402998536]⟩,⟨8799937,[0,0,0,0,0,0,0,0,1222385,402653184],[63149950,131163856,187349713,234677356,277770146,312768970,342016201,367576241,387820205,402998536]⟩]
private def up01Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up01Hi : List ℕ := [63149950,131163856,187349713,234677356,277770146,312768970,342016201,367576241,387820205,402998536]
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
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up01Rank9 : ℕ × ℕ := eval% rankPair (rankAfter pivotState up01Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rank9Edge : rankPair (rankAfter pivotState up01Steps.reverse 9) = up01Rank9 := by decide +kernel
private def up01State : Saved := [up01Rank0,up01Rank1,up01Rank2,up01Rank3,up01Rank4,up01Rank5,up01Rank6,up01Rank7,up01Rank8,up01Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Rows (k : ℕ) (hk : k≤9) :
    row (unpack up01State) k = row (unpack (run pivotState up01Steps)) k := by
  have point : row (unpack up01State) k = rankAfter pivotState up01Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨up01Rank9.1,up01Rank9.2⟩ : Window) = rankAfter pivotState up01Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up01Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match pivotState up01Steps k hk)
private def up01Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 pivotDense [8799937,4287815,1404818]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up01Good : Corr up01State up01Dense up01Lo up01Hi := by
  have weights : ([1404818,4287815,8799937] : List ℕ).map id = up01Steps.map Step.weight := by decide +kernel
  have demand : legal pivotLo pivotHi up01Steps = true := by decide +kernel
  have proof := check_run id [1404818,4287815,8799937] up01Steps pivotState pivotDense pivotLo pivotHi weights demand pivotGood
  exact transfer_rows up01Rows proof

private def up02Steps : List Step := [⟨15178331,[0,0,0,0,0,0,0,0,1222385,402653184],[7844761,78328281,146342187,202528044,249855687,292948477,327947301,357194532,382754572,402998536]⟩,⟨20243964,[0,0,0,0,0,0,0,0,1222385,402653184],[0,28088725,98572245,166586151,222772008,270099651,313192441,348191265,377438496,402998536]⟩,⟨25560040,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,53648765,124132285,192146191,248332048,295659691,338752481,373751305,402998536]⟩]
private def up02Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up02Hi : List ℕ := [0,0,53648765,124132285,192146191,248332048,295659691,338752481,373751305,402998536]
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
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up02Rank9 : ℕ × ℕ := eval% rankPair (rankAfter up01State up02Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rank9Edge : rankPair (rankAfter up01State up02Steps.reverse 9) = up02Rank9 := by decide +kernel
private def up02State : Saved := [up02Rank0,up02Rank1,up02Rank2,up02Rank3,up02Rank4,up02Rank5,up02Rank6,up02Rank7,up02Rank8,up02Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Rows (k : ℕ) (hk : k≤9) :
    row (unpack up02State) k = row (unpack (run up01State up02Steps)) k := by
  have point : row (unpack up02State) k = rankAfter up01State up02Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨up02Rank9.1,up02Rank9.2⟩ : Window) = rankAfter up01State up02Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up02Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match up01State up02Steps k hk)
private def up02Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up01Dense [25560040,20243964,15178331]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up02Good : Corr up02State up02Dense up02Lo up02Hi := by
  have weights : ([15178331,20243964,25560040] : List ℕ).map id = up02Steps.map Step.weight := by decide +kernel
  have demand : legal up01Lo up01Hi up02Steps = true := by decide +kernel
  have proof := check_run id [15178331,20243964,25560040] up02Steps up01State up01Dense up01Lo up01Hi weights demand up01Good
  exact transfer_rows up02Rows proof

private def up03Steps : List Step := [⟨29247231,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,82895996,153379516,221393422,277579279,324906922,367999712,402998536]⟩,⟨34998824,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,34524729,117894820,188378340,256392246,312578103,359905746,402998536]⟩,⟨43092790,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,77617519,160987610,231471130,299485036,355670893,402998536]⟩]
private def up03Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up03Hi : List ℕ := [0,0,0,0,77617519,160987610,231471130,299485036,355670893,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank0 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank0Edge : rankPair (rankAfter up02State up03Steps.reverse 0) = up03Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank1 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank1Edge : rankPair (rankAfter up02State up03Steps.reverse 1) = up03Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank2 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank2Edge : rankPair (rankAfter up02State up03Steps.reverse 2) = up03Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank3 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank3Edge : rankPair (rankAfter up02State up03Steps.reverse 3) = up03Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank4 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank4Edge : rankPair (rankAfter up02State up03Steps.reverse 4) = up03Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank5 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank5Edge : rankPair (rankAfter up02State up03Steps.reverse 5) = up03Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank6 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank6Edge : rankPair (rankAfter up02State up03Steps.reverse 6) = up03Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank7 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank7Edge : rankPair (rankAfter up02State up03Steps.reverse 7) = up03Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank8 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank8Edge : rankPair (rankAfter up02State up03Steps.reverse 8) = up03Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up03Rank9 : ℕ × ℕ := eval% rankPair (rankAfter up02State up03Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rank9Edge : rankPair (rankAfter up02State up03Steps.reverse 9) = up03Rank9 := by decide +kernel
private def up03State : Saved := [up03Rank0,up03Rank1,up03Rank2,up03Rank3,up03Rank4,up03Rank5,up03Rank6,up03Rank7,up03Rank8,up03Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Rows (k : ℕ) (hk : k≤9) :
    row (unpack up03State) k = row (unpack (run up02State up03Steps)) k := by
  have point : row (unpack up03State) k = rankAfter up02State up03Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨up03Rank0.1,up03Rank0.2⟩ : Window) = rankAfter up02State up03Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank1.1,up03Rank1.2⟩ : Window) = rankAfter up02State up03Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank2.1,up03Rank2.2⟩ : Window) = rankAfter up02State up03Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank3.1,up03Rank3.2⟩ : Window) = rankAfter up02State up03Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank4.1,up03Rank4.2⟩ : Window) = rankAfter up02State up03Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank5.1,up03Rank5.2⟩ : Window) = rankAfter up02State up03Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank6.1,up03Rank6.2⟩ : Window) = rankAfter up02State up03Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank7.1,up03Rank7.2⟩ : Window) = rankAfter up02State up03Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank8.1,up03Rank8.2⟩ : Window) = rankAfter up02State up03Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨up03Rank9.1,up03Rank9.2⟩ : Window) = rankAfter up02State up03Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up03Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match up02State up03Steps k hk)
private def up03Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up02Dense [43092790,34998824,29247231]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up03Good : Corr up03State up03Dense up03Lo up03Hi := by
  have weights : ([29247231,34998824,43092790] : List ℕ).map id = up03Steps.map Step.weight := by decide +kernel
  have demand : legal up02Lo up02Hi up03Steps = true := by decide +kernel
  have proof := check_run id [29247231,34998824,43092790] up03Steps up02State up02Dense up02Lo up02Hi weights demand up02Good
  exact transfer_rows up03Rows proof

private def up04Steps : List Step := [⟨47327643,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,38887671,124945162,208315253,278798773,346812679,402998536]⟩,⟨56185857,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,727459,95073528,181131019,264501110,334984630,402998536]⟩,⟨68013906,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,68741365,163087434,249144925,332515016,402998536]⟩]
private def up04Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up04Hi : List ℕ := [0,0,0,0,0,68741365,163087434,249144925,332515016,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank0 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank0Edge : rankPair (rankAfter up03State up04Steps.reverse 0) = up04Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank1 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank1Edge : rankPair (rankAfter up03State up04Steps.reverse 1) = up04Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank2 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank2Edge : rankPair (rankAfter up03State up04Steps.reverse 2) = up04Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank3 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank3Edge : rankPair (rankAfter up03State up04Steps.reverse 3) = up04Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank4 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank4Edge : rankPair (rankAfter up03State up04Steps.reverse 4) = up04Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank5 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank5Edge : rankPair (rankAfter up03State up04Steps.reverse 5) = up04Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank6 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank6Edge : rankPair (rankAfter up03State up04Steps.reverse 6) = up04Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank7 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank7Edge : rankPair (rankAfter up03State up04Steps.reverse 7) = up04Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank8 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank8Edge : rankPair (rankAfter up03State up04Steps.reverse 8) = up04Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up04Rank9 : ℕ × ℕ := eval% rankPair (rankAfter up03State up04Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rank9Edge : rankPair (rankAfter up03State up04Steps.reverse 9) = up04Rank9 := by decide +kernel
private def up04State : Saved := [up04Rank0,up04Rank1,up04Rank2,up04Rank3,up04Rank4,up04Rank5,up04Rank6,up04Rank7,up04Rank8,up04Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Rows (k : ℕ) (hk : k≤9) :
    row (unpack up04State) k = row (unpack (run up03State up04Steps)) k := by
  have point : row (unpack up04State) k = rankAfter up03State up04Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨up04Rank0.1,up04Rank0.2⟩ : Window) = rankAfter up03State up04Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank1.1,up04Rank1.2⟩ : Window) = rankAfter up03State up04Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank2.1,up04Rank2.2⟩ : Window) = rankAfter up03State up04Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank3.1,up04Rank3.2⟩ : Window) = rankAfter up03State up04Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank4.1,up04Rank4.2⟩ : Window) = rankAfter up03State up04Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank5.1,up04Rank5.2⟩ : Window) = rankAfter up03State up04Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank6.1,up04Rank6.2⟩ : Window) = rankAfter up03State up04Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank7.1,up04Rank7.2⟩ : Window) = rankAfter up03State up04Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank8.1,up04Rank8.2⟩ : Window) = rankAfter up03State up04Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨up04Rank9.1,up04Rank9.2⟩ : Window) = rankAfter up03State up04Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up04Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match up03State up04Steps k hk)
private def up04Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up03Dense [68013906,56185857,47327643]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up04Good : Corr up04State up04Dense up04Lo up04Hi := by
  have weights : ([47327643,56185857,68013906] : List ℕ).map id = up04Steps.map Step.weight := by decide +kernel
  have demand : legal up03Lo up03Hi up04Steps = true := by decide +kernel
  have proof := check_run id [47327643,56185857,68013906] up04Steps up03State up03Dense up03Lo up03Hi weights demand up03Good
  exact transfer_rows up04Rows proof

private def up05Steps : List Step := [⟨70483520,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,39160957,139224885,233570954,319628445,402998536]⟩,⟨83370091,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,13595065,122531048,222594976,316941045,402998536]⟩,⟨86057491,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,99652556,208588539,308652467,402998536]⟩]
private def up05Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up05Hi : List ℕ := [0,0,0,0,0,0,99652556,208588539,308652467,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank0 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank0Edge : rankPair (rankAfter up04State up05Steps.reverse 0) = up05Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank1 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank1Edge : rankPair (rankAfter up04State up05Steps.reverse 1) = up05Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank2 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank2Edge : rankPair (rankAfter up04State up05Steps.reverse 2) = up05Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank3 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank3Edge : rankPair (rankAfter up04State up05Steps.reverse 3) = up05Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank4 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank4Edge : rankPair (rankAfter up04State up05Steps.reverse 4) = up05Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank5 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank5Edge : rankPair (rankAfter up04State up05Steps.reverse 5) = up05Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank6 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank6Edge : rankPair (rankAfter up04State up05Steps.reverse 6) = up05Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank7 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank7Edge : rankPair (rankAfter up04State up05Steps.reverse 7) = up05Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank8 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank8Edge : rankPair (rankAfter up04State up05Steps.reverse 8) = up05Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up05Rank9 : ℕ × ℕ := eval% rankPair (rankAfter up04State up05Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rank9Edge : rankPair (rankAfter up04State up05Steps.reverse 9) = up05Rank9 := by decide +kernel
private def up05State : Saved := [up05Rank0,up05Rank1,up05Rank2,up05Rank3,up05Rank4,up05Rank5,up05Rank6,up05Rank7,up05Rank8,up05Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Rows (k : ℕ) (hk : k≤9) :
    row (unpack up05State) k = row (unpack (run up04State up05Steps)) k := by
  have point : row (unpack up05State) k = rankAfter up04State up05Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨up05Rank0.1,up05Rank0.2⟩ : Window) = rankAfter up04State up05Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank1.1,up05Rank1.2⟩ : Window) = rankAfter up04State up05Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank2.1,up05Rank2.2⟩ : Window) = rankAfter up04State up05Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank3.1,up05Rank3.2⟩ : Window) = rankAfter up04State up05Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank4.1,up05Rank4.2⟩ : Window) = rankAfter up04State up05Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank5.1,up05Rank5.2⟩ : Window) = rankAfter up04State up05Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank6.1,up05Rank6.2⟩ : Window) = rankAfter up04State up05Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank7.1,up05Rank7.2⟩ : Window) = rankAfter up04State up05Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank8.1,up05Rank8.2⟩ : Window) = rankAfter up04State up05Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨up05Rank9.1,up05Rank9.2⟩ : Window) = rankAfter up04State up05Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up05Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match up04State up05Steps k hk)
private def up05Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up04Dense [86057491,83370091,70483520]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up05Good : Corr up05State up05Dense up05Lo up05Hi := by
  have weights : ([70483520,83370091,86057491] : List ℕ).map id = up05Steps.map Step.weight := by decide +kernel
  have demand : legal up04Lo up04Hi up05Steps = true := by decide +kernel
  have proof := check_run id [70483520,83370091,86057491] up05Steps up04State up04Dense up04Lo up04Hi weights demand up04Good
  exact transfer_rows up05Rows proof

private def up06Steps : List Step := [⟨94346069,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,72667052,193998625,302934608,402998536]⟩,⟨100063928,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,44952446,172730980,294062553,402998536]⟩,⟨108935983,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,22822842,153888429,281666963,402998536]⟩]
private def up06Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up06Hi : List ℕ := [0,0,0,0,0,0,22822842,153888429,281666963,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank0 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank0Edge : rankPair (rankAfter up05State up06Steps.reverse 0) = up06Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank1 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank1Edge : rankPair (rankAfter up05State up06Steps.reverse 1) = up06Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank2 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank2Edge : rankPair (rankAfter up05State up06Steps.reverse 2) = up06Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank3 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank3Edge : rankPair (rankAfter up05State up06Steps.reverse 3) = up06Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank4 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank4Edge : rankPair (rankAfter up05State up06Steps.reverse 4) = up06Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank5 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank5Edge : rankPair (rankAfter up05State up06Steps.reverse 5) = up06Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank6 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank6Edge : rankPair (rankAfter up05State up06Steps.reverse 6) = up06Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank7 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank7Edge : rankPair (rankAfter up05State up06Steps.reverse 7) = up06Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank8 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank8Edge : rankPair (rankAfter up05State up06Steps.reverse 8) = up06Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up06Rank9 : ℕ × ℕ := eval% rankPair (rankAfter up05State up06Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rank9Edge : rankPair (rankAfter up05State up06Steps.reverse 9) = up06Rank9 := by decide +kernel
private def up06State : Saved := [up06Rank0,up06Rank1,up06Rank2,up06Rank3,up06Rank4,up06Rank5,up06Rank6,up06Rank7,up06Rank8,up06Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Rows (k : ℕ) (hk : k≤9) :
    row (unpack up06State) k = row (unpack (run up05State up06Steps)) k := by
  have point : row (unpack up06State) k = rankAfter up05State up06Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨up06Rank0.1,up06Rank0.2⟩ : Window) = rankAfter up05State up06Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank1.1,up06Rank1.2⟩ : Window) = rankAfter up05State up06Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank2.1,up06Rank2.2⟩ : Window) = rankAfter up05State up06Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank3.1,up06Rank3.2⟩ : Window) = rankAfter up05State up06Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank4.1,up06Rank4.2⟩ : Window) = rankAfter up05State up06Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank5.1,up06Rank5.2⟩ : Window) = rankAfter up05State up06Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank6.1,up06Rank6.2⟩ : Window) = rankAfter up05State up06Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank7.1,up06Rank7.2⟩ : Window) = rankAfter up05State up06Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank8.1,up06Rank8.2⟩ : Window) = rankAfter up05State up06Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨up06Rank9.1,up06Rank9.2⟩ : Window) = rankAfter up05State up06Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up06Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match up05State up06Steps k hk)
private def up06Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up05Dense [108935983,100063928,94346069]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up06Good : Corr up06State up06Dense up06Lo up06Hi := by
  have weights : ([94346069,100063928,108935983] : List ℕ).map id = up06Steps.map Step.weight := by decide +kernel
  have demand : legal up05Lo up05Hi up06Steps = true := by decide +kernel
  have proof := check_run id [94346069,100063928,108935983] up06Steps up05State up05Dense up05Lo up05Hi weights demand up05Good
  exact transfer_rows up06Rows proof

private def up07Steps : List Step := [⟨121331573,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,6385729,144154415,275220002,402998536]⟩,⟨127778534,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,134164263,271932949,402998536]⟩,⟨131065587,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,106292995,265229850,402998536]⟩]
private def up07Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up07Hi : List ℕ := [0,0,0,0,0,0,0,106292995,265229850,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank0 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank0Edge : rankPair (rankAfter up06State up07Steps.reverse 0) = up07Rank0 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank1 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank1Edge : rankPair (rankAfter up06State up07Steps.reverse 1) = up07Rank1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank2 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank2Edge : rankPair (rankAfter up06State up07Steps.reverse 2) = up07Rank2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank3 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank3Edge : rankPair (rankAfter up06State up07Steps.reverse 3) = up07Rank3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank4 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank4Edge : rankPair (rankAfter up06State up07Steps.reverse 4) = up07Rank4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank5 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 5)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank5Edge : rankPair (rankAfter up06State up07Steps.reverse 5) = up07Rank5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank6 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 6)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank6Edge : rankPair (rankAfter up06State up07Steps.reverse 6) = up07Rank6 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank7 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 7)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank7Edge : rankPair (rankAfter up06State up07Steps.reverse 7) = up07Rank7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank8 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 8)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank8Edge : rankPair (rankAfter up06State up07Steps.reverse 8) = up07Rank8 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up07Rank9 : ℕ × ℕ := eval% rankPair (rankAfter up06State up07Steps.reverse 9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rank9Edge : rankPair (rankAfter up06State up07Steps.reverse 9) = up07Rank9 := by decide +kernel
private def up07State : Saved := [up07Rank0,up07Rank1,up07Rank2,up07Rank3,up07Rank4,up07Rank5,up07Rank6,up07Rank7,up07Rank8,up07Rank9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Rows (k : ℕ) (hk : k≤9) :
    row (unpack up07State) k = row (unpack (run up06State up07Steps)) k := by
  have point : row (unpack up07State) k = rankAfter up06State up07Steps.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨up07Rank0.1,up07Rank0.2⟩ : Window) = rankAfter up06State up07Steps.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank0Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank1.1,up07Rank1.2⟩ : Window) = rankAfter up06State up07Steps.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank1Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank2.1,up07Rank2.2⟩ : Window) = rankAfter up06State up07Steps.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank2Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank3.1,up07Rank3.2⟩ : Window) = rankAfter up06State up07Steps.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank3Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank4.1,up07Rank4.2⟩ : Window) = rankAfter up06State up07Steps.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank4Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank5.1,up07Rank5.2⟩ : Window) = rankAfter up06State up07Steps.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank5Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank6.1,up07Rank6.2⟩ : Window) = rankAfter up06State up07Steps.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank6Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank7.1,up07Rank7.2⟩ : Window) = rankAfter up06State up07Steps.reverse 7
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank7Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank8.1,up07Rank8.2⟩ : Window) = rankAfter up06State up07Steps.reverse 8
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank8Edge.symm).trans
        (unpack_pair _)
    · change (⟨up07Rank9.1,up07Rank9.2⟩ : Window) = rankAfter up06State up07Steps.reverse 9
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) up07Rank9Edge.symm).trans
        (unpack_pair _)
  exact point.trans (rank_match up06State up07Steps k hk)
private def up07Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up06Dense [131065587,127778534,121331573]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up07Good : Corr up07State up07Dense up07Lo up07Hi := by
  have weights : ([121331573,127778534,131065587] : List ℕ).map id = up07Steps.map Step.weight := by decide +kernel
  have demand : legal up06Lo up06Hi up07Steps = true := by decide +kernel
  have proof := check_run id [121331573,127778534,131065587] up07Steps up06State up06Dense up06Lo up06Hi weights demand up06Good
  exact transfer_rows up07Rows proof

private def up08Steps : List Step := [⟨137768686,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,70099984,244061681,402998536]⟩,⟨158936855,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,47279667,229036839,402998536]⟩,⟨173961697,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,23311486,221241364,402998536]⟩]
private def up08Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up08Hi : List ℕ := [0,0,0,0,0,0,0,23311486,221241364,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up08State : Saved := eval% run up07State up08Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up08Edge : run up07State up08Steps = up08State := by decide +kernel
private def up08Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up07Dense [173961697,158936855,137768686]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up08Good : Corr up08State up08Dense up08Lo up08Hi := by
  have weights : ([137768686,158936855,173961697] : List ℕ).map id = up08Steps.map Step.weight := by decide +kernel
  have demand : legal up07Lo up07Hi up08Steps = true := by decide +kernel
  have proof := check_run id [137768686,158936855,173961697] up08Steps up07State up07Dense up07Lo up07Hi weights demand up07Good
  rw [up08Edge] at proof
  exact proof

private def up09Steps : List Step := [⟨181757172,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,205068658,402998536]⟩,⟨197929878,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,196685091,402998536]⟩,⟨206313445,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,183729214,402998536]⟩]
private def up09Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up09Hi : List ℕ := [0,0,0,0,0,0,0,0,183729214,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up09State : Saved := eval% run up08State up09Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up09Edge : run up08State up09Steps = up09State := by decide +kernel
private def up09Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up08Dense [206313445,197929878,181757172]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up09Good : Corr up09State up09Dense up09Lo up09Hi := by
  have weights : ([181757172,197929878,206313445] : List ℕ).map id = up09Steps.map Step.weight := by decide +kernel
  have demand : legal up08Lo up08Hi up09Steps = true := by decide +kernel
  have proof := check_run id [181757172,197929878,206313445] up09Steps up08State up08Dense up08Lo up08Hi weights demand up08Good
  rw [up09Edge] at proof
  exact proof

private def up10Steps : List Step := [⟨219269322,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,156407331,402998536]⟩,⟨246591205,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,151666092,402998536]⟩,⟨251332444,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,106482534,402998536]⟩,⟨296516002,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,90383126,402998536]⟩]
private def up10Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up10Hi : List ℕ := [0,0,0,0,0,0,0,0,90383126,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up10State : Saved := eval% run up09State up10Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up10Edge : run up09State up10Steps = up10State := by decide +kernel
private def up10Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up09Dense [296516002,251332444,246591205,219269322]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up10Good : Corr up10State up10Dense up10Lo up10Hi := by
  have weights : ([219269322,246591205,251332444,296516002] : List ℕ).map id = up10Steps.map Step.weight := by decide +kernel
  have demand : legal up09Lo up09Hi up10Steps = true := by decide +kernel
  have proof := check_run id [219269322,246591205,251332444,296516002] up10Steps up09State up09Dense up09Lo up09Hi weights demand up09Good
  rw [up10Edge] at proof
  exact proof

private def up11Steps : List Step := [⟨312615410,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,62348058,402998536]⟩,⟨340650478,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,44785954,402998536]⟩,⟨358212582,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,26653295,402998536]⟩,⟨376345241,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,20480176,402998536]⟩,⟨382518360,[0,0,0,0,0,0,0,0,1222385,402653184],[0,0,0,0,0,0,0,0,1567737,402998536]⟩]
private def up11Lo : List ℕ := [0,0,0,0,0,0,0,0,1222385,402653184]
private def up11Hi : List ℕ := [0,0,0,0,0,0,0,0,1567737,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up11State : Saved := eval% run up10State up11Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up11Edge : run up10State up11Steps = up11State := by decide +kernel
private def up11Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up10Dense [382518360,376345241,358212582,340650478,312615410]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up11Good : Corr up11State up11Dense up11Lo up11Hi := by
  have weights : ([312615410,340650478,358212582,376345241,382518360] : List ℕ).map id = up11Steps.map Step.weight := by decide +kernel
  have demand : legal up10Lo up10Hi up11Steps = true := by decide +kernel
  have proof := check_run id [312615410,340650478,358212582,376345241,382518360] up11Steps up10State up10Dense up10Lo up10Hi weights demand up10Good
  rw [up11Edge] at proof
  exact proof

private def up12Steps : List Step := [⟨401430799,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨434289452,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨454827883,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨475999293,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨483199313,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨505234743,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨527933392,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨543440781,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨551308436,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨600141061,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩]
private def up12Lo : List ℕ := [0,0,0,0,0,0,0,0,0,402653184]
private def up12Hi : List ℕ := [0,0,0,0,0,0,0,0,0,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up12State : Saved := eval% run up11State up12Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up12Edge : run up11State up12Steps = up12State := by decide +kernel
private def up12Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up11Dense [600141061,551308436,543440781,527933392,505234743,483199313,475999293,454827883,434289452,401430799]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up12Good : Corr up12State up12Dense up12Lo up12Hi := by
  have weights : ([401430799,434289452,454827883,475999293,483199313,505234743,527933392,543440781,551308436,600141061] : List ℕ).map id = up12Steps.map Step.weight := by decide +kernel
  have demand : legal up11Lo up11Hi up12Steps = true := by decide +kernel
  have proof := check_run id [401430799,434289452,454827883,475999293,483199313,505234743,527933392,543440781,551308436,600141061] up12Steps up11State up11Dense up11Lo up11Hi weights demand up11Good
  rw [up12Edge] at proof
  exact proof

private def up13Steps : List Step := [⟨643020287,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨651840618,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨669729865,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨697192950,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨725423582,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨735006804,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨794359799,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨814863104,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨846306916,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨889540742,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩]
private def up13Lo : List ℕ := [0,0,0,0,0,0,0,0,0,402653184]
private def up13Hi : List ℕ := [0,0,0,0,0,0,0,0,0,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up13State : Saved := eval% run up12State up13Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up13Edge : run up12State up13Steps = up13State := by decide +kernel
private def up13Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up12Dense [889540742,846306916,814863104,794359799,735006804,725423582,697192950,669729865,651840618,643020287]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up13Good : Corr up13State up13Dense up13Lo up13Hi := by
  have weights : ([643020287,651840618,669729865,697192950,725423582,735006804,794359799,814863104,846306916,889540742] : List ℕ).map id = up13Steps.map Step.weight := by decide +kernel
  have demand : legal up12Lo up12Hi up13Steps = true := by decide +kernel
  have proof := check_run id [643020287,651840618,669729865,697192950,725423582,735006804,794359799,814863104,846306916,889540742] up13Steps up12State up12Dense up12Lo up12Hi weights demand up12Good
  rw [up13Edge] at proof
  exact proof

private def up14Steps : List Step := [⟨945735898,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨992457752,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1053126451,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1103519069,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1142421426,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1182290914,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1209415713,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1264995003,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1307861788,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩,⟨1337011689,[0,0,0,0,0,0,0,0,0,402653184],[0,0,0,0,0,0,0,0,0,402998536]⟩]
private def up14Lo : List ℕ := [0,0,0,0,0,0,0,0,0,402653184]
private def up14Hi : List ℕ := [0,0,0,0,0,0,0,0,0,402998536]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up14State : Saved := eval% run up13State up14Steps
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def up14Edge : run up13State up14Steps = up14State := by decide +kernel
private def up14Dense : List ℕ := _root_.Balanced.runRows id 9 402998535 up13Dense [1337011689,1307861788,1264995003,1209415713,1182290914,1142421426,1103519069,1053126451,992457752,945735898]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem up14Good : Corr up14State up14Dense up14Lo up14Hi := by
  have weights : ([945735898,992457752,1053126451,1103519069,1142421426,1182290914,1209415713,1264995003,1307861788,1337011689] : List ℕ).map id = up14Steps.map Step.weight := by decide +kernel
  have demand : legal up13Lo up13Hi up14Steps = true := by decide +kernel
  have proof := check_run id [945735898,992457752,1053126451,1103519069,1142421426,1182290914,1209415713,1264995003,1307861788,1337011689] up14Steps up13State up13Dense up13Lo up13Hi weights demand up13Good
  rw [up14Edge] at proof
  exact proof

private abbrev terminal : Window := row (unpack up14State) 9

set_option maxRecDepth 10000 in
private theorem lower_shape : down10Dense = _root_.Balanced.runRows id 9 402998535 [1] [0,6668373,10394644,18334534,20418343,21430731,23397722,29701152,33683664,34431199,35879116,37936445,38592554,40474903,42232737,43871672,46353853,46814661,48129299,48951120,49346206,50105641,52150866,53875367,54134120,54628497,54864433,55937684,56132090,56677426,57168879,57468398,57878142,58243507,58356012,58854276,58941883,59182614,59325761,59730333,59821538,59863532,59940735,59976112,60040825,60148271,60211954,60247405,60291371,60303815,60325734,60352006,60359208,60376820,60389365,60395452,60397923,60401888,60405849,60406750,60408531,60409154,60409349,60409578,60409636,60409687] := by
  unfold down10Dense down09Dense down08Dense down07Dense down06Dense down05Dense down04Dense down03Dense down02Dense down01Dense
  simp only [← append_dense] <;> rfl

set_option maxRecDepth 10000 in
private theorem dense_shape : up14Dense =
    _root_.Balanced.runRows id 9 402998535 (_root_.Balanced.reverseRows 9
      (_root_.Balanced.runRows id 9 402998535 [1] [0,6668373,10394644,18334534,20418343,21430731,23397722,29701152,33683664,34431199,35879116,37936445,38592554,40474903,42232737,43871672,46353853,46814661,48129299,48951120,49346206,50105641,52150866,53875367,54134120,54628497,54864433,55937684,56132090,56677426,57168879,57468398,57878142,58243507,58356012,58854276,58941883,59182614,59325761,59730333,59821538,59863532,59940735,59976112,60040825,60148271,60211954,60247405,60291371,60303815,60325734,60352006,60359208,60376820,60389365,60395452,60397923,60401888,60405849,60406750,60408531,60409154,60409349,60409578,60409636,60409687])) [1337011689,1307861788,1264995003,1209415713,1182290914,1142421426,1103519069,1053126451,992457752,945735898,889540742,846306916,814863104,794359799,735006804,725423582,697192950,669729865,651840618,643020287,600141061,551308436,543440781,527933392,505234743,483199313,475999293,454827883,434289452,401430799,382518360,376345241,358212582,340650478,312615410,296516002,251332444,246591205,219269322,206313445,197929878,181757172,173961697,158936855,137768686,131065587,127778534,121331573,108935983,100063928,94346069,86057491,83370091,70483520,68013906,56185857,47327643,43092790,34998824,29247231,25560040,20243964,15178331,8799937,4287815,1404818] := by
  unfold up14Dense up13Dense up12Dense up11Dense up10Dense up09Dense up08Dense up07Dense up06Dense up05Dense up04Dense up03Dense up02Dense up01Dense pivotDense
  simp only [← append_dense,lower_shape] <;> rfl

private def lowAgree : PureReverse.lowWs 66 = [0,6668373,10394644,18334534,20418343,21430731,23397722,29701152,33683664,34431199,35879116,37936445,38592554,40474903,42232737,43871672,46353853,46814661,48129299,48951120,49346206,50105641,52150866,53875367,54134120,54628497,54864433,55937684,56132090,56677426,57168879,57468398,57878142,58243507,58356012,58854276,58941883,59182614,59325761,59730333,59821538,59863532,59940735,59976112,60040825,60148271,60211954,60247405,60291371,60303815,60325734,60352006,60359208,60376820,60389365,60395452,60397923,60401888,60405849,60406750,60408531,60409154,60409349,60409578,60409636,60409687] := by decide +kernel
private def highAgree : PureReverse.highWs 66 = [1337011689,1307861788,1264995003,1209415713,1182290914,1142421426,1103519069,1053126451,992457752,945735898,889540742,846306916,814863104,794359799,735006804,725423582,697192950,669729865,651840618,643020287,600141061,551308436,543440781,527933392,505234743,483199313,475999293,454827883,434289452,401430799,382518360,376345241,358212582,340650478,312615410,296516002,251332444,246591205,219269322,206313445,197929878,181757172,173961697,158936855,137768686,131065587,127778534,121331573,108935983,100063928,94346069,86057491,83370091,70483520,68013906,56185857,47327643,43092790,34998824,29247231,25560040,20243964,15178331,8799937,4287815,1404818] := by decide +kernel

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

private def absoluteBase : Limits.initial 66 = 669228657 := by decide +kernel
private def boundOK : Limits.checkBounds 66 9 (1072227193-1)=true := by decide +kernel

private theorem reaches (q : ℕ) (lo : 1071881841 ≤ q) (hi : q < 1072227193)
    (bit : (expanded terminal).testBit (q-669228657)=true) :
    FourthRep.Reach 66 q := by
  have inside : q≤1072227193-1 := by omega
  have fit := (PureReverse.dense_bit 66 9 (1072227193-1) q boundOK inside).mpr
  rw [absoluteBase] at fit
  have dense :
      PureReverse.denseRows 66 9 (1072227193-1) = up14Dense := by
    rw [modelRows,absoluteBase,lowAgree,highAgree,dense_shape]
  rw [dense] at fit
  have point := up14Good 9 (q-669228657) (by decide) (by change q-669228657 ≤ 402998535; omega)
    (by change 402653184 ≤ q-669228657; omega)
    (by change q-669228657 < 402998536; omega)
  change (expanded terminal).testBit (q-669228657) = (lookup up14Dense 9).testBit (q-669228657) at point
  exact fit ⟨by omega,point.symm.trans bit⟩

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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def exact48 : slice terminal.bits terminal.offset 402653184 345352 = mask 345352 := by
  decide +kernel


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro q lo hi
  have bit : (expanded terminal).testBit (q-669228657)=true := by
    exact fromFull _ _ 402653184 345352 _ exact48 (by omega) (by omega)
  have reach := reaches q lo hi bit
  change FourthRep.BRep (240*q+82)
  have inLimit : 240*q+82 ≤ FourthRep.B := by change 240*q+82 ≤ 340250525752; omega
  exact (FourthRep.rep_iff inLimit).mpr ⟨16,by decide,66,by decide,q,
    by change q≤1417710523; omega,by omega,reach⟩

end R82Coverage

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := R82Coverage.answer
