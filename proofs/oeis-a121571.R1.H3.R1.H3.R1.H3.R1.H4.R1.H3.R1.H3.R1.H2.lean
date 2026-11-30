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

private def caps8 : List (List (Option ℕ)) := [[none,(some 154170175),none,none,none,none,none],[none,(some 154167289),(some 154170236),none,none,none,none],[none,(some 154163560),(some 154167408),(some 154170355),none,none,none],[none,(some 154156099),(some 154163908),(some 154167756),(some 154170703),none,none],[none,(some 154144868),(some 154156642),(some 154164451),(some 154168299),(some 154171246),none],[none,(some 154131789),(some 154146034),(some 154157808),(some 154165617),(some 154169465),(some 154172412)],[none,(some 154114404),(some 154134736),(some 154148981),(some 154160755),(some 154168564),(some 154172412)],[none,(some 154085375),(some 154118252),(some 154138584),(some 154152829),(some 154164603),(some 154172412)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 154042695),(some 154093184),(some 154126061),(some 154146393),(some 154160638),(some 154172412)],[none,(some 153996778),(some 154054469),(some 154104958),(some 154137835),(some 154158167),(some 154172412)],[none,(some 153927060),(some 154011023),(some 154068714),(some 154119203),(some 154152080),(some 154172412)],[none,(some 153841510),(some 153947392),(some 154031355),(some 154089046),(some 154139535),(some 154172412)],[none,(some 153756061),(some 153874387),(some 153980269),(some 154064232),(some 154121923),(some 154172412)],[none,(some 153644258),(some 153806550),(some 153924876),(some 154030758),(some 154114721),(some 154172412)],[none,(some 153504206),(some 153701949),(some 153864241),(some 153982567),(some 154088449),(some 154172412)],[none,(some 153326743),(some 153588169),(some 153785912),(some 153948204),(some 154066530),(some 154172412)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 153063753),(some 153432625),(some 153694051),(some 153891794),(some 154054086),(some 154172412)],[none,(some 152748494),(some 153182079),(some 153550951),(some 153812377),(some 154010120),(some 154172412)],[none,(some 152441824),(some 152910786),(some 153344371),(some 153713243),(some 153974669),(some 154172412)],[none,(some 152093402),(some 152639567),(some 153108529),(some 153542114),(some 153910986),(some 154172412)],[none,(some 151766669),(some 152354828),(some 152900993),(some 153369955),(some 153803540),(some 154172412)],[none,(some 151456177),(some 152135541),(some 152723700),(some 153269865),(some 153738827),(some 154172412)],[none,(some 150805826),(some 151889762),(some 152569126),(some 153157285),(some 153703450),(some 154172412)],[none,(some 150047705),(some 151274788),(some 152358724),(some 153038088),(some 153626247),(some 154172412)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 149126056),(some 150593870),(some 151820953),(some 152904889),(some 153584253),(some 154172412)],[none,(some 148158794),(some 149714215),(some 151182029),(some 152409112),(some 153493048),(some 154172412)],[none,(some 146784473),(some 148838158),(some 150393579),(some 151861393),(some 153088476),(some 154172412)],[none,(some 145702219),(some 147868409),(some 149922094),(some 151477515),(some 152945329),(some 154172412)],[none,(some 144397747),(some 146929302),(some 149095492),(some 151149177),(some 152704598),(some 154172412)],[none,(some 142924262),(some 145865561),(some 148397116),(some 150563306),(some 152616991),(some 154172412)],[none,(some 141238865),(some 144479683),(some 147420982),(some 149952537),(some 152118727),(some 154172412)],[none,(some 139560279),(some 143292550),(some 146533368),(some 149474667),(some 152006222),(some 154172412)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 137448862),(some 141726469),(some 145458740),(some 148699558),(some 151640857),(some 154172412)],[none,(some 135508404),(some 139980417),(some 144258024),(some 147990295),(some 151231113),(some 154172412)],[none,(some 132904439),(some 138449703),(some 142921716),(some 147199323),(some 150931594),(some 154172412)],[none,(some 130364057),(some 136145257),(some 141690521),(some 146162534),(some 150440141),(some 154172412)],[none,(some 127820751),(some 134096328),(some 139877528),(some 145422792),(some 149894805),(some 154172412)],[none,(some 125564028),(some 132098358),(some 138373935),(some 144155135),(some 149700399),(some 154172412)],[none,(some 121777210),(some 130036041),(some 136570371),(some 142845948),(some 148627148),(some 154172412)],[none,(some 117018418),(some 127322474),(some 135581305),(some 142115635),(some 148391212),(some 154172412)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 111736127),(some 122799618),(some 133103674),(some 141362505),(some 147896835),(some 154172412)],[none,(some 106553127),(some 118011704),(some 129075195),(some 139379251),(some 147638082),(some 154172412)],[none,(some 100807059),(some 113087457),(some 124546034),(some 135609525),(some 145913581),(some 154172412)],[none,(some 95470854),(some 109065890),(some 121346288),(some 132804865),(some 143868356),(some 154172412)],[none,(some 91719066),(some 105774910),(some 119369946),(some 131650344),(some 143108921),(some 154172412)],[none,(some 86244532),(some 102782557),(some 116838401),(some 130433437),(some 142713835),(some 154172412)],[none,(some 79526149),(some 97703109),(some 114241134),(some 128296978),(some 141892014),(some 154172412)],[none,(some 71871753),(some 91806547),(some 109983507),(some 126521532),(some 140577376),(some 154172412)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 63649646),(some 85466789),(some 105401583),(some 123578543),(some 140116568),(some 154172412)],[none,(some 55232238),(some 77705490),(some 99522633),(some 119457427),(some 137634387),(some 154172412)],[none,(some 47239682),(some 71770263),(some 94243515),(some 116060658),(some 135995452),(some 154172412)],[none,(some 39438144),(some 65416642),(some 89947223),(some 112420475),(some 134237618),(some 154172412)],[none,(some 32646905),(some 59372938),(some 85351436),(some 109882017),(some 132355269),(some 154172412)],[none,(some 23755503),(some 54464048),(some 81190081),(some 107168579),(some 131699160),(some 154172412)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 9216780),(some 46228755),(some 76937300),(some 103663333),(some 129641831),(some 154172412)],[none,none,(some 33747361),(some 70759336),(some 101467881),(some 128193914),(some 154172412)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 20746893),(some 59725859),(some 96737834),(some 127446379),(some 154172412)],[none,none,(some 7481572),(some 47472926),(some 86451892),(some 123463867),(some 154172412)],[none,none,none,(some 38190117),(some 78181471),(some 117160437),(some 154172412)],[none,none,none,(some 33126929),(some 75202092),(some 115193446),(some 154172412)],[none,none,none,(some 22090842),(some 72105895),(some 114181058),(some 154172412)],[none,none,none,(some 1672499),(some 62082196),(some 112097249),(some 154172412)],[none,none,none,none,(some 43747662),(some 104157359),(some 154172412)],[none,none,none,none,(some 31803183),(some 93762715),(some 154172412)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 41482624),(some 101892321)],[none,none,none,none,none,(some 41075159),(some 101892321)],[none,none,none,none,none,(some 41075159),(some 101892321)],[none,none,none,none,none,(some 41075159),(some 101892321)],[none,none,none,none,none,(some 41075159),(some 101892321)],[none,none,none,none,none,(some 41075159),(some 101892321)]]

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
private def input115 : ℕ := 0x4716b61308d23611479634118915b21008d73112e914b1124797b01408d4b0142993af12a9d52e1469542c1409d52b11a6e190f3f08889e8445cf40218a1f9194cf489ab7443d739218b9c9115ae492267248553822eb9b91e58d88d2f6a48d633246b989265ec080827660c6ba31029d18614e8c30974604ab930451c98626e4c2937261c8b930a45c98a20e4c40f7261c7b931631c98032e0c11870624bb830e5dc1862ee0c4967061cb3830e55c18728e0c712706388b831c41c18138dcc2196e60ccb731461b98930dcc3986e630bb73145db98d2cdcc6166e62cb3731a55b98f28dcc8936e6389b732049b98f24dcc8116e60ceb630a71b18138d8c19b6c620d3631665b18932d8c3996c630c3631661b1902ed8c6976c644b3631e59b18e2cd8c8956c640ab631e55b19128d8c8146c63ca363244db1883ed4c39f6a618fb530a7da9833ed4c49e6a61cf3531875a98b3ad4c51d6a638e3531871a98f36d4c71b6a648d3532269a98f34d4c9996a640cb532861a99330d4ca176a6010343127da1873ed0c31f6862cf3431479a1893cd0c31e68638eb431a75a18c3ad0c59d68640e3431e71a18e38d0c69c68640db431c6da19334d0c89a6864ccb432a61a19330d0c2216660d0b330285998042ccc3a06661903330a81998440ccc1a066638fb331a7d998c3eccc59f66628fb331c79998d3cccc61e6662cf3332275998f3accc99c66644e333266d999236cccb9a66658d3332a69999434cccb9966658cb332a65999730ccc2226460d13230489918144c8c022646250b231085918742c8c3216462d03231481918940c8c42064648fb23227d91903ec8c79f64648f3232279918f3cc8cb1d64654eb232675919638c8ca9c64650e3232e6d919636c8cc19646012313088d898346c4c123626011b130e89898644c4c2a26260d13130489898144c4c621626290b131285898842c4c3a16263903131a81898c40c4c5a0626290313247d89913ec4c99e62648f313227989973ac4ca9d62650eb133071899738c4cc1b62664d313306989804ac0c1246060523030091818546c0c2236060d1b03048d818146c0c0236062513031089818744c0c3226061513031885818a42c0c4a1606390303287d81933ec0c91f60658f3032a7981933cc0cb1d60660e303326d819836c0cc9a6061532f3089979834cbcc1265e60532f3009979894abcc4255e6192af30895798a48bcc4a45e62122f30e91798648bcc2a45e6311af3168d798a46bcc4a35e63912f31a89798c44bcc9215e6450af32085799440bcc9205e64502f3307d79993cbccc1e5e66ceaf3347579993abccd9c5e6014ae308a1718350b8c1285c60542e300a171894eb8c3a75c6193ae30a9d71844eb8c6a65c63132e31699718a4cb8c8255c63d2ae31c95718d4ab8c8245c63d22e31c91718d48b8c9a35c6491ae3208d718f46b8ca225c64d12e32489719742b8cb215c6550ae33081719c3eb8cd9f5c674f2e33879719b3cb8c1295a6054ad300a5698650b4c2a85a61142d306a1698250b4c0a85a60142d3149d69894eb4c4275a61d3ad30c9d69854eb4c7265a63532d31899698b4cb4c8a55a6412ad31e95698e4ab4c6a55a64922d32291699048b4c7a45a63922d3268d699246b4c8a35a65912d32a89699444b4c9a25a6610ad32e85699940b4cc205a674fad3387d699c3cb4c22a5860d52c304a9618154b0c02a586154ac308a5618352b0c129586054ac300a5618950b0c4285861d42c30ca1618550b0c228586313ac3169d618a4eb0c4a7586213ac32099618f4cb0c7265863532c3269561924ab0c8255863d2ac32691619148b0c824586591ac32a8d619446b0c9a35865d12c32c89619544b0ca22586650ac33085619a40b0cca058674fac33a79618854acc3aa5661952b30aa9598454acc1aa566254ab310a5598752acc329566154ab308a5598c50acc5a85662942b312a1598e4eacc6a7566313ab3269959924cacc8a65664132b32c9559954aacca255664d2ab32e91599648accaa45665122b32e8d599646accaa35666512b33089599b42accd21566650ab33881599b40accf1f566314aa316a5518a52a8c4a95463d42a31ca1518d50a8c628546493aa3229d51904ea8c7a75465932a32a9951944ca8c9a65465d2aa32c9551954aa8cc245465d22a3328d519846a8cd225466512a33a85519c42a8cda15467502a320a1498f50a4c728526354293269d49924ea4c8a7526413a931e9d49974ca4cb26526553293289949984aa4cba55266122932e91499a46a4cca3526611a933689499a44a4cca2526750a933885499e40a4cea0526593a832a9d41944ea0c9a75066132832e99419a4aa0cca5506612a833491419948a0cc24506711a83368d419a46a0cea25067112833689419f42a0cf215067d02833c81419a4c9ccca64e66132733695399a4a9ccca54e67122733691399a489ccea34e6711a73368d399e449ccea24e67d0a733c85399d4a98ce254c67522633e8d319e4698cfa24c6810a633e91299e4894cfa34a6811253408529a04490d0a246681123316ed053b412ed043b40eed033b40aed023b406ed013b402ed08ba420e907ba41ce906ba418e905ba414e90bb942ce50ab9428e509b9424e50db8434e10cb8430e10eb7438dd0db7434dd0cb743cd90eb6438d90db6440d510b4440d11133442cd1033446c9113244ac51231446c5113144cc112b0448c111b044ebd132f454b914ae450b9152d452b5142d456b1152c452b1152b476a05b3006cc29ab096ac21ab076ac19ab1068c3da30e68c35a30c68c519b1366c499b1764c59931564c658b1862c65831860c717b1b5ec71731f5ac796b1d5ac81631f58c79632056c85532054c8d4b2252c99432550c993b254ece1dbbb67

private def chunk0_b115 : List Record := records 48 0x56b1152c452b1152b476a05b3006cc29ab096ac21ab076ac19ab1068c3da30e68c35a30c68c519b1366c499b1764c59931564c658b1862c65831860c717b1b5ec71731f5ac796b1d5ac81631f58c79632056c85532054c8d4b2252c99432550c993b254ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b115 : chunk0_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk0_b115 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b115 : accumulate 1198651254 4194304 chunk0_b115 0 = state0_b115 := by
  decide +kernel

private def chunk1_b115 : List Record := records 48 0x1ce906ba418e905ba414e90bb942ce50ab9428e509b9424e50db8434e10cb8430e10eb7438dd0db7434dd0cb743cd90eb6438d90db6440d510b4440d11133442cd1033446c9113244ac51231446c5113144cc112b0448c111b044ebd132f454b914ae450b9152d452b5142d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b115 : chunk1_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk1_b115 state0_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b115 : accumulate 1198651254 4194304 chunk1_b115 state0_b115 = state1_b115 := by
  decide +kernel

private def chunk2_b115 : List Record := records 48 0xf215067d02833c81419a4c9ccca64e66132733695399a4a9ccca54e67122733691399a489ccea34e6711a73368d399e449ccea24e67d0a733c85399d4a98ce254c67522633e8d319e4698cfa24c6810a633e91299e4894cfa34a6811253408529a04490d0a246681123316ed053b412ed043b40eed033b40aed023b406ed013b402ed08ba420e907ba4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b115 : chunk2_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk2_b115 state1_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b115 : accumulate 1198651254 4194304 chunk2_b115 state1_b115 = state2_b115 := by
  decide +kernel

private def chunk3_b115 : List Record := records 48 0x3685519d40a8c8285263d42931ca1498d50a4c9a7526493a93229d49904ea4c7a75265d32932c9949954ca4ca26526612a932e95499848a4cba4526691a93328d499846a4cda25266912933289499d42a4ce215267902933a8149964ea0caa7506513a83269d41984ca0cba6506692a83329541984aa0cd245066522833091419c46a0cda3506691a833a89419c44a0cda25067d0a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b115 : chunk3_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk3_b115 state2_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b115 : accumulate 1198651254 4194304 chunk3_b115 state2_b115 = state3_b115 := by
  decide +kernel

private def chunk4_b115 : List Record := records 48 0x229959904caccb25566552ab3289559934aaccba45665922b32a91599448accba3566591ab32a8d599944accc225666d0ab33485599942acce205666d02b33c7d598c52a8c5a9546294aa312a5518f50a8c7285463542a318a151924ea8c8a7546413aa31e9d51964ca8caa65465132a3269951974aa8cb25546552aa33091519748a8cca3546611aa33489519944a8cea1546710aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b115 : chunk4_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk4_b115 state3_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b115 : accumulate 1198651254 4194304 chunk4_b115 state3_b115 = state4_b115 := by
  decide +kernel

private def chunk5_b115 : List Record := records 48 0x129d61884eb0c8265863d32c31c99618d4cb0c9a5586492ac32095618f4ab0c9a45864522c32091619646b0caa3586511ac3268d619744b0cb225865512c32889619942b0cc215866902c33281619d3eb0ce9e5862152b30ea9598654acc2aa5661152b306a9598952acc4295661d4ab30ca5598552acc2295663142b316a1598a50acc4a8566393ab31a9d598c4eacc9a65664932b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b115 : chunk5_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk5_b115 state4_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b115 : accumulate 1198651254 4194304 chunk5_b115 state4_b115 = state5_b115 := by
  decide +kernel

private def chunk6_b115 : List Record := records 48 0x1c99698d4cb4c6265a62d32d3229569904ab4c7a55a6392ad31a95699248b4c8a45a64122d31e91698e48b4c9a35a6491ad3228d699644b4caa25a65112d32689699842b4cba15a66502d33081699d3eb4ce1f5a670f2d308a9618354b0c12a5860552c300a9618552b0c2295860d4ac304a5618152b0c0295862542c310a1618750b0c3285861542c308a1618c4eb0c5a7586293ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b115 : chunk6_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk6_b115 state5_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b115 : accumulate 1198651254 4194304 chunk6_b115 state5_b115 = state6_b115 := by
  decide +kernel

private def chunk7_b115 : List Record := records 48 0xe9d71864eb8c2a75c6113ae31a99718c4cb8c5a65c62932e32095718f4ab8c7255c6352ae32091718f48b8c7245c63522e3268d719246b8c8235c63d1ae32889719344b8c9225c65d0ae32c85719542b8cc205c670fae3367d719d3cb8ce1e5c66cf2e304a5698152b4c0295a61942d30aa1698450b4c1a85a60942d302a1698050b4c5275a6253ad3109d69874eb4c3275a6153ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b115 : chunk7_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk7_b115 state6_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b115 : accumulate 1198651254 4194304 chunk7_b115 state6_b115 = state7_b115 := by
  decide +kernel

private def chunk8_b115 : List Record := records 48 0x2c75819838c0cc9b60660db03326981854cbcc2265e60d32f3049979814cbcc0265e6252af3109579864abcc2255e62922f31291798848bcc3a45e61922f30a91798c46bcc5a35e6291af3128d798e44bcc6a25e63112f32485799142bcc8215e65102f32481799140bccc1f5e664f2f33079799b3abccd1d5e664eaf33671798052b8c2285c60d42e304a1718150b8c0285c6253ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b115 : chunk8_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk8_b115 state7_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b115 : accumulate 1198651254 4194304 chunk8_b115 state7_b115 = state8_b115 := by
  decide +kernel

private def chunk9_b115 : List Record := records 48 0x1885898a42c4c4a1626210b130e85898e40c4c6a06263103131681898a40c4c91f62644fb13267989923cc4c89e6265ceb132a7589943ac4cc1c6265ce313306d899934c4cc1a626012b030491818148c0c024606151b03088d818346c0c123606051b03008d818944c0c4226061d13030c89818544c0c621606290b031285818e40c0ca1f6064cfb03247d81963cc0ca9e6064cf303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b115 : chunk9_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk9_b115 state8_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b115 : accumulate 1198651254 4194304 chunk9_b115 state8_b115 = state9_b115 := by
  decide +kernel

private def chunk10_b115 : List Record := records 48 0x2e69999634ccca9a66650d3332e65999632ccca996665cc3330889918344c8c1226460513230089918942c8c4216461d0b230c85918b40c8c520646250323108191923ec8c89f64640fb231e7d91923cc8c89e6463cf3232c7591953ac8c99d64658e3232a71919438c8cb9b64658db233065918048c4c2236260d1b13048d898046c4c3a26261913130a89898344c4c122626051313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b115 : chunk10_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk10_b115 state9_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b115 : accumulate 1198651254 4194304 chunk10_b115 state9_b115 = state10_b115 := by
  decide +kernel

private def chunk11_b115 : List Record := records 48 0x285da98040d0c49f6861cfb430c7da18b3cd0c51e68624f3430c79a18e3ad0c69d68630eb431675a19038d0c79c68638e3431a71a19036d0c71b6864cd3432269a19332d0ca986864cc3430885998342ccc0a1666010b330e81998640ccc2a06661103330681998e3eccc69f66630fb33167d998a3eccc71e66634f3331879998b3cccc89d6663ceb332671999138ccc99b66648db33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b115 : chunk11_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk11_b115 state10_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b115 : accumulate 1198651254 4194304 chunk11_b115 state10_b115 = state11_b115 := by
  decide +kernel

private def chunk12_b115 : List Record := records 48 0x224db98e26dcc8126e63c93732045b9833ad8c29c6c604e363066db18834d8c5996c624cb630e65b18c30d8c5986c640bb631a5db1912cd8c7966c638b3632255b1902ad8c7956c644a3632051b18f28d8c9136c620fb530e7da9863ed4c29f6a60cfb531279a9873cd4c61d6a62ceb531475a98e38d4c61c6a63cdb531c6da99234d4c89a6a63cd3532665a99032d4ca186a64cc353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b115 : chunk12_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk12_b115 state11_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b115 : accumulate 1198651254 4194304 chunk12_b115 state11_b115 = state12_b115 := by
  decide +kernel

private def chunk13_b115 : List Record := records 48 0x4899c92154e08bae6e479636234bda92358cc91ae624997b020209d9831ae8c40a7461853a30c25d1812ae4c114726189b930a4dc98722e4c291726288393103dc9871ee4c58c72600cb830461c1892ee0c39770618bb831259c1872ce0c3957061ca3831c49c18e22e0c71070604e3730865b98332dcc5186e624c3730e61b98c2edcc5176e634b3731859b98b2cdcc6956e63ca373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b115 : chunk13_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk13_b115 state12_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b115 : accumulate 1198651254 4194304 chunk13_b115 state12_b115 = state13_b115 := by
  decide +kernel

private def chunk14_b115 : List Record := records 22 0x11c5ad84c2348d8451e58d0462456c840235cc44ba452c4491e5ec0502352c050a64ebc4aa754b851a550b0502754ac469b8643cfc22227a11173d0086287e46533d226add10f5ce4862e724456b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid14_b115 : chunk14_b115.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state14_b115 : ℕ := eval% accumulate 1198651254 4194304 chunk14_b115 state13_b115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge14_b115 : accumulate 1198651254 4194304 chunk14_b115 state13_b115 = state14_b115 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b115 :
    records 694 input115 = chunk0_b115 ++ (chunk1_b115 ++ (chunk2_b115 ++ (chunk3_b115 ++ (chunk4_b115 ++ (chunk5_b115 ++ (chunk6_b115 ++ (chunk7_b115 ++ (chunk8_b115 ++ (chunk9_b115 ++ (chunk10_b115 ++ (chunk11_b115 ++ (chunk12_b115 ++ (chunk13_b115 ++ (chunk14_b115)))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid115 : (records 694 input115).all (valid 7) = true := by
  rw [partition_b115]
  simp only [List.all_append, valid0_b115, valid1_b115, valid2_b115, valid3_b115, valid4_b115, valid5_b115, valid6_b115, valid7_b115, valid8_b115, valid9_b115, valid10_b115, valid11_b115, valid12_b115, valid13_b115, valid14_b115, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b115 : state14_b115 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered115 :
    accumulate 1198651254 4194304 (records 694 input115) 0 = mask 4194304 := by
  calc
    accumulate 1198651254 4194304 (records 694 input115) 0 = state14_b115 := by
      rw [partition_b115, accumulate_append, edge0_b115, accumulate_append, edge1_b115, accumulate_append, edge2_b115, accumulate_append, edge3_b115, accumulate_append, edge4_b115, accumulate_append, edge5_b115, accumulate_append, edge6_b115, accumulate_append, edge7_b115, accumulate_append, edge8_b115, accumulate_append, edge9_b115, accumulate_append, edge10_b115, accumulate_append, edge11_b115, accumulate_append, edge12_b115, accumulate_append, edge13_b115, edge14_b115]
    _ = mask 4194304 := lastMask_b115

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage115 (q : ℕ) (lo : 1198651254 ≤ q) (hi : q < 1202845558) :
    Reach weight (range 132) 7 q :=
  certificate 1198651254 4194304 694 input115 witnessValid115 witnessCovered115 q lo hi

private def input116 : ℕ := 0x54295d88032b9b09142ada0874ea1a08b38bd90913eb9889c48a1889544b1809840b1809642b578a048a578a14c9d788f271085248245d04023891e91e46f08c29764397b9210bdc9244ce489326a461835240b5a9295ab881057660463a30e25d18710e8c1157260ca3930451c98626e4c1137261c93930c49c98522e4c490726208393163dc9881ee4c60d7262c6b931435c9892ee0c39570618ab831a4dc18c24e0c6917063c83831c41c18138dcc21b6e610d3730469b98432dcc4986e61cc373185db98b2edcc7166e634b3731859b98e2adcc6946e64493731e49b9813ad8c29c6c60ce3630271b18536d8c6196c628cb631065b18e30d8c6986c630c3631661b1902ed8c7966c638b3632455b1912ad8c8156c63cab632451b19128d8c41f6a61cfb531079a98d3ad4c61d6a62ceb531475a98e38d4c61c6a638db531a6da99134d4c81a6a63cd3532665a99530d4ca186a64cc3532461a9952ed4c12068628fb431679a1893cd0c69d68630eb431e71a18e38d0c69c68644db432669a19134d0ca1968648cb432e61a18442ccc1a16661503330881998340ccc71f66634fb33187d998b3eccc99d66644eb331e75999338ccc89c66654db33246d999734cccb1a66654d3332869999732ccca996661113230689918244c8c0a26460113231085918742c8c3216463103231681918940c8c91f64644fb231e7d91923cc8c81e64658eb232a7591943ac8ca9c64650e3232c6d919934c8cc1a64660cb23088d898346c4c123626051b13008d898844c4c3a26261913130a89898c42c4c521626250b131c81898c40c4ca1f6264cfb13247d89913ec4ca1e62648f3132a75899838c4cb9c62664db13326989804ac0c1a46060923030291818646c0c2a3606111b03068d818246c0c0a3606011b031289818844c0c3a26061913030a89818f40c0c72060654fb03287d81933ec0cb1e60654f303287981933cc0cc1d60664e3033071819936c0cc9a6061932f30a9979844cbcc1a65e60932f3009979894abcc4255e61d2af30c9579854abcc5a45e62922f31291798848bcc3a45e61922f3168d798a46bcc7a25e63912f31a89798c44bcc9a15e6490af32285799042bcc7a15e65502f32881799340bcc9205e664f2f33079799c3abccd9d5e668eaf33671798052b8c2a85c61142e306a1718250b8c0a85c60142e3129d71884eb8c3a75c6193ae30a9d71844eb8c7265c63532e31899718b4cb8c5265c6412ae31e95718e4ab8c6a55c64522e32091718f48b8c7245c63522e3268d719246b8c8a35c65912e32a89719444b8cc215c65d0ae32c85719940b8cc205c674fae3387d719b3eb8ce9e5c670f2e33679718054b4c1a95a6054ad300a5698750b4c3285a61142d304a1698a4eb4c4a75a6213ad30e9d69864eb4c7265a63132d3229569904ab4c7a55a6392ad32491699148b4c8245a63d22d3288d699346b4c9235a6451ad32c89699544b4ca225a6610ad33481699940b4cc205a674fad33a79699c3cb4c22a5860d52c304a9618154b0c02a586194ac30aa5618452b0c1a9586094ac302a5618052b0c4a85861d42c30ca1618550b0c6275862d3ac3149d61894eb0c8a65864132c31e99618e4cb0c6a65864d2ac3249561914ab0c8255865122c32691619248b0c8a45865d1ac32c8d619546b0ca235864d1ac32e89619644b0caa2586690ac33085619b40b0cd205866502c33a7d618854acc3aa5661952b30aa9598454acc529566254ab310a5598752acc329566154ab318a1598b50acc5285662542b31e9d598e4eacc6a7566313ab3269959924cacc8a65665d2ab32c9559954aacca255664d2ab32e91599648accaa45665122b3308d599746accb235666512b33089599c42accda1566690ab33a81599c40accda056678fab318a5518b52a8c529546254aa320a1518f50a8c7285463542a318a151924ea8c8a7546413aa31e9d51974ca8cb265465532a3289951984aa8cba5546592aa33091519748a8cd23546651aa3308d519b44a8cd225466512a33a85519c42a8cea054645429320a1498f50a4c728526354293269d49924ea4c8a7526413a932e9949964ca4caa6526513293309549974aa4cc24526691a93328d499c44a4cda25266912933a85499c42a4cfa05267902932c9d41954ea0ca275064d3a833099419a4aa0cca5506612a833491419948a0ce235066d1a83348d419d44a0ce225067d0a833c85419f40a0cf20506693273329939984c9cce254e66d2a733495399c489ccda44e6751a73388d399e449ccea24e67d0a733a95319e4898cea44c67d1a633c8d31a04298cfa44a6792253408929a04490d0a246681123318ed05bb414ed04bb410ed03bb40ced02bb408ed01bb404ed00bb424e908ba420e907ba41ce906ba418e905ba430e50bb942ce50ab9428e509b9436e10d38432e10c3843add0e37436dd0d3743ed90f3643ad90e36442d51035442d11034444cd10b3440cd1232446c9113244ac51231446c5113144cc112b0448c111b044ebd132f454b914ae450b915ad454b514ad450b515ac454b114ac476a09b3016cc01b30a6ac25ab086ac1dab066ac45a31068c3da30e68c35a30c68c519b1366c499b1764c59931962c618b1960c717b1b5ec75731c5cc7d6b1e5ac756b2058c7d631e58c855b2056c85532452c8d4b2252c99432550c993b254ece1dbbb67

private def chunk0_b116 : List Record := records 48 0x54b114ac476a09b3016cc01b30a6ac25ab086ac1dab066ac45a31068c3da30e68c35a30c68c519b1366c499b1764c59931962c618b1960c717b1b5ec75731c5cc7d6b1e5ac756b2058c7d631e58c855b2056c85532452c8d4b2252c99432550c993b254ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b116 : chunk0_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk0_b116 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b116 : accumulate 1202845558 4194304 chunk0_b116 0 = state0_b116 := by
  decide +kernel

private def chunk1_b116 : List Record := records 48 0x18e905ba430e50bb942ce50ab9428e509b9436e10d38432e10c3843add0e37436dd0d3743ed90f3643ad90e36442d51035442d11034444cd10b3440cd1232446c9113244ac51231446c5113144cc112b0448c111b044ebd132f454b914ae450b915ad454b514ad450b515ac4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b116 : chunk1_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk1_b116 state0_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b116 : accumulate 1202845558 4194304 chunk1_b116 state0_b116 = state1_b116 := by
  decide +kernel

private def chunk2_b116 : List Record := records 48 0xe225067d0a833c85419f40a0cf20506693273329939984c9cce254e66d2a733495399c489ccda44e6751a73388d399e449ccea24e67d0a733a95319e4898cea44c67d1a633c8d31a04298cfa44a6792253408929a04490d0a246681123318ed05bb414ed04bb410ed03bb40ced02bb408ed01bb404ed00bb424e908ba420e907ba41ce906ba4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b116 : chunk2_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk2_b116 state1_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b116 : accumulate 1202845558 4194304 chunk2_b116 state1_b116 = state2_b116 := by
  decide +kernel

private def chunk3_b116 : List Record := records 48 0x348d519946a8cc235466d12a33489519944a8cea1546710aa33a81519150a4c8285263d42931ca1498d50a4c9a7526493a93229d49904ea4cba65265932932a9949944ca4cc255265d2a933091499a46a4cca35267112933689499a44a4cea1526710a933e81499e40a4cb27506553a83289d41934ea0cc26506692a83329541984aa0cd24506652283388d419b46a0cd23506751283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b116 : chunk3_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk3_b116 state2_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b116 : accumulate 1202845558 4194304 chunk3_b116 state2_b116 = state3_b116 := by
  decide +kernel

private def chunk4_b116 : List Record := records 48 0x1a9d598c4eacc9a65664932b3229959974aaccb25566552ab3289559934aaccba45665922b32a91599448accc235665d1ab32c8d599944accc22566710ab33685599a42accea05667102b33681599e3eacc6295462d4aa314a5518952a8c8285463d42a31ca1518d50a8c628546493aa3229d51904ea8c7a75465d32a32c9951954ca8ca26546612aa32e9551964aa8cc245465d22a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b116 : chunk4_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk4_b116 state3_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b116 : accumulate 1202845558 4194304 chunk4_b116 state3_b116 = state4_b116 := by
  decide +kernel

private def chunk5_b116 : List Record := records 48 0x189d618b4eb0c527586253ac3229961904cb0c7a65863932c31a9961934ab0c925586452ac32095619448b0c9a45864922c32291619746b0cb23586551ac3288d619346b0cba25865912c32a89619a42b0cc215866d02c33481619940b0ce9f5862152b30ea9598654acc2aa5661152b314a5598952acc4295661d4ab30ca5598552acc6285662d42b314a1598950acc7a7566393ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b116 : chunk5_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk5_b116 state4_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b116 : accumulate 1202845558 4194304 chunk5_b116 state4_b116 = state5_b116 := by
  decide +kernel

private def chunk6_b116 : List Record := records 48 0xca1698450b4c1285a6293ad3129d69884eb4c3a75a6193ad31c99698c4cb4c8a55a6412ad31e95698e4ab4c9245a64522d32091698f48b4ca235a64d1ad3248d699146b4cb225a65512d32889699842b4cd205a66502d33081699d3eb4ce9e5a670f2d308a9618354b0c12a5860552c300a9618652b0c2a9586114ac306a5618252b0c0a9586014ac312a1618750b0c3285861542c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b116 : chunk6_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk6_b116 state5_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b116 : accumulate 1202845558 4194304 chunk6_b116 state5_b116 = state6_b116 := by
  decide +kernel

private def chunk7_b116 : List Record := records 48 0xaa1718450b8c1a85c60942e302a1718050b8c4a75c6213ae30e9d71864eb8c2a75c6113ae31c99718d4cb8c6265c62d32e3149971904ab8c7a55c6392ae31a95719148b8c8245c63d22e31c91718d48b8c9a35c6491ae3228d719644b8caa25c65112e33085719742b8cb215c66502e33081719d3eb8ce1f5c66cfae33a79719c3cb8cd9e5c60152d306a5698152b4c0295a61d42d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b116 : chunk7_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk7_b116 state6_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b116 : accumulate 1202845558 4194304 chunk7_b116 state6_b116 = state7_b116 := by
  decide +kernel

private def chunk8_b116 : List Record := records 48 0x2c7981953cc0ca1e6064cf3033075819938c0cc1c60664db03326981864cbcc2a65e61132f3069979824cbcc0265e6252af3109579874abcc3255e6152af31691798a48bcc4a45e62122f30e91798648bcc5a35e6291af31e89798e44bcc6a25e63112f32685799242bcc8a15e6410af31e85799540bcca205e64d02f3248179993cbccc1e5e670eaf33675799a3abccd9c5e6014ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b116 : chunk8_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk8_b116 state7_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b116 : accumulate 1202845558 4194304 chunk8_b116 state7_b116 = state8_b116 := by
  decide +kernel

private def chunk9_b116 : List Record := records 48 0x3069919832c8c2236260d1b13048d898146c4c0236262113130e89898644c4c2a2626310b131485898942c4c720626310313287d89933ec4c91f62644fb13287989923cc4ca9d62660e3132e71899936c4cc9a626012b030691818248c0c0a4606191b030a8d818446c0c1a3606091b03028d818046c0c4a26062113030e89818644c0c2a26063d03031c8181953ec0ca1f6064cfb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b116 : chunk9_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk9_b116 state8_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b116 : accumulate 1202845558 4194304 chunk9_b116 state8_b116 = state9_b116 := by
  decide +kernel

private def chunk10_b116 : List Record := records 48 0x2865a19232d0cb98686110b330685998540ccc2206660d03331c7d998d3eccc61f6662cfb33267599913accc79d6664ce3332271999536ccc91b6665cd3332c69999534ccca1a6665ccb332a65998444c8c1a26460913230289918044c8c4216461d0b230c85918c40c8c5a0646250323247d91913ec8c79f64648f323207991963ac8ca9d64650eb232a71919438c8cb1b64664d323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b116 : chunk10_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk10_b116 state9_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b116 : accumulate 1202845558 4194304 chunk10_b116 state9_b116 = state10_b116 := by
  decide +kernel

private def chunk11_b116 : List Record := records 48 0x1865b18a32d8c4196c638c3631a61b18c30d8c5986c640bb631e59b18e2cd8c9156c644ab632055b18f2ad8c9146c644a363107da9873ed4c41e6a634eb531875a98b3ad4c51d6a638e3531871a98e36d4c69b6a644d3532069a98f34d4c9996a654c3532861a99330d4c9186a654bb530481a18a3ed0c59e68624f3431a75a18c3ad0c79c68638e3431a71a19136d0c99a68644d343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b116 : chunk11_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk11_b116 state10_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b116 : accumulate 1202845558 4194304 chunk11_b116 state10_b116 = state11_b116 := by
  decide +kernel

private def chunk12_b116 : List Record := records 48 0x415d98118e8c3897461c43a30455c98328e4c114726189b93044dc98724e4c312726148b931241c98820e4c58f726207b931835c98b1ae4c50d72624bb830e55c1862ae0c6937063093831a45c18f20e0c71070604e373086db98434dcc11a6e610cb731261b98730dcc6176e62cbb731c59b98d2cdcc6166e638ab731a51b99124dcc7926e604eb630a71b18338d8c09c6c614db63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b116 : chunk12_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk12_b116 state11_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b116 : accumulate 1202845558 4194304 chunk12_b116 state11_b116 = state12_b116 := by
  decide +kernel

private def chunk13_b116 : List Record := records 25 0x150a576200cae6c2450ab6821d3a86822ce2f64244fae622712286225512c6026102c602590ad5e2812295e2853275e23c9c421492091741008e247a4791bc230a5d90e5ee4842f72491339224c9a91860d4902d6a4a56ae2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b116 : chunk13_b116.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b116 : ℕ := eval% accumulate 1202845558 4194304 chunk13_b116 state12_b116

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b116 : accumulate 1202845558 4194304 chunk13_b116 state12_b116 = state13_b116 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b116 :
    records 649 input116 = chunk0_b116 ++ (chunk1_b116 ++ (chunk2_b116 ++ (chunk3_b116 ++ (chunk4_b116 ++ (chunk5_b116 ++ (chunk6_b116 ++ (chunk7_b116 ++ (chunk8_b116 ++ (chunk9_b116 ++ (chunk10_b116 ++ (chunk11_b116 ++ (chunk12_b116 ++ (chunk13_b116))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid116 : (records 649 input116).all (valid 7) = true := by
  rw [partition_b116]
  simp only [List.all_append, valid0_b116, valid1_b116, valid2_b116, valid3_b116, valid4_b116, valid5_b116, valid6_b116, valid7_b116, valid8_b116, valid9_b116, valid10_b116, valid11_b116, valid12_b116, valid13_b116, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b116 : state13_b116 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered116 :
    accumulate 1202845558 4194304 (records 649 input116) 0 = mask 4194304 := by
  calc
    accumulate 1202845558 4194304 (records 649 input116) 0 = state13_b116 := by
      rw [partition_b116, accumulate_append, edge0_b116, accumulate_append, edge1_b116, accumulate_append, edge2_b116, accumulate_append, edge3_b116, accumulate_append, edge4_b116, accumulate_append, edge5_b116, accumulate_append, edge6_b116, accumulate_append, edge7_b116, accumulate_append, edge8_b116, accumulate_append, edge9_b116, accumulate_append, edge10_b116, accumulate_append, edge11_b116, accumulate_append, edge12_b116, edge13_b116]
    _ = mask 4194304 := lastMask_b116

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage116 (q : ℕ) (lo : 1202845558 ≤ q) (hi : q < 1207039862) :
    Reach weight (range 132) 7 q :=
  certificate 1202845558 4194304 649 input116 witnessValid116 witnessCovered116 q lo hi

private def input117 : ℕ := 0xa16c5b0881cc9a08b32b5a0923ead989b40a1989b38ad90934aa9889448a9889e3ea588964ca9809e40a980a04c9d80904eb1789950a578934eb1689c48ad68a04ea5609041088a9b8445114022a99f11062dc85b46a44d9b4242b999235cc4932f6040c3bb30619d98020e8c18c74608ab930a51c98228e4c3137260c9b930a49c98522e4c590726306b931635c98432e0c51770618bb831851c18a28e0c69070608e373026db98834dcc39a6e610d3731265b98632dcc5186e638bb730a75b1813ad8c31c6c604e363106db18a34d8c6196c628cb631a61b18c30d8c8976c648b3632059b18f2cd8c9156c640ab632051b18f28d8c0206a61cfb530c7da98a3cd4c49e6a620f3530c79a98c3ad4c59d6a640e3531a71a98f36d4c99a6a648d3532269a99034d4cb186a650c3530681a18140d0c59f68624fb430e7da18c3cd0c51e68620f3431c75a18d3ad0c61d68644e3431e71a19236d0ca1a68648d3432269a19532d0ca196865cc3432a61a19430d0c2a16660d0b330085998940ccc3a06661103331c7d998d3eccc71e66634f333187999933accc91d66644eb332871999238cccb1b66650db33266d999734ccca9a66650d3332e65999632ccca996661513230489918144c8c022646250b230e85918642c8c5a0646250323247d91913ec8c79f6464cf3231e7991963ac8cb9c64654e323306d919736c8cb1b64660d323306591804ac4c0a46260123130a8d898246c4c0236262513131089898744c4c322626310b131485898c40c4c99f62648fb13267989923cc4cb9d62660e313326d899934c4c125606052b030891818348c0c1246060523030091818746c0c323606111b03068d818246c0c5226062113030e89818644c0c721606310b032081818f40c0c72060658fb03287d81933ec0cb9e60658f3032a7981983ac0cc9c60660e303346d819936c0cc1b60664d303009d79864cbcc2a65e61132f3069979824cbcc0a65e6292af3129579884abcc3a55e6192af31691798a48bcc4a45e62122f30e91798e46bcc6a35e6311af3168d798a46bcc8225e63d12f31c89798d44bcc9a15e6490af32285799042bccaa05e65102f3268179993ebccc1f5e668f2f3327979983cbcce1d5e66ceaf33475799b38bcc02a5c6054ae300a5718650b8c2a85c61142e306a1718250b8c0a85c6293ae3129d71884eb8c3a75c6193ae30a9d718e4cb8c6a65c63132e3169971914ab8c8255c63d2ae31c95718d4ab8c8a45c64d1ae3248d719146b8cb225c65512e32889719344b8cc215c65d0ae33481719940b8cc205c674fae3387d719b3eb8ce9e5c670f2e304a9698154b4c02a5a6114ad306a5698252b4c0a95a6014ad30ea1698650b4c2a85a61142d306a1698250b4c5a75a6293ad3129d69884eb4c3a75a63d32d31c99698d4cb4c6265a6492ad3229569904ab4c7a55a64d22d32491699148b4c8245a63d22d32a8d699446b4c9a35a6491ad32e89699644b4caa25a65112d33085699a40b4cca05a66102d33a7d699c3eb4ce9e5a6015ac30aa9618454b0c1aa5860952c302a9618054b0c329586154ac308a5618352b0c129586054ac314a1618950b0c4285861d42c30ca1618c4eb0c5a7586293ac3249961914cb0c8265863d32c31c9961934ab0c925586452ac32891619348b0c9245865d1ac32a8d619446b0cc225865d12c32c89619a42b0cca1586610ac33681619a40b0cca058678fac33a7d618954acc42a5661d52b30ca9598554acc529566254ab310a5598752acc3295663542b318a1598b50acc528566413ab31e9d598d4eacca265664d32b3249959914caccba5566592ab32a9559944aaccba45665922b32a91599448accc235665d1ab33489599944accc22566710ab33685599a42accea05667102b33681599e3eacc729546354aa318a5518b52a8c5295464142a31ea1518e50a8c6a85464d3aa3249d51914ea8c8275463d3aa32e9951964ca8caa65465132a3309551974aa8cc24546691aa3328d519846a8cda25466912a33a85519c42a8cf205467502a322a1499050a4c7a85263942931aa149934ea4c927526453a932e9949964ca4caa6526612a933291499848a4cd23526651a933889499b44a4cea15267d02933c8149974ea0cb27506553a83289d41984ca0cd25506652a833691419a48a0cca4506711a83368d419d44a0ce225067d0a833c85419f40a0cd264e66532733895399b4a9ccea44e67122733691399d469cce234e67d12733c89399d4a98cfa44c67922633e8d319e4698d0214c67d22533c9129a04494d0a24868112434289198c7682dda0a76825da087681dda0676815da047680dda1274845d2107483dd20e74835d20c74861ca1772859ca1572851ca1372871c21b70869c21970861c21d6e871ba1b6e87db21e6c875b21c6c885aa206a885a220688899a216689592246488d9222648998a25628918a236289982256089182236089d7a265e8a972295c8a1722b5a8a96a295a8a16a2b588a962295880db3026cc05b3006cc2dab0a6ac25ab086ac1dab1168c41a30f68c39a30d68c559b1466c4d9b1764c59931962c618b1c5ec75731c5cc7d6b1e5ac756b2058c7d632156c815b2154c914b2352c894b2650c9543264ece1dbbb67

private def chunk0_b117 : List Record := records 48 0x2b5a8a96a295a8a16a2b588a962295880db3026cc05b3006cc2dab0a6ac25ab086ac1dab1168c41a30f68c39a30d68c559b1466c4d9b1764c59931962c618b1c5ec75731c5cc7d6b1e5ac756b2058c7d632156c815b2154c914b2352c894b2650c9543264ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b117 : chunk0_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk0_b117 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b117 : accumulate 1207039862 4194304 chunk0_b117 0 = state0_b117 := by
  decide +kernel

private def chunk1_b117 : List Record := records 48 0x24e908ba420e907ba41ce906ba418e90c3942ee50b3942ae50a39426e50e38436e10d38432e10c3843add0e37436dd0fb643cd90eb6438d910b5440d510b4440d11133442cd12b2448c911b2444c9133144ac51231446c5133044ac11230446c113af44cbd152e452b9142e4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b117 : chunk1_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk1_b117 state0_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b117 : accumulate 1207039862 4194304 chunk1_b117 state0_b117 = state1_b117 := by
  decide +kernel

private def chunk2_b117 : List Record := records 48 0xaa7506513a833099419a4aa0cca55066d22833491419948a0ce235066d1a833a89419c44a0cfa1506790a833e81419a4c9ccca64e6712a733695399d489cce244e66d22733a8d399c469ccfa24e67912733a95319f4898cf244c67d1a633c8d31a04298cfa44a6792253408929a14490d02248685123318ed05bb414ed04bb410ed03bb40ced02bb408ed01bb4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b117 : chunk2_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk2_b117 state1_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b117 : accumulate 1207039862 4194304 chunk2_b117 state1_b117 = state2_b117 := by
  decide +kernel

private def chunk3_b117 : List Record := records 48 0x20a1518f50a8c7285463542a3269d51924ea8c8a7546413aa31e9d51974ca8cb265465532a3289951984aa8cba55466122a3348d519946a8cc235466d12a33489519d42a8ce215467902a33a81519150a4c8285263d42931ca1498d50a4c9a7526493a93229d49974ca4cb265265532933095499948a4cc24526691a93328d499c44a4cda2526750a933e81499e40a4cba7506593a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b117 : chunk3_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk3_b117 state2_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b117 : accumulate 1207039862 4194304 chunk3_b117 state2_b117 = state3_b117 := by
  decide +kernel

private def chunk4_b117 : List Record := records 48 0x3c7d619d3eb0c4aa5662152b30ea9598654acc2aa566294ab312a5598852acc3a9566194ab31aa1598c50acc5a85662942b3209d598f4eacc6a75665132b3269959924cacc8a65665d2ab32c9559954aacca255665d22b32c91599548acca24566611ab32e8d599a44accca25666112b33885599b42accd215667502b33881599b40accf1f566394aa31aa5518c52a8c5a9546294aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b117 : chunk4_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk4_b117 state3_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b117 : accumulate 1207039862 4194304 chunk4_b117 state3_b117 = state4_b117 := by
  decide +kernel

private def chunk5_b117 : List Record := records 48 0x3081699d3eb4ce1f5a674f2d300ad618554b0c22a5860d52c304a9618154b0c02a586194ac30aa5618452b0c1a9586094ac302a5618a50b0c4a85862142c30ea1618650b0c6275862d3ac3149d61924cb0c8a65864132c31e99618e4cb0c9a5586492ac32295619448b0c9a45864922c32e8d619546b0ca235866112c32e89619644b0cd21586650ac33085619b40b0cd205866502c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b117 : chunk5_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk5_b117 state4_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b117 : accumulate 1207039862 4194304 chunk5_b117 state4_b117 = state5_b117 := by
  decide +kernel

private def chunk6_b117 : List Record := records 48 0x3a7d719c3eb8cd9f5c674f2e33879718254b4c0aa5a60152d308a5698352b4c1295a6054ad300a5698750b4c3285a61542d308a1698350b4c1285a62d3ad3149d69894eb4c4275a61d3ad31e99698e4cb4c6a65a63132d3249569914ab4c8255a63d2ad32691699248b4c8a45a64122d31e91699546b4ca235a64d1ad3248d699744b4cb225a65512d32889699842b4cd205a66502d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b117 : chunk6_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk6_b117 state5_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b117 : accumulate 1207039862 4194304 chunk6_b117 state5_b117 = state6_b117 := by
  decide +kernel

private def chunk7_b117 : List Record := records 48 0x2881799340bccc9f5e660faf3347979993cbccc1e5e670eaf33675799a3abccd9c5e60152e302a5718052b8c3285c61542e308a1718350b8c1285c60542e3149d71894eb8c4275c61d3ae30c9d71854eb8c7265c63532e31899718b4cb8c8a55c6412ae31e95718e4ab8c6a55c64522e3268d719246b8c8a35c65912e32a89719444b8c9a25c6610ae32e85719a40b8cca05c66102e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b117 : chunk7_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk7_b117 state6_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b117 : accumulate 1207039862 4194304 chunk7_b117 state6_b117 = state7_b117 := by
  decide +kernel

private def chunk8_b117 : List Record := records 48 0x1885819040c0c7a06063903032c7d81943ec0c99f6065cf3032c7981953cc0cc1d60664e3033071819a36c0cc9b60660db03326981804ebcc3265e61532f3089979834cbcc1265e60532f3149579894abcc4255e61d2af30c95798b48bcc5245e62522f31091798748bcc7235e6351af3188d798b46bcc5235e64112f31e89798e44bcc6a25e64d0af32485799142bcc8215e65502f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b117 : chunk8_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk8_b117 state7_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b117 : accumulate 1207039862 4194304 chunk8_b117 state7_b117 = state8_b117 := by
  decide +kernel

private def chunk9_b117 : List Record := records 48 0x2679918f3cc8cb1d6465ce3232a71919836c8cb9b64658db233069919832c8c0256260523130091898546c4c123626011b131289898844c4c3a26261913131885898a42c4c6206264cfb13247d89933cc4c91e6265ceb133071899936c4cc9a626092b030295818448c0c1a46060923030291818048c0c3a3606191b03088d818346c0c1236062913031089818744c0c322606390b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b117 : chunk9_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk9_b117 state8_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b117 : accumulate 1207039862 4194304 chunk9_b117 state8_b117 = state9_b117 := by
  decide +kernel

private def chunk10_b117 : List Record := records 48 0x2271a18f38d0c91b68650d3432469a19134d0ca9968650cb432e61a19530d0ca18686150b330685998042ccc4a06661d03330881998e3eccc69f66638f3331a79998c3cccc99d66648eb332275999438ccc91c66658db33286d999336cccb9a66654d3332869999732cccb1966654cb330a89918244c8c0a26460113231285918742c8c3216462d0323128191923ec8c89f6463cfb23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b117 : chunk10_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk10_b117 state9_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b117 : accumulate 1207039862 4194304 chunk10_b117 state9_b117 = state10_b117 := by
  decide +kernel

private def chunk11_b117 : List Record := records 48 0x1c5db9853ad8c09d6c618e3630271b18836d8c51a6c630cb631465b18d30d8c6186c644bb632459b1902cd8c7966c648ab632055b19028d8c7946c60103530e7da9863ed4c51e6a624f3531079a9863cd4c61d6a62ceb532071a98d38d4c79b6a64cd3532469a99134d4c81a6a658c3532861a98340d0c0a06862cfb43127da1873ed0c61e68628f3431079a18e3ad0c69d68630eb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b117 : chunk11_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk11_b117 state10_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b117 : accumulate 1207039862 4194304 chunk11_b117 state10_b117 = state11_b117 := by
  decide +kernel

private def chunk12_b117 : List Record := records 48 0xa2454c44f1f52c44b2654c04f2054c050264ec0482758bc4ca852bc49a758b44e2456b4502752b0482084454dc22288a01154cf888316e42da35226cda1215ccc91ae624997b02061dd9830cecc0107460c63a30455c98528e4c114726189b93064dc98524e4c2917262c83931835c98b1ae4c21970628bb830c5dc18c28e0c5147063483830471b98136dcc41a6e61cd3730869b98932dcc3196e628c373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b117 : chunk12_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk12_b117 state11_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b117 : accumulate 1207039862 4194304 chunk12_b117 state11_b117 = state12_b117 := by
  decide +kernel

private def chunk13_b117 : List Record := records 7 0x142d8b611039934116656b41247d5b313681433136715b2126955311

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b117 : chunk13_b117.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b117 : ℕ := eval% accumulate 1207039862 4194304 chunk13_b117 state12_b117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b117 : accumulate 1207039862 4194304 chunk13_b117 state12_b117 = state13_b117 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b117 :
    records 631 input117 = chunk0_b117 ++ (chunk1_b117 ++ (chunk2_b117 ++ (chunk3_b117 ++ (chunk4_b117 ++ (chunk5_b117 ++ (chunk6_b117 ++ (chunk7_b117 ++ (chunk8_b117 ++ (chunk9_b117 ++ (chunk10_b117 ++ (chunk11_b117 ++ (chunk12_b117 ++ (chunk13_b117))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid117 : (records 631 input117).all (valid 7) = true := by
  rw [partition_b117]
  simp only [List.all_append, valid0_b117, valid1_b117, valid2_b117, valid3_b117, valid4_b117, valid5_b117, valid6_b117, valid7_b117, valid8_b117, valid9_b117, valid10_b117, valid11_b117, valid12_b117, valid13_b117, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b117 : state13_b117 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered117 :
    accumulate 1207039862 4194304 (records 631 input117) 0 = mask 4194304 := by
  calc
    accumulate 1207039862 4194304 (records 631 input117) 0 = state13_b117 := by
      rw [partition_b117, accumulate_append, edge0_b117, accumulate_append, edge1_b117, accumulate_append, edge2_b117, accumulate_append, edge3_b117, accumulate_append, edge4_b117, accumulate_append, edge5_b117, accumulate_append, edge6_b117, accumulate_append, edge7_b117, accumulate_append, edge8_b117, accumulate_append, edge9_b117, accumulate_append, edge10_b117, accumulate_append, edge11_b117, accumulate_append, edge12_b117, edge13_b117]
    _ = mask 4194304 := lastMask_b117

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage117 (q : ℕ) (lo : 1207039862 ≤ q) (hi : q < 1211234166) :
    Reach weight (range 132) 7 q :=
  certificate 1207039862 4194304 631 input117 witnessValid117 witnessCovered117 q lo hi

private def input118 : ℕ := 0x226d23b1307543710e499b411e5d8341127973410c7d7b310c9d53212a994b2136815b11448d23110a997b0120897b01249d62f12c9d5af126a152e1449552b11c8a091247008d247e4554bd23c99e1095ae88baf7046d6b7230c1b11066d48f2f684a1532248b9890016ecc1877660c33b30241d18718e8c28c7462053a3025dc9842ce4c01572608a3930e4dc98a22e4c3917262c83931441c98920e4c410726307b93163dc98a1ee4c48f72608d3830069c18730e0c31870610c3830661c18230e0c51770624bb831259c18c2ae0c514706349b832049c18f24e0c81170618db730c65b98930dcc6976e630bb732055b99128dcc01d6c61ce3630c71b18538d8c19c6c624db630e6db18536d8c61a6c62cd3631469b18934d8c41a6c630cb631665b18c30d8c7976c648b3632259b1902ad8c9946c648a3630481a98140d4c51f6a620fb530c7da98b3cd4c49e6a620f3530e79a98c3ad4c91b6a644db53206da98e36d4c99a6a650cb532665a99530d4c0a0686010343187da18b3ed0c51f68620fb431679a18a3cd0c49e68640eb431e75a18d3ad0c79c6864cdb43206da19632d0ca9968650cb432665a19630d0ca98686190b330a85998442ccc1a1666090b331281998640ccc69f6663cf3331c7999933accc91d66654e3332871999636ccca1b6664cdb332e69999634ccca9a6665ccb33068d918246c8c0a36461913230a89918344c8c0a2646011323148591933ec8c91f64644fb23207d91923cc8cb9d64658eb232a7591943ac8cb9b64664d3230491898148c4c024626191b130a8d898446c4c1a3626091b13028d898046c4c4a26262113130e89898644c4c621626290b131e81898e40c4c62062654fb13267d89963cc4ca9e62650f313267989983ac4cb9d62664e3133071899a36c4cc9a6260d2b03049581814ac0c0256060d23030491818148c0c024606211b030e8d818546c0c5a26062913030e89818644c0c721606350b031885818b42c0c8206063d03031c8181963ec0ca9f6064cfb032c7981953cc0ca1e60660eb033471819938c0cc1c60668db03326d81884cbcc3a65e61932f30a9979844cbcc1a65e62d2af3149579894abcc4255e61d2af30c95798b48bcc5245e62122f31c8d798d46bcc6235e62d1af32089798f44bcc6a25e64d0af32485799142bccb205e65502f32681799a3ebccc9f5e660faf3347979993cbccc1e5e670eaf33675799b38bcc1a95c6094ae302a5718052b8c3285c61542e308a1718350b8c1285c60542e3149d71894eb8c4275c61d3ae31c99718d4cb8c6265c6452ae32095718f4ab8c7255c64922e32291719048b8c7a45c6511ae3268d719246b8c8a35c65d12e32c89719544b8cd205c66502e33081719d3eb8ce9e5c670f2e306a9698254b4c0aa5a60152d308a5698352b4c0a95a6014ad312a1698850b4c3285a61142d3169d698a4eb4c4a75a6213ad30e9d69904cb4c7a65a63932d3249569914ab4c8255a63d2ad32691699248b4c8a45a64122d31e91699646b4caa35a6511ad3268d699744b4cb225a65512d32889699942b4cc215a66902d33281699d3eb4ce9e5a6055ac300ad618654b0c2aa5861152c306a9618254b0c0aa5860152c30ea5618652b0c2a9586114ac306a5618252b0c0a95862d42c314a1618950b0c4285861d42c30ca1618e4eb0c6a7586313ac3169d618a4eb0c9265864532c32099618f4cb0ca255864d2ac3249561914ab0caa45865122c32691619248b0cba3586591ac32a8d619446b0cc225865d12c33485619942b0ce205866d02c33481619e3eb0c52a5662552b310a9598754acc32a5661552b316a5598a52acc4a9566214ab30ea5598e50acc6a85663142b316a1598a50acc8a7566413ab31e9d598e4eacc6a75665132b3269959924caccba5566592ab32a9559944aaccba45665922b32a91599846accd225666512b33089599c42accda15667502b33881598e52a8c6a9546314aa316a5519150a8c8285463d42a31ca1518d50a8c9a7546493aa3229d51904ea8cba65465932a32a9951944ca8cc255465d2aa33291519848a8cd23546651aa33889519b44a8cd22546750aa33e81519e40a8c92852645429320a1498f50a4ca275264d3a93249d49914ea4cba65265932932a9949994aa4cc255266522933091499b46a4cd23526651a933889499b44a4cea15267d02933c8149974ea0cb27506553a83289d41994ca0cc26506692a833295419b48a0cd245066522833a8d419c46a0cda35067512833e85419e42a0cda64e66932733299399c4a9ccda54e67522733891399b489ccea34e67d12733c89399e4a98cea54c67d22633c91319f4698cf234c6810a633e91299e4894d0224a6811a43428921a04490d0a246631da0b76829da0976821da0776819da0576811da1374849d21174841d20f74839d20d74831d2187285dca1672855ca1472871c21b70869c21970861c21d6e871ba1b6e87db21e6c875b2216a881aa2168881a223668899a216689592246488d9222648998a25628918a23628998225608918223608a17a275e8997a2b5c8a972295c8a1722b5a8a96a295a8ad622a588a562036cc09b3016cc01b30c6ac2dab0a6ac25ab086ac1dab1168c41a30f68c39a30d68c559b1466c4d9b1864c5d931962c618b1a60c757b1c5ec75731c5cc7d6b1e5ac756b2058c855b2154c914b2352c894b2650c9543264ece1dbbb67

private def chunk0_b118 : List Record := records 48 0x2b5a8a96a295a8ad622a588a562036cc09b3016cc01b30c6ac2dab0a6ac25ab086ac1dab1168c41a30f68c39a30d68c559b1466c4d9b1864c5d931962c618b1a60c757b1c5ec75731c5cc7d6b1e5ac756b2058c855b2154c914b2352c894b2650c9543264ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b118 : chunk0_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk0_b118 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b118 : accumulate 1211234166 4194304 chunk0_b118 0 = state0_b118 := by
  decide +kernel

private def chunk1_b118 : List Record := records 48 0x22e9083a41ee9073a41ae9063a430e50bb942ce50ab9428e50e38436e10d38432e10c3843add0e37436dd0fb643cd90eb6442d51035442d11034446cd1133442cd12b2448c911b2444c9133144ac51231446c5133044ac11230446c1142f44ebd132f456b9152e452b9142e4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b118 : chunk1_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk1_b118 state0_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b118 : accumulate 1211234166 4194304 chunk1_b118 state0_b118 = state1_b118 := by
  decide +kernel

private def chunk2_b118 : List Record := records 48 0x184ca0cd25506652a833691419a48a0cca4506751a83388d419b46a0cea25067d0a833c85419b4c9ccd264e66532733895399b4a9ccea44e67122733691399d469ccfa24e67912733c95319d4a98cfa44c67922633e8d319e4698d0214c67d22533c9129a04494d023486851243408921a1448cc63b416ed053b412ed043b40eed033b40aed023b426e9093a4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b118 : chunk2_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk2_b118 state1_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b118 : accumulate 1211234166 4194304 chunk2_b118 state1_b118 = state2_b118 := by
  decide +kernel

private def chunk3_b118 : List Record := records 48 0x269d51924ea8c8a7546413aa32e9951964ca8caa65465132a3309551974aa8cca45466122a3348d519946a8ce225466d12a33489519d42a8cfa05467902a324a1499150a4c8285263d4293289d49934ea4c927526453a932e9949964ca4caa6526652a933095499948a4cc245266d1a93348d499946a4ce225266d12933a85499f40a4cf205265d3a832c9d41954ea0ca27506653283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b118 : chunk3_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk3_b118 state2_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b118 : accumulate 1211234166 4194304 chunk3_b118 state2_b118 = state3_b118 := by
  decide +kernel

private def chunk4_b118 : List Record := records 48 0x14a9598954acc42a5661d52b30ca9598554acc5a9566294ab312a5598852acc3a95663942b31aa1598c50acc5a85662942b3229d59904eacc7a7566393ab31a9d59944cacc9a65664932b32e9559964aaccaa5566512ab32e91599648accaa4566611ab33489599944accc22566710ab33685599d40acce20566394aa31aa5518c52a8c5a95464542a320a1518f50a8c7285463542a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b118 : chunk4_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk4_b118 state3_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b118 : accumulate 1211234166 4194304 chunk4_b118 state3_b118 = state4_b118 := by
  decide +kernel

private def chunk5_b118 : List Record := records 48 0xaa9618454b0c1aa5860952c302a9618054b0c3a9586194ac30aa5618452b0c1a9586094ac302a5618b50b0c5285862542c310a1618750b0c328586393ac31a9d618c4eb0c5a7586293ac3249961914cb0c8265863d32c3289561934ab0c925586452ac32a91619448b0c9a45864922c32e8d619646b0caa3586511ac33089619744b0cd21586650ac33881619b40b0cd2058678fac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b118 : chunk5_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk5_b118 state4_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b118 : accumulate 1211234166 4194304 chunk5_b118 state4_b118 = state5_b118 := by
  decide +kernel

private def chunk6_b118 : List Record := records 48 0x3a79719c3cb8c1aa5a60952d302a9698054b4c2295a60d4ad302a5698052b4c4a85a62142d30ca1698450b4c5a75a6293ad3129d69884eb4c3a75a64132d31e99698e4cb4c9255a6452ad32095698f4ab4c9a45a64922d32291699048b4c7a45a6591ad32a8d699446b4c9a35a65d12d32c89699544b4ca225a6650ad33085699a40b4cca05a674fad33a79698156b0c02b5861952c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b118 : chunk6_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk6_b118 state5_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b118 : accumulate 1211234166 4194304 chunk6_b118 state5_b118 = state6_b118 := by
  decide +kernel

private def chunk7_b118 : List Record := records 48 0x2c81799540bcc9a05e668faf3327d79983ebccd1e5e664f2f33079799c3abccd9d5e66ce2f306a5718252b8c0a95c6014ae30ca1718550b8c2285c60d42e304a1718150b8c5275c6253ae3109d71874eb8c7265c63532e3189971914ab8c8255c63d2ae31c95719248b8c8a45c64122e31e91719446b8c9a35c6491ae3228d719744b8cb225c65512e33481719940b8cc205c674fae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b118 : chunk7_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk7_b118 state6_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b118 : accumulate 1211234166 4194304 chunk7_b118 state6_b118 = state7_b118 := by
  decide +kernel

private def chunk8_b118 : List Record := records 48 0x1689818a44c0c3a26061913031c85818d42c0c6216062d0b032081818f40c0c72060658fb032a7d81933ec0cb1e60654f303287981983ac0cd1c60664e3033071819a36c0cc9b6062132f30e9979864cbcc2a65e61132f30699798b4abcc5255e6252af3109579874abcc3255e62d22f31491798848bcc7235e6351af3188d798b46bcc8225e63d12f31a89799342bcc9215e6450af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b118 : chunk8_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk8_b118 state7_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b118 : accumulate 1211234166 4194304 chunk8_b118 state7_b118 = state8_b118 := by
  decide +kernel

private def chunk9_b118 : List Record := records 48 0x2e7591963ac8ca9d64650eb232e6d919934c8c1246260523130091898646c4c2a3626111b13068d898246c4c0a3626011b131289898844c4c3a26261913131885898a42c4c7a0626390313188189953ec4c99f62658f3132a7989943cc4c99e62660eb132e75899938c4cc1c62668db13326989834ac0c125606052b030095818348c0c1246060523030091818846c0c3a3606151b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b118 : chunk9_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk9_b118 state8_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b118 : accumulate 1211234166 4194304 chunk9_b118 state8_b118 = state9_b118 := by
  decide +kernel

private def chunk10_b118 : List Record := records 48 0x1279a1903ad0c79d68634eb431e71a19336d0c81b68658cb432a65a19432d0c99968658c3432a61a18642ccc2a1666110b330685998242ccc4a06661903331a7d998f3cccc71e6664ceb332475999538ccca1c66658db33286d999336cccb9a66658d3332a69999732ccc1a3646091b23028d918644c8c2a26460d13230289918044c8c5216464cfb23247d91913ec8c81f64648f323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b118 : chunk10_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk10_b118 state9_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b118 : accumulate 1211234166 4194304 chunk10_b118 state9_b118 = state10_b118 := by
  decide +kernel

private def chunk11_b118 : List Record := records 48 0x75b18738d8c31c6c614e3630671b18936d8c39b6c614db631869b18b34d8c51a6c624d3631069b18c32d8c5996c630c3631e5db1922cd8c8966c640ab632651b19228d8c1206a6050353147da9883ed4c31f6a62cf3531279a9883cd4c39e6a630eb53246da99136d4c81b6a638db532669a99432d4c9996a654c3530281a18040d0c61f6862cfb43147da1883ed0c59e68628f343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b118 : chunk11_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk11_b118 state10_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b118 : accumulate 1211234166 4194304 chunk11_b118 state10_b118 = state11_b118 := by
  decide +kernel

private def chunk12_b118 : List Record := records 48 0x3cbda12854c8922e624005bb3061dd9830cecc0907461c63a30a31d18814e8c09772610b3930055c98228e4c393726288b930e45c98b20e4c5107262483931041c98c1ee4c58f726287b93123dc98234e0c01a7061cc3830c61c18430e0c19870608c383145dc1892ee0c49670630ab831451c18d26e0c8127063c93832045c18636dcc3196e624c3731a5db98c2edcc8156e644a373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b118 : chunk12_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk12_b118 state11_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b118 : accumulate 1211234166 4194304 chunk12_b118 state11_b118 = state12_b118 := by
  decide +kernel

private def chunk13_b118 : List Record := records 26 0x89b48ec4c1d50dc439266d0479760d0449e5cd0431f5ecc432754c84aa652c84da056c4512348c442a65ec048225ec0492758bc4b2756bc49a854b8512554ac4722824491c023491f91552f48f26784256ba22ebdc11b5adc8c306c4419b52

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b118 : chunk13_b118.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b118 : ℕ := eval% accumulate 1211234166 4194304 chunk13_b118 state12_b118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b118 : accumulate 1211234166 4194304 chunk13_b118 state12_b118 = state13_b118 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b118 :
    records 650 input118 = chunk0_b118 ++ (chunk1_b118 ++ (chunk2_b118 ++ (chunk3_b118 ++ (chunk4_b118 ++ (chunk5_b118 ++ (chunk6_b118 ++ (chunk7_b118 ++ (chunk8_b118 ++ (chunk9_b118 ++ (chunk10_b118 ++ (chunk11_b118 ++ (chunk12_b118 ++ (chunk13_b118))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid118 : (records 650 input118).all (valid 7) = true := by
  rw [partition_b118]
  simp only [List.all_append, valid0_b118, valid1_b118, valid2_b118, valid3_b118, valid4_b118, valid5_b118, valid6_b118, valid7_b118, valid8_b118, valid9_b118, valid10_b118, valid11_b118, valid12_b118, valid13_b118, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b118 : state13_b118 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered118 :
    accumulate 1211234166 4194304 (records 650 input118) 0 = mask 4194304 := by
  calc
    accumulate 1211234166 4194304 (records 650 input118) 0 = state13_b118 := by
      rw [partition_b118, accumulate_append, edge0_b118, accumulate_append, edge1_b118, accumulate_append, edge2_b118, accumulate_append, edge3_b118, accumulate_append, edge4_b118, accumulate_append, edge5_b118, accumulate_append, edge6_b118, accumulate_append, edge7_b118, accumulate_append, edge8_b118, accumulate_append, edge9_b118, accumulate_append, edge10_b118, accumulate_append, edge11_b118, accumulate_append, edge12_b118, edge13_b118]
    _ = mask 4194304 := lastMask_b118

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage118 (q : ℕ) (lo : 1211234166 ≤ q) (hi : q < 1215428470) :
    Reach weight (range 132) 7 q :=
  certificate 1211234166 4194304 650 input118 witnessValid118 witnessCovered118 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1198651254≤q) (hi : q<1215428470) :
    Reach weight (range 132) 7 q := by
  by_cases t115 : q<1202845558
  · exact coverage115 q (by omega) t115
  by_cases t116 : q<1207039862
  · exact coverage116 q (by omega) t116
  by_cases t117 : q<1211234166
  · exact coverage117 q (by omega) t117
  exact coverage118 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
