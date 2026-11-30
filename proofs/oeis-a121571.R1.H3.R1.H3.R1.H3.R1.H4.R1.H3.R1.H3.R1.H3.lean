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

private def caps8 : List (List (Option ℕ)) := [[none,(some 118667300),none,none,none,none,none],[none,(some 118664414),(some 118667361),none,none,none,none],[none,(some 118660685),(some 118664533),(some 118667480),none,none,none],[none,(some 118653224),(some 118661033),(some 118664881),(some 118667828),none,none],[none,(some 118641993),(some 118653767),(some 118661576),(some 118665424),(some 118668371),none],[none,(some 118628914),(some 118643159),(some 118654933),(some 118662742),(some 118666590),(some 118669537)],[none,(some 118611529),(some 118631861),(some 118646106),(some 118657880),(some 118665689),(some 118669537)],[none,(some 118582500),(some 118615377),(some 118635709),(some 118649954),(some 118661728),(some 118669537)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 118539820),(some 118590309),(some 118623186),(some 118643518),(some 118657763),(some 118669537)],[none,(some 118493903),(some 118551594),(some 118602083),(some 118634960),(some 118655292),(some 118669537)],[none,(some 118424185),(some 118508148),(some 118565839),(some 118616328),(some 118649205),(some 118669537)],[none,(some 118338635),(some 118444517),(some 118528480),(some 118586171),(some 118636660),(some 118669537)],[none,(some 118253186),(some 118371512),(some 118477394),(some 118561357),(some 118619048),(some 118669537)],[none,(some 118141383),(some 118303675),(some 118422001),(some 118527883),(some 118611846),(some 118669537)],[none,(some 118001331),(some 118199074),(some 118361366),(some 118479692),(some 118585574),(some 118669537)],[none,(some 117823868),(some 118085294),(some 118283037),(some 118445329),(some 118563655),(some 118669537)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 117560878),(some 117929750),(some 118191176),(some 118388919),(some 118551211),(some 118669537)],[none,(some 117245619),(some 117679204),(some 118048076),(some 118309502),(some 118507245),(some 118669537)],[none,(some 116938949),(some 117407911),(some 117841496),(some 118210368),(some 118471794),(some 118669537)],[none,(some 116590527),(some 117136692),(some 117605654),(some 118039239),(some 118408111),(some 118669537)],[none,(some 116263794),(some 116851953),(some 117398118),(some 117867080),(some 118300665),(some 118669537)],[none,(some 115953302),(some 116632666),(some 117220825),(some 117766990),(some 118235952),(some 118669537)],[none,(some 115302951),(some 116386887),(some 117066251),(some 117654410),(some 118200575),(some 118669537)],[none,(some 114544830),(some 115771913),(some 116855849),(some 117535213),(some 118123372),(some 118669537)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 113623181),(some 115090995),(some 116318078),(some 117402014),(some 118081378),(some 118669537)],[none,(some 112655919),(some 114211340),(some 115679154),(some 116906237),(some 117990173),(some 118669537)],[none,(some 111281598),(some 113335283),(some 114890704),(some 116358518),(some 117585601),(some 118669537)],[none,(some 110199344),(some 112365534),(some 114419219),(some 115974640),(some 117442454),(some 118669537)],[none,(some 108894872),(some 111426427),(some 113592617),(some 115646302),(some 117201723),(some 118669537)],[none,(some 107421387),(some 110362686),(some 112894241),(some 115060431),(some 117114116),(some 118669537)],[none,(some 105735990),(some 108976808),(some 111918107),(some 114449662),(some 116615852),(some 118669537)],[none,(some 104057404),(some 107789675),(some 111030493),(some 113971792),(some 116503347),(some 118669537)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 101945987),(some 106223594),(some 109955865),(some 113196683),(some 116137982),(some 118669537)],[none,(some 100005529),(some 104477542),(some 108755149),(some 112487420),(some 115728238),(some 118669537)],[none,(some 97401564),(some 102946828),(some 107418841),(some 111696448),(some 115428719),(some 118669537)],[none,(some 94861182),(some 100642382),(some 106187646),(some 110659659),(some 114937266),(some 118669537)],[none,(some 92317876),(some 98593453),(some 104374653),(some 109919917),(some 114391930),(some 118669537)],[none,(some 90061153),(some 96595483),(some 102871060),(some 108652260),(some 114197524),(some 118669537)],[none,(some 86274335),(some 94533166),(some 101067496),(some 107343073),(some 113124273),(some 118669537)],[none,(some 81515543),(some 91819599),(some 100078430),(some 106612760),(some 112888337),(some 118669537)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 76233252),(some 87296743),(some 97600799),(some 105859630),(some 112393960),(some 118669537)],[none,(some 71050252),(some 82508829),(some 93572320),(some 103876376),(some 112135207),(some 118669537)],[none,(some 65304184),(some 77584582),(some 89043159),(some 100106650),(some 110410706),(some 118669537)],[none,(some 59967979),(some 73563015),(some 85843413),(some 97301990),(some 108365481),(some 118669537)],[none,(some 56216191),(some 70272035),(some 83867071),(some 96147469),(some 107606046),(some 118669537)],[none,(some 50741657),(some 67279682),(some 81335526),(some 94930562),(some 107210960),(some 118669537)],[none,(some 44023274),(some 62200234),(some 78738259),(some 92794103),(some 106389139),(some 118669537)],[none,(some 36368878),(some 56303672),(some 74480632),(some 91018657),(some 105074501),(some 118669537)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 28146771),(some 49963914),(some 69898708),(some 88075668),(some 104613693),(some 118669537)],[none,(some 19729363),(some 42202615),(some 64019758),(some 83954552),(some 102131512),(some 118669537)],[none,(some 11736807),(some 36267388),(some 58740640),(some 80557783),(some 100492577),(some 118669537)],[none,(some 5326166),(some 29913767),(some 54444348),(some 76917600),(some 98734743),(some 118669537)],[none,none,(some 25260960),(some 49848561),(some 74379142),(some 96852394),(some 118669537)],[none,none,(some 20580535),(some 47078103),(some 71665704),(some 96196285),(some 118669537)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 16327754),(some 43053787),(some 69032285),(some 94138956),(some 118669537)],[none,none,(some 10149790),(some 40858335),(some 67584368),(some 93562866),(some 118669537)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,none,(some 36128288),(some 66836833),(some 93562866),(some 118669537)],[none,none,none,(some 25842346),(some 62854321),(some 93562866),(some 118669537)],[none,none,none,(some 17571925),(some 56550891),(some 93562866),(some 118669537)],[none,none,none,(some 14592546),(some 54583900),(some 93562866),(some 118669537)],[none,none,none,(some 11496349),(some 53571512),(some 93562866),(some 118669537)],[none,none,none,(some 1472650),(some 51487703),(some 93562866),(some 118669537)],[none,none,none,none,(some 43547813),(some 93562866),(some 118669537)],[none,none,none,none,(some 31751866),(some 93562866),(some 118669537)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 58259840),(some 118669537)],[none,none,none,none,none,(some 56855022),(some 118669537)],[none,none,none,none,none,(some 53972025),(some 118669537)],[none,none,none,none,none,(some 49459903),(some 118669537)],[none,none,none,none,none,(some 43081509),(some 118669537)],[none,none,none,none,none,(some 41117927),(some 118669537)]]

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
private def input119 : ℕ := 0x734bdb08738c1a08348b1a08d42b1a09438b5988852b5788154ad78904cb5709548b1709452a9709650ad68a44aa160942f0c8b2082439240210a9e90f56f08baf704855b8244a9b91764d08e316440053b30225d9820eecc2867660483a30639d18618e8c48b746145ba30c29d1822ee4c1967260cab930455c98128e4c313726149b931249c98824e4c5917262483930e61c18530e0c19870608c383165dc1892ee0c39770630b3831659c18c2ae0c59570628ab831451c18f22e0c79070614e3730e6db98636dcc49a6e61cd3730c65b98c30dcc4986e63cbb732059b98e2cdcc6966e640a3731e51b9843ad8c11d6c624e3630c71b18a36d8c59a6c630cb631665b18a32d8c6986c648bb632459b1912cd8c8956c64ca3632251b18240d4c0206a62cfb53107da98a3cd4c49e6a638eb531875a98f38d4c71c6a634e353226da99036d4c99a6a648d3532a65a99232d4cb986a654c3532861a98042d0c2206860d03430281a18040d0c61f6862cfb43147da1903ad0c69d68648e3431e71a19336d0c89b68640db432869a19334d0cb196864ccb430089998742ccc3216660d0b330285998740ccc81f6663cfb331c7d99903cccc79e66638f333287599933accc91d66644eb332c71999538ccc99c66658db33286d999832cccb996660d1b23028d918644c8c2a26461113230689918144c8c4a1646210b23188191933ec8c91f64644fb23267991923cc8c89e64658eb232875919838c8cb9c64660db233269919834c8c0a5626012b130491898048c4c3a3626191b130a8d898446c4c1a3626091b131089898744c4c3226261513131a85898c42c4c8206263903131a8189963ec4ca9f62650fb13267d89973cc4ca9e62660eb133271899838c4cd1b62664db13089581814ac0c0256061523030891818348c0c1246060523030091818946c0c4236061d1b030a8d818446c0c5226062513031089818744c0c721606350b031885819140c0c8206063d03031c8181963ec0ca9f60650fb032e7981963cc0ca9e60664eb033075819a38c0cc9c60660e303346d819936c0c1275e6053af3009d79884cbcc3a65e62d2af3149579894abcc4255e61d2af31891798b48bcc5245e62522f31c8d798d46bcc6235e64512f32089798f44bcc7225e6510af32485799740bccb205e65502f32881799a3ebccc9f5e660faf3347979993cbcce1d5e66ceaf304a9718154b8c02a5c6114ae306a5718252b8c0a95c6014ae310a1718750b8c3285c61542e308a1718350b8c1285c62d3ae3149d71894eb8c4275c61d3ae31e99718e4cb8c6a65c63132e3249571904ab8c7a55c64922e32291719048b8c7a45c6511ae3268d719246b8cba25c65912e32a89719444b8cc215c66902e33281719d3eb8ce1f5c674f2e308a9698354b4c12a5a60552d300a9698552b4c2295a60d4ad304a5698152b4c0295a62542d310a1698750b4c3285a61542d308a1698c4eb4c5a75a6293ad3129d69884eb4c8265a63d32d31c99698d4cb4c9a55a6492ad3229569904ab4c7a55a64d22d32491699148b4cb235a6551ad3288d699346b4cba25a65912d32a89699a42b4cca15a6610ad33481699940b4ce9f5a674f2d306ad618256b0c0ab5861d52c30ca9618554b0c22a5860d52c304a9618154b0c4295861d4ac30ca5618552b0c2295860d4ac316a1618a50b0c4a85862142c30ea1618e4eb0c6a7586313ac3169d61924cb0c8a65864132c31e9961954ab0ca255864d2ac32495619648b0caa45865122c32691619746b0cb23586551ac3288d619844b0cd21586650ac33881619b40b0cf1f5862d52b314a9598954acc42a5661d52b30ca9598c52acc5a9566294ab312a5598852acc7285663542b318a159914eacc8275663d3ab31c9d598d4eaccb265665532b3289959934caccba5566592ab32a9559944aaccba45665922b32a91599946accc235666912b33289599d42acce215666d0ab33a81599c40acc729546354aa318a5519250a8c8a85464142a31ea1518e50a8c9a7546493aa3229d51974ca8cb265465532a33095519948a8cc24546691aa3328d519c44a8cda2546750aa33e81519e40a8c92852645429320a1498f50a4caa7526513a93269d49924ea4cc265265d32932c9949994aa4cc255266922933291499848a4cda3526691a93328d499d44a4ce225266d12933c85499d42a4cfa05267902932e9d41964ea0caa7506513a83349941994ca0cc265066d2a83349541994aa0ce245066d22833491419d46a0ce235066d1a833a89419f42a0cf215066d3273349939994c9ccea54e6712a733695399d489cce244e66d22733a8d399f449ccf224e67d2a633c95319f4898cf244c67d1a634085319f4894d0234a6851253408929a04690d0a24868112434289198d76831da0b76829da0976821da0776819da057684dd21274845d2107483dd20e74835d2187285dca1672855ca1472871c21b70869c21970861c21e6e875ba1c6e86dba1f6c879b21d6c885aa206a885a2206888d9a22668859a25648919223648899226628958a246288d8a26608958224608a17a275e8ad722a5c8a572285c8ad6a2a5a8a56a2b588a962046cc0db3026cc05b3006cc31ab0b6ac29ab096ac21ab076ac45a31068c3da30e68c599b1566c519b1366c65931864c5d931962c618b1a60c757b1c5ec75731c5cc816b1f5ac796b2058c855b2254c85532452c8d4b2750c9943264ece1dbbb67

private def chunk0_b119 : List Record := records 48 0x2a5a8a56a2b588a962046cc0db3026cc05b3006cc31ab0b6ac29ab096ac21ab076ac45a31068c3da30e68c599b1566c519b1366c65931864c5d931962c618b1a60c757b1c5ec75731c5cc816b1f5ac796b2058c855b2254c85532452c8d4b2750c9943264ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b119 : chunk0_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk0_b119 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b119 : accumulate 1215428470 4194304 chunk0_b119 0 = state0_b119 := by
  decide +kernel

private def chunk1_b119 : List Record := records 48 0x24e908ba420e907ba41ce906ba430e50bb942ce50ab9428e50e38436e10d38432e10c3843cdd0eb7438dd0db743ed90f3643ad910b5440d510b4440d111b3444cd10b344ac91232446c9113244cc512b1448c511b144cc112b0448c1142f44ebd15ae454b914ae450b915ad4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b119 : chunk1_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk1_b119 state0_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b119 : accumulate 1215428470 4194304 chunk1_b119 state0_b119 = state1_b119 := by
  decide +kernel

private def chunk2_b119 : List Record := records 48 0xda5506692a833295419c48a0cda45066922833a8d419c46a0cda35067512833e85419e42a0cda64e66932733299399d4a9cce254e66d2a733a91399c489ccda44e6751a733e89399e449ccfa54c6792a633e91319e4898cfa34c6810a633e9129a04694d0a24a6811253408d21a14490d0224868512331aed063b416ed053b412ed043b40eed033b40aed09ba4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b119 : chunk2_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk2_b119 state1_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b119 : accumulate 1215428470 4194304 chunk2_b119 state1_b119 = state2_b119 := by
  decide +kernel

private def chunk3_b119 : List Record := records 48 0x249d51914ea8cba65465932a32a9951984aa8cca45466122a3348d519946a8ce225466d12a33a85519f40a8cf2054649429322a1499050a4c7a8526553a93289d49934ea4c9275266132932e9949964ca4cca5526612a933491499948a4cc245266d1a93348d499946a4cea25267112933689499e42a4cea15267d02933c8149974ea0cb27506553a83289d419a4ca0cca6506613283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b119 : chunk3_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk3_b119 state2_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b119 : accumulate 1215428470 4194304 chunk3_b119 state2_b119 = state3_b119 := by
  decide +kernel

private def chunk4_b119 : List Record := records 48 0x16a9598a54acc4aa5662152b30ea9598654acc6295662d4ab314a5598952acc4295663942b31aa1598c50acc8a7566413ab31e9d598e4eacc6a75665932b32a9959944cacc9a65665d2ab32c9559954aacca255665d22b32c91599548accca3566611ab33489599944accea1566710ab33685599d40acce20566394aa31aa5518c52a8c9285464542a320a1518f50a8c7285464d3aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b119 : chunk4_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk4_b119 state3_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b119 : accumulate 1215428470 4194304 chunk4_b119 state3_b119 = state4_b119 := by
  decide +kernel

private def chunk5_b119 : List Record := records 48 0x3a79698356b0c12b586055ac30ea9618654b0c2aa5861152c306a9618254b0c0aa586214ac30ea5618652b0c2a9586114ac306a5618b50b0c5285862542c310a1618750b0c727586353ac3189d618b4eb0c9265864532c32099618f4cb0caa5586512ac3269561924ab0cb245865522c32891619348b0cba3586591ac32a8d619446b0cc22586690ac33285619c40b0cda058678fac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b119 : chunk5_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk5_b119 state4_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b119 : accumulate 1215428470 4194304 chunk5_b119 state4_b119 = state5_b119 := by
  decide +kernel

private def chunk6_b119 : List Record := records 48 0x3a79718454b4c1aa5a60952d302a9698054b4c2a95a6114ad306a5698252b4c0a95a6014ad312a1698850b4c3a85a61942d30aa1698450b4c6275a62d3ad3149d69894eb4c4275a64132d31e99698e4cb4c6a65a64d2ad3249569914ab4c8255a63d2ad32691699248b4c8a45a6591ad32a8d699446b4c9a35a65d12d32c89699544b4cd215a6650ad33085699a40b4cca05a674fad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b119 : chunk6_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk6_b119 state5_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b119 : accumulate 1215428470 4194304 chunk6_b119 state5_b119 = state6_b119 := by
  decide +kernel

private def chunk7_b119 : List Record := records 48 0x307d799a3cbccc9e5e670eaf33675798254b8c0aa5c60152e308a5718352b8c1295c6054ae300a5718850b8c3a85c61942e30aa1718450b8c1a85c60942e3169d718a4eb8c4a75c6213ae30e9d718f4cb8c7265c63532e3189971924ab8c8255c63d2ae32491719148b8c8245c63d22e3288d719346b8c9235c65d12e32c89719544b8ca225c6610ae33481719940b8ce9f5c670fae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b119 : chunk7_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk7_b119 state6_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b119 : accumulate 1215428470 4194304 chunk7_b119 state6_b119 = state7_b119 := by
  decide +kernel

private def chunk8_b119 : List Record := records 48 0x1a85818c42c0c8a06064103031e81818e40c0cb1f60654fb03287d81973cc0cb1e60654f303327581983ac0cd1c60664e3033071819a36c0cc9b606093af3029d79804ebcc4265e61d32f31695798a4abcc4a55e6212af30e95798c48bcc5a45e62922f31291798e46bcc6a35e6311af32289799044bcc7a25e63912f32885799242bccba05e65902f32a81799440bccd1f5e664faf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b119 : chunk8_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk8_b119 state7_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b119 : accumulate 1215428470 4194304 chunk8_b119 state7_b119 = state8_b119 := by
  decide +kernel

private def chunk9_b119 : List Record := records 48 0x95898248c4c0246261d1b130c8d898546c4c2236260d1b13048d898844c4c3a26261913130a89898d42c4c6216264103131c81898d40c4cb1f62654fb13287d89933ec4cb9e62654f3133075899938c4cc1c62668db13326d89844ac0c0a5606012b030a91818448c0c1a46060923030291818048c0c4a3606211b030e8d818546c0c2236062913031289818844c0c3a2606390b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b119 : chunk9_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk9_b119 state8_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b119 : accumulate 1215428470 4194304 chunk9_b119 state8_b119 = state9_b119 := by
  decide +kernel

private def chunk10_b119 : List Record := records 48 0x2665a18044ccc3a1666190b330685998142ccc3a066640fb331e7d998e3eccc81e6663cf3331c7999943accc99d66648eb332275999638ccca9c6664ce3332c6d999436cccc196665ccb33068d918146c8c3226461513230889918344c8c0a2646250b231085918c40c8c99f64648fb23227d91933cc8c91e64644f3232c7591943ac8cc1c6465ce323306d919934c8cc1a646052b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b119 : chunk10_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk10_b119 state9_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b119 : accumulate 1215428470 4194304 chunk10_b119 state9_b119 = state10_b119 := by
  decide +kernel

private def chunk11_b119 : List Record := records 48 0x1865b18b32d8c5196c634c363245db1922cd8c8966c644ab632651b19128d8c1206a6010353167da9883ed4c51e6a624f3531c75a98c3ad4c79c6a638e3531a71a99136d4c81b6a64cd3532469a99532d4c9196a65cc3532a61a99430d4c0216861103430681a18140d0c02068630fb43167da18a3ed0c81d68634eb432471a18f38d0c99b68644db43206da19434d0c99a68658cb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b119 : chunk11_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk11_b119 state10_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b119 : accumulate 1215428470 4194304 chunk11_b119 state10_b119 = state11_b119 := by
  decide +kernel

private def chunk12_b119 : List Record := records 48 0xa2dd18614e8c1177260cb3930655c9822ae4c094726189b930a4dc98924e4c4127262c8b931241c98730e0c2987060cc3830461c18b2ee0c4977061cbb831859c18b2ce0c6157062cab831455c18a28e0c7917063c83830a71b98736dcc31b6e624d3730e69b98632dcc6186e624c3731e5db9902cdcc7166e634b3732051b98f28dcc21d6c608eb631271b18638d8c51b6c62cd363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b119 : chunk12_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk12_b119 state11_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b119 : accumulate 1215428470 4194304 chunk12_b119 state11_b119 = state12_b119 := by
  decide +kernel

private def chunk13_b119 : List Record := records 30 0x39a5ed8439c60d041a458d046a158d04a1c5acc44295abc40aa56bc48265ab84aa458b84a2954b84b2856b4522550b04a178645904121c92010854f487ab7845d7b8242adc12254dc8bb2684718b220029d98112ecc1077661433b30241d1831ce8c30c746245ba3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b119 : chunk13_b119.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b119 : ℕ := eval% accumulate 1215428470 4194304 chunk13_b119 state12_b119

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b119 : accumulate 1215428470 4194304 chunk13_b119 state12_b119 = state13_b119 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b119 :
    records 654 input119 = chunk0_b119 ++ (chunk1_b119 ++ (chunk2_b119 ++ (chunk3_b119 ++ (chunk4_b119 ++ (chunk5_b119 ++ (chunk6_b119 ++ (chunk7_b119 ++ (chunk8_b119 ++ (chunk9_b119 ++ (chunk10_b119 ++ (chunk11_b119 ++ (chunk12_b119 ++ (chunk13_b119))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid119 : (records 654 input119).all (valid 7) = true := by
  rw [partition_b119]
  simp only [List.all_append, valid0_b119, valid1_b119, valid2_b119, valid3_b119, valid4_b119, valid5_b119, valid6_b119, valid7_b119, valid8_b119, valid9_b119, valid10_b119, valid11_b119, valid12_b119, valid13_b119, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b119 : state13_b119 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered119 :
    accumulate 1215428470 4194304 (records 654 input119) 0 = mask 4194304 := by
  calc
    accumulate 1215428470 4194304 (records 654 input119) 0 = state13_b119 := by
      rw [partition_b119, accumulate_append, edge0_b119, accumulate_append, edge1_b119, accumulate_append, edge2_b119, accumulate_append, edge3_b119, accumulate_append, edge4_b119, accumulate_append, edge5_b119, accumulate_append, edge6_b119, accumulate_append, edge7_b119, accumulate_append, edge8_b119, accumulate_append, edge9_b119, accumulate_append, edge10_b119, accumulate_append, edge11_b119, accumulate_append, edge12_b119, edge13_b119]
    _ = mask 4194304 := lastMask_b119

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage119 (q : ℕ) (lo : 1215428470 ≤ q) (hi : q < 1219622774) :
    Reach weight (range 132) 7 q :=
  certificate 1215428470 4194304 654 input119 witnessValid119 witnessCovered119 q lo hi

private def input120 : ℕ := 0x4a056dc4a2452d04a2352d0499560cc471d60c849a354c84c2550c84a1a5cc4502550c04f2550c049235ab8452a56b8402a56b84a1e8445cdc2222a5f91b48fc8d247e46933d232a5e11d52ec92a970439937224c5b91960d88fad6c40c53b30821d98310ecc2877660083a30e39d1841ce8c18e7460473a30e35d1831ae8c30c746185ba31029d18828e4c2147260ca3931649c98922e4c6107262c8393163dc98d1ce4c11a7061cc383145dc18b2ae0c8127063893830275b9803adcc11c6e61cdb730c6db98436dcc49a6e61cd3732059b9902adcc01f6c61ceb630c75b1843ad8c49c6c620e3630c71b18b36d8c51b6c618db631669b18d32d8c5996c64cbb630881a98340d4c39f6a63ceb532271a99038d4c79c6a648db53206da99434d4c91a6a644d3532865a99730d4ca986a650c3530285a18042d0c61f6862cfb431679a1913ad0c81d68634eb432671a19238d0c79c6864cdb43226da19534d0ca1a6865ccb432865a19730d0c1226660513330e85998b40ccc4206661d0333207d998f3eccc69f66640f3331c7999943accc99d66658e3332871999338cccb9b66658db33286d999734cccc196660d1b23028d918046c8c3a26461913230689918e40c8c6a0646310323168191923ec8c89f64650f323247991973ac8cb1d64654eb23326d919934c8c0a5626012b130691898248c4c024626211b130e8d898546c4c223626091b131689898944c4c721626350b132081898e40c4ca1f6264cfb132c7989943cc4cc1d62668e3133071899a36c4cc9b6260133030a9581834ac0c125606052b030095818548c0c2246060d23030491818148c0c4a3606211b030e8d818546c0c6226062d13031289818844c0c7a1606390b031885819240c0c8a06064103031e8181973ec0cb1f60654fb03287d81963cc0ca9e60650f303327581983ac0cd1c60664e303069d79824ebcc0a75e6013af3129979884cbcc3a65e61932f31895798b4abcc5255e6252af31891798b48bcc5245e62522f31e8d798e46bcc6a35e6311af32289799044bcc7a25e6550af32885799342bccba05e65902f32a81799440bccd1f5e664faf33875798354b8c12a5c60552e308a5718352b8c1295c6054ae312a1718850b8c3a85c61942e30aa1718450b8c5a75c6293ae3129d71884eb8c8265c63d32e31c99718d4cb8c9255c6452ae32095718f4ab8c9a45c64922e32291719048b8c7a45c6591ae32a8d719446b8c9a35c65d12e32c89719444b8cca15c6610ae33481719940b8ce9f5c674f2e300ad698554b4c22a5a60d52d304a9698154b4c02a5a6194ad30aa5698452b4c1a95a6094ad302a5698052b4c5285a62542d310a1698750b4c3285a61542d3189d698b4eb4c5275a6253ad3229969904cb4c7a65a63932d31a9969934ab4c9255a6452ad32095699448b4c9a45a64522d32e8d699646b4caa35a6511ad32e89699644b4caa25a6690ad33285699842b4cda05a66902d33281699e3eb4ce9f5a60d5ac304ad618156b0c02b5862152c30ea9618654b0c2aa5861152c306a9618254b0c0aa586254ac310a5618752b0c329586154ac308a5618c50b0c5a85862942c312a1618e4eb0c6a7586313ac3269961924cb0c8a65864132c31e9961954ab0ca255864d2ac32e91619648b0caa45865122c32691619746b0cb23586551ac33089619b42b0cd21586650ac33881619b40b0cf1f5862d52b314a9598954acc42a5661d52b318a5598b52acc529566254ab31ca1598d50acc628566493ab3229d59904eacc7a75665932b32a9959944cacc9a65665d2ab32c9559954aaccc245665d22b32c91599946accc235666912b33289599d42acce215666d0ab33a81598e52a8c6a9546314aa324a1519150a8c8285463d42a3289d51934ea8c927546453aa32e9951964ca8caa6546652aa33095519a48a8cca45466122a3368d519a46a8cca35467112a33689519e42a8cea15467d02a33c81519350a4c92852645429320a1498f50a4cb27526553a93289d49934ea4cc265265d3293349549994aa4cc255266922933291499848a4ce235266d1a93348d499d44a4ce225266d12933e85499e42a4cfa05267902932e9d41964ea0caa7506693283329941984ca0cda5506692a833295419c48a0cda45066922833a8d419c46a0cf225067512833e85419e42a0ce264e66d32733499399d4a9cce254e66d2a733a91399c489ccf234e6751a733e89399e449ccfa54c6792a633e91319e4898cfa34c6811263408d29a14494d0224a6811a43428921a04490d0a246639da0d76831da0b76829da0976821da0776819da1374849d21174841d20f74839d20d74865ca187285dca1672855ca1472875c21c7086dc21a70865c21e6e875ba1c6e86dba1f6c879b21d6c885aa206a885a2206888d9a22668859a25648919223648899226628958a246288d8a26608958224608a17a275e8ad722a5c8a5722b5a8a96a295a8ad622a58815b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab086ac45a31068c3da30e68c599b1566c519b1366c65931864c5d931962c69831d5ec717b1e5cc75731c5cc816b1f5ac796b2058c855b2254c85532452c8d4b2750c9943264ece1dbbb67

private def chunk0_b120 : List Record := records 48 0x295a8ad622a58815b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab086ac45a31068c3da30e68c599b1566c519b1366c65931864c5d931962c69831d5ec717b1e5cc75731c5cc816b1f5ac796b2058c855b2254c85532452c8d4b2750c9943264ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b120 : chunk0_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk0_b120 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b120 : accumulate 1219622774 4194304 chunk0_b120 0 = state0_b120 := by
  decide +kernel

private def chunk1_b120 : List Record := records 48 0x22e9083a41ee9073a41ae90cb9430e50bb942ce50ab9428e50eb8438e10db8434e10cb843cdd0eb7438dd0db743ed90f3643ad910b5440d510b4440d111b3444cd10b344ac91232446c9113244cc512b1448c511b144cc112b0448c1142f44ebd15ae454b914ae456b5152d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b120 : chunk1_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk1_b120 state0_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b120 : accumulate 1219622774 4194304 chunk1_b120 state0_b120 = state1_b120 := by
  decide +kernel

private def chunk2_b120 : List Record := records 48 0x1b4aa0cd25506652a833891419b48a0cd24506751a83388d419e44a0cea25067d0a833c85419c4c9ccda64e66932733a95399c4a9ccda54e67522733891399e469ccea34e67d12733c89399f4a98cf254c67d22633c91319f4698d0224c6811a53428929a04494d023486851243408921a1448cc73b41aed063b416ed053b412ed043b40eed033b426e9093a4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b120 : chunk2_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk2_b120 state1_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b120 : accumulate 1219622774 4194304 chunk2_b120 state1_b120 = state2_b120 := by
  decide +kernel

private def chunk3_b120 : List Record := records 48 0x2a9951994aa8cc255466922a33291519848a8cda3546691aa3328d519c44a8cda2546790aa33a85519f40a8cf205464d429324a1499150a4c8285263d42932c9d49954ea4ca275264d3a93309949974ca4cd25526652a933095499a48a4cca4526612293388d499b46a4cd235267512933889499b44a4cfa1526790a933e81499e40a4cba7506593a832a9d419a4ca0cca6506613283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b120 : chunk3_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk3_b120 state2_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b120 : accumulate 1219622774 4194304 chunk3_b120 state2_b120 = state3_b120 := by
  decide +kernel

private def chunk4_b120 : List Record := records 48 0x3c7d618b54acc52a5662552b310a9598754acc6295662d4ab314a5598952acc7285663542b318a159924eacc8a7566413ab31e9d59964caccaa65665132b3269959974aaccb25566552ab33091599748accb24566651ab3308d599a44accca2566750ab33885599b42accea0566394aa31aa5518c52a8c9285464542a320a1518f50a8ca275464d3aa3249d51914ea8cba65465932a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b120 : chunk4_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk4_b120 state3_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b120 : accumulate 1219622774 4194304 chunk4_b120 state3_b120 = state4_b120 := by
  decide +kernel

private def chunk5_b120 : List Record := records 48 0x3a7d698356b0c12b586055ac300ad618854b0c3aa5861952c30aa9618454b0c1aa5860952c302a9618952b0c4295861d4ac30ca5618552b0c2295863142c316a1618a50b0c4a8586393ac31a9d618c4eb0c9a65864932c3229961904cb0c7a6586552ac3289561934ab0cba45865922c32a91619448b0c9a45865d1ac32c8d619546b0cc225866d0ac33485619942b0ce205866d02c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b120 : chunk5_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk5_b120 state4_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b120 : accumulate 1219622774 4194304 chunk5_b120 state4_b120 = state5_b120 := by
  decide +kernel

private def chunk6_b120 : List Record := records 48 0x8a9698354b4c12a5a60552d300a9698652b4c2a95a6114ad306a5698252b4c0a95a6014ad314a1698950b4c4285a61d42d30ca1698550b4c6275a62d3ad3149d69894eb4c8a65a64132d31e99698e4cb4c6a65a64d2ad3249569914ab4c8255a65122d32691699148b4cba35a6591ad32a8d699446b4cba25a65912d32a89699a42b4cca15a6610ad33681699a40b4cca05a678fad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b120 : chunk6_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk6_b120 state5_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b120 : accumulate 1219622774 4194304 chunk6_b120 state5_b120 = state6_b120 := by
  decide +kernel

private def chunk7_b120 : List Record := records 48 0x347d79993ebcce1d5e60d52e304a9718154b8c2295c60d4ae304a5718152b8c4a85c62142e30ea1718650b8c2a85c61142e3169d718a4eb8c4a75c6213ae32099718f4cb8c7265c63532e3249571914ab8c8255c63d2ae32691719248b8c8a45c64122e31e91719646b8caa35c6511ae3268d719744b8cb225c65112e33285719842b8cd205c66502e33a7d719d3cb8c02b5a61552d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b120 : chunk7_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk7_b120 state6_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b120 : accumulate 1219622774 4194304 chunk7_b120 state6_b120 = state7_b120 := by
  decide +kernel

private def chunk8_b120 : List Record := records 48 0x1e85818e42c0c6216064903032281819040c0c7a06065cfb032c7d81953ec0ca1f60658f3032a7981943cc0cc9d60660eb033471819938c0c1a75e6093af3029d79804ebcc4a65e62132f30e9979864cbcc6255e62d2af3149579894abcc6245e62d22f31491798948bcc7a35e6391af31a8d798c46bcc8a25e64112f31e89799542bcca215e64d0af32e81799640bccaa05e65102f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b120 : chunk8_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk8_b120 state7_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b120 : accumulate 1219622774 4194304 chunk8_b120 state7_b120 = state8_b120 := by
  decide +kernel

private def chunk9_b120 : List Record := records 48 0x2c7591953ac8cc9b64664d323029589804ac4c1a46260923130091898846c4c3a3626151b13088d898246c4c5a26262513131c85898d42c4c820626390313287d89933ec4cb1e62650f3133075899a38c4cc1c62668db13326d89804cc0c2a56060d2b03049581814ac0c0256061523030891818348c0c124606052303128d818846c0c3a3606151b031889818b44c0c4a2606211303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b120 : chunk9_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk9_b120 state8_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b120 : accumulate 1219622774 4194304 chunk9_b120 state8_b120 = state9_b120 := by
  decide +kernel

private def chunk10_b120 : List Record := records 48 0x2075a18d3ad0c99c68648e3431e71a19336d0c89b68654d3432869a19732d0ca196865cc3430489998144ccc3a16662d03331081998740ccc81f6663cfb331a7d99903cccc71e66650eb332675999638ccca1c6664ce3332e6d999636ccca1b6665cd3333065998346c8c0a3646011b230e89918644c8c1a26463903231a81918c40c8c5a064648fb23227d91943cc8c91e6465ceb23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b120 : chunk10_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk10_b120 state9_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b120 : accumulate 1219622774 4194304 chunk10_b120 state9_b120 = state10_b120 := by
  decide +kernel

private def chunk11_b120 : List Record := records 48 0x2049c18e24e0c09d6e600eb730471b98736dcc31b6e610db731269b98734dcc8166e640ab73007db1873ad8c31d6c610eb631271b18838d8c31c6c62cdb63146db18636d8c59a6c634cb631665b1932ed8c2206a60d03530e7da98f3ad4c89c6a640e3531e71a99236d4c81b6a650d3532469a99134d4ca196a65cc3532a61a99430d4c0a1686010b43187da18b3ed0c59e68644eb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b120 : chunk11_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk11_b120 state10_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b120 : accumulate 1219622774 4194304 chunk11_b120 state10_b120 = state11_b120 := by
  decide +kernel

private def chunk12_b120 : List Record := records 48 0x268d53213095432128697311409543013c954301248d6ae114a95ae100a95ae1287a1117370888a97e46d23f23491f91a4cf48ca9784754bb24aa5c10e64dc89316e46583623eb5b10314ecc2087660c43b30a1dd98020e8c38e7461073a30639d1811ce8c38d7460c6ba30c31d18616e8c40a74620a3930851c98328e4c592726248b931841c98b20e4c58f7263473930469c18730e0c5177062cab83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b120 : chunk12_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk12_b120 state11_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b120 : accumulate 1219622774 4194304 chunk12_b120 state11_b120 = state12_b120 := by
  decide +kernel

private def chunk13_b120 : List Record := records 5 0x12815b7128914b41288d4b41265583311c758321

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b120 : chunk13_b120.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b120 : ℕ := eval% accumulate 1219622774 4194304 chunk13_b120 state12_b120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b120 : accumulate 1219622774 4194304 chunk13_b120 state12_b120 = state13_b120 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b120 :
    records 629 input120 = chunk0_b120 ++ (chunk1_b120 ++ (chunk2_b120 ++ (chunk3_b120 ++ (chunk4_b120 ++ (chunk5_b120 ++ (chunk6_b120 ++ (chunk7_b120 ++ (chunk8_b120 ++ (chunk9_b120 ++ (chunk10_b120 ++ (chunk11_b120 ++ (chunk12_b120 ++ (chunk13_b120))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid120 : (records 629 input120).all (valid 7) = true := by
  rw [partition_b120]
  simp only [List.all_append, valid0_b120, valid1_b120, valid2_b120, valid3_b120, valid4_b120, valid5_b120, valid6_b120, valid7_b120, valid8_b120, valid9_b120, valid10_b120, valid11_b120, valid12_b120, valid13_b120, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b120 : state13_b120 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered120 :
    accumulate 1219622774 4194304 (records 629 input120) 0 = mask 4194304 := by
  calc
    accumulate 1219622774 4194304 (records 629 input120) 0 = state13_b120 := by
      rw [partition_b120, accumulate_append, edge0_b120, accumulate_append, edge1_b120, accumulate_append, edge2_b120, accumulate_append, edge3_b120, accumulate_append, edge4_b120, accumulate_append, edge5_b120, accumulate_append, edge6_b120, accumulate_append, edge7_b120, accumulate_append, edge8_b120, accumulate_append, edge9_b120, accumulate_append, edge10_b120, accumulate_append, edge11_b120, accumulate_append, edge12_b120, edge13_b120]
    _ = mask 4194304 := lastMask_b120

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage120 (q : ℕ) (lo : 1219622774 ≤ q) (hi : q < 1223817078) :
    Reach weight (range 132) 7 q :=
  certificate 1219622774 4194304 629 input120 witnessValid120 witnessCovered120 q lo hi

private def input121 : ℕ := 0x124d53a11e953b811e717b411e816341146d833128815b3130755b311e4d8b210aa56301368163012a9962e146993ae1245e190d450886278046cfc023691f11750f488ac7648d23b222b9c92252e486346c47d6b6242b1b12756cc8289766104bb30221d98322e8c30e746086ba30c31d18814e8c11772614b3930a55c9822ae4c29472610a393144dc98626e4c592726288b931245c98e20e4c60e72600e3830469c18132e0c41870618c3831459c18d28e0c614706409b831c4dc19022e0c21d6e60ceb73106db98436dcc5196e630c3732459b98e2cdcc9156e640ab73027db1833ad8c51c6c61ce3630a71b18b36d8c51b6c624db631c69b18d34d8c59a6c628d3631a65b18f30d8c9976c648bb632259b1942ad8c9956c644ab632651b18042d4c2206a60903530281a98040d4c59f6a624f3532075a99038d4c79b6a654d3532669a99532d4ca196a64ccb532e61a99530d4c1a16861903430881a18340d0c0a068630fb43167da18a3ed0c71e68634f3431879a18b3cd0c79d68638eb432471a19634d0c1a26660913330e85998542ccc520666250333227d998f3eccc71f66648f3332a7599933acccb9c66658e3332871999736cccb1b66654db333069999734cccc19666012b230a8d918146c8c0236462113230e89918644c8c2a2646310b231685918e40c8c6a0646310323287d91933ec8c91f6464cf323247991973ac8cb1d64654eb233071919936c8cc1b646112b13069589824ac4c0a5626012b130891898348c4c1246260523130091898846c4c3a3626191b130a8d898446c4c5a26261d13131a85898c42c4c8206265cfb132c7d89953ec4ca1f6265cf3132a7989943cc4cc9d62660eb133471899938c4cc1c62664db13029981804cc0c125606012b030e91818648c0c2246060d23030491818148c0c4a3606211b030e8d818646c0c2a36063113031289819042c0c7a1606390b031a85819240c0c8a06064103031e8181973ec0cb1f60654fb032e7981963cc0ca9e60668eb03327581983ac0cc9c60668db03089d79834ebcc1275e6053af3009d798a4cbcc4a65e62132f30e9979864cbcc2a65e6312af3149579894abcc6a45e62d22f31491799046bcc7a35e6391af31a8d799244bcc8a25e64112f31e89799642bccaa15e6510af32685799740bccb205e65502f32881799a3ebccc9f5e66cf2f3347979993cbcce1d5e66ceaf308a9718354b8c12a5c60552e300a9718552b8c2295c60d4ae304a5718152b8c0295c62542e310a1718750b8c3285c61542e3189d718b4eb8c5275c6253ae32099718f4cb8c7265c63532e3269571924ab8c8a55c6412ae31e95719348b8c9245c64522e32c8d719546b8ca235c64d1ae32e89719644b8cd215c6650ae33085719a40b8cca05c674fae33a79718056b4c2aa5a61152d306a9698254b4c0aa5a60152d30ea5698652b4c2a95a6114ad306a5698252b4c0a95a62d42d314a1698950b4c4285a61d42d30ca1698c4eb4c5a75a6293ad3249969914cb4c8265a63d32d3269569924ab4ca245a64922d32e8d699646b4caa35a6511ad33089699744b4cd215a6650ad33881699b40b4cd205a678fad308ad618356b0c12b586055ac300ad618954b0c42a5861d52c30ca9618554b0c22a586254ac310a5618752b0c329586154ac318a1618b50b0c5285862542c31e9d618e4eb0c6a7586313ac3269961924cb0c8a6586592ac32a9561944ab0c9a55865d22c32c91619548b0ca24586611ac32e8d619944b0cc225866d0ac33485619d40b0ce205866d02c33c7d618c54acc5aa5662952b312a9598854acc6295662d4ab314a5598952acc8285663d42b31ca1598d50acc628566493ab3229d59904eacc7a75665d32b32c9959954cacca265665d2ab32c9559954aaccc245665d22b3348d599946accc235666d12b33489599944accea1566710ab33685599d40acc8295463d4aa31ca5518d52a8c9285464542a320a1518f50a8caa7546513aa3269d51924ea8cc265465d32a32c9951994aa8cc255466922a33291519848a8cda3546691aa3328d519d44a8ce225466d12a33c85519f40a8cf205464d429324a1499150a4c828526593a932a9d49944ea4c9a75266132932e99499a4aa4cca5526612a933491499948a4ce235266d1a93348d499d44a4ce225267d0a933c85499f40a4cf205265d3a832c9d41954ea0cd265066532833895419b4aa0cd255067122833691419d46a0ce235067912833e85419c4c9ccda64e66932733a95399c4a9ccea44e67122733e8d399e469ccfa24e67912734085399f4a98cf254c67d22633c9131a04498d0234a6851253408929a04690d0a248639da0d76831da0b76829da0976821da0776851d21374849d21174841d20f74839d20d74865ca187285dca1672855ca1d70871c21b70869c2197087dba1e6e875ba1c6e87db21e6c875b2216a881aa2268885a2206888d9a226689592246488d9226628958a246289982256089182285e89d7a2b5c8a972295c8ad6a2a5a8a56a2b58815b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab1268c45a31068c3da30e68c599b1566c519b1964c61931962c6d831a60c757b1c5ec79731d5cc7173205ac7d6b1e5ac85632058c895b2156c89532154c954b2452c8d4b2750c9943264ece1dbbb67

private def chunk0_b121 : List Record := records 48 0x2b58815b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab1268c45a31068c3da30e68c599b1566c519b1964c61931962c6d831a60c757b1c5ec79731d5cc7173205ac7d6b1e5ac85632058c895b2156c89532154c954b2452c8d4b2750c9943264ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b121 : chunk0_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk0_b121 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b121 : accumulate 1223817078 4194304 chunk0_b121 0 = state0_b121 := by
  decide +kernel

private def chunk1_b121 : List Record := records 48 0x26e9093a422e9083a41ee9073a41ae90cb9430e50bb942ce50ab943ae10e38436e10d38432e10fb743cdd0eb7438dd0fb643cd90eb6442d51035444d110b4440d111b3444cd12b2448c911b244cc512b1448c5133044ac11230450bd13af456b9152e452b915ad454b514ad4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b121 : chunk1_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk1_b121 state0_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b121 : accumulate 1223817078 4194304 chunk1_b121 state0_b121 = state1_b121 := by
  decide +kernel

private def chunk2_b121 : List Record := records 48 0x790a933e81499e40a4cba7506593a832a9d419a4ca0cca6506712a833695419a4aa0ce245066d22833a8d419c46a0cf225067d0a833899399b4c9ccd264e6752a733895399d489cce244e67d1a733c8d399f449ccf224e6810a733e95319e4a98cfa44c6792263408931a04694d0a24a6811253408d21a14490c73b41aed063b416ed053b412ed043b40eed0a3a4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b121 : chunk2_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk2_b121 state1_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b121 : accumulate 1223817078 4194304 chunk2_b121 state1_b121 = state2_b121 := by
  decide +kernel

private def chunk3_b121 : List Record := records 48 0x1ca5518d52a8c9285464542a320a1518f50a8caa7546513aa3269d51924ea8cc265465d32a32c9951994aa8cc255466922a33291519848a8cda3546691aa3328d519d44a8ce225466d12a33c85519f40a8cf205464d429324a1499150a4c828526593a932a9d49944ea4c9a75266132932e99499a4aa4cca5526612a933491499948a4ce235266d1a93348d499d44a4ce225267d0a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b121 : chunk3_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk3_b121 state2_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b121 : accumulate 1223817078 4194304 chunk3_b121 state2_b121 = state3_b121 := by
  decide +kernel

private def chunk4_b121 : List Record := records 48 0x2e8d619944b0cc225866d0ac33485619d40b0ce205866d02c33c7d618c54acc5aa5662952b312a9598854acc6295662d4ab314a5598952acc8285663d42b31ca1598d50acc628566493ab3229d59904eacc7a75665d32b32c9959954cacca265665d2ab32c9559954aaccc245665d22b3348d599946accc235666d12b33489599944accea1566710ab33685599d40acc8295463d4aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b121 : chunk4_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk4_b121 state3_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b121 : accumulate 1223817078 4194304 chunk4_b121 state3_b121 = state4_b121 := by
  decide +kernel

private def chunk5_b121 : List Record := records 48 0x2e8d699646b4caa35a6511ad33089699744b4cd215a6650ad33881699b40b4cd205a678fad308ad618356b0c12b586055ac300ad618954b0c42a5861d52c30ca9618554b0c22a586254ac310a5618752b0c329586154ac318a1618b50b0c5285862542c31e9d618e4eb0c6a7586313ac3269961924cb0c8a6586592ac32a9561944ab0c9a55865d22c32c91619548b0ca24586611ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b121 : chunk5_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk5_b121 state4_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b121 : accumulate 1223817078 4194304 chunk5_b121 state4_b121 = state5_b121 := by
  decide +kernel

private def chunk6_b121 : List Record := records 48 0x1e95719348b8c9245c64522e32c8d719546b8ca235c64d1ae32e89719644b8cd215c6650ae33085719a40b8cca05c674fae33a79718056b4c2aa5a61152d306a9698254b4c0aa5a60152d30ea5698652b4c2a95a6114ad306a5698252b4c0a95a62d42d314a1698950b4c4285a61d42d30ca1698c4eb4c5a75a6293ad3249969914cb4c8265a63d32d3269569924ab4ca245a64922d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b121 : chunk6_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk6_b121 state5_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b121 : accumulate 1223817078 4194304 chunk6_b121 state5_b121 = state6_b121 := by
  decide +kernel

private def chunk7_b121 : List Record := records 48 0x1a8d799244bcc8a25e64112f31e89799642bccaa15e6510af32685799740bccb205e65502f32881799a3ebccc9f5e66cf2f3347979993cbcce1d5e66ceaf308a9718354b8c12a5c60552e300a9718552b8c2295c60d4ae304a5718152b8c0295c62542e310a1718750b8c3285c61542e3189d718b4eb8c5275c6253ae32099718f4cb8c7265c63532e3269571924ab8c8a55c6412ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b121 : chunk7_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk7_b121 state6_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b121 : accumulate 1223817078 4194304 chunk7_b121 state6_b121 = state7_b121 := by
  decide +kernel

private def chunk8_b121 : List Record := records 48 0x491818148c0c4a3606211b030e8d818646c0c2a36063113031289819042c0c7a1606390b031a85819240c0c8a06064103031e8181973ec0cb1f60654fb032e7981963cc0ca9e60668eb03327581983ac0cc9c60668db03089d79834ebcc1275e6053af3009d798a4cbcc4a65e62132f30e9979864cbcc2a65e6312af3149579894abcc6a45e62d22f31491799046bcc7a35e6391af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b121 : chunk8_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk8_b121 state7_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b121 : accumulate 1223817078 4194304 chunk8_b121 state7_b121 = state8_b121 := by
  decide +kernel

private def chunk9_b121 : List Record := records 48 0x247991973ac8cb1d64654eb233071919936c8cc1b646112b13069589824ac4c0a5626012b130891898348c4c1246260523130091898846c4c3a3626191b130a8d898446c4c5a26261d13131a85898c42c4c8206265cfb132c7d89953ec4ca1f6265cf3132a7989943cc4cc9d62660eb133471899938c4cc1c62664db13029981804cc0c125606012b030e91818648c0c2246060d2303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b121 : chunk9_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk9_b121 state8_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b121 : accumulate 1223817078 4194304 chunk9_b121 state8_b121 = state9_b121 := by
  decide +kernel

private def chunk10_b121 : List Record := records 48 0x167da18a3ed0c71e68634f3431879a18b3cd0c79d68638eb432471a19634d0c1a26660913330e85998542ccc520666250333227d998f3eccc71f66648f3332a7599933acccb9c66658e3332871999736cccb1b66654db333069999734cccc19666012b230a8d918146c8c0236462113230e89918644c8c2a2646310b231685918e40c8c6a0646310323287d91933ec8c91f6464cf323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b121 : chunk10_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk10_b121 state9_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b121 : accumulate 1223817078 4194304 chunk10_b121 state9_b121 = state10_b121 := by
  decide +kernel

private def chunk11_b121 : List Record := records 48 0x2459b98e2cdcc9156e640ab73027db1833ad8c51c6c61ce3630a71b18b36d8c51b6c624db631c69b18d34d8c59a6c628d3631a65b18f30d8c9976c648bb632259b1942ad8c9956c644ab632651b18042d4c2206a60903530281a98040d4c59f6a624f3532075a99038d4c79b6a654d3532669a99532d4ca196a64ccb532e61a99530d4c1a16861903430881a18340d0c0a068630fb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b121 : chunk11_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk11_b121 state10_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b121 : accumulate 1223817078 4194304 chunk11_b121 state10_b121 = state11_b121 := by
  decide +kernel

private def chunk12_b121 : List Record := records 48 0x3691f11750f488ac7648d23b222b9c92252e486346c47d6b6242b1b12756cc8289766104bb30221d98322e8c30e746086ba30c31d18814e8c11772614b3930a55c9822ae4c29472610a393144dc98626e4c592726288b931245c98e20e4c60e72600e3830469c18132e0c41870618c3831459c18d28e0c614706409b831c4dc19022e0c21d6e60ceb73106db98436dcc5196e630c373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b121 : chunk12_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk12_b121 state11_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b121 : accumulate 1223817078 4194304 chunk12_b121 state11_b121 = state12_b121 := by
  decide +kernel

private def chunk13_b121 : List Record := records 16 0x124d53a11e953b811e717b411e816341146d833128815b3130755b311e4d8b210aa56301368163012a9962e146993ae1245e190d450886278046cfc02

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b121 : chunk13_b121.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b121 : ℕ := eval% accumulate 1223817078 4194304 chunk13_b121 state12_b121

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b121 : accumulate 1223817078 4194304 chunk13_b121 state12_b121 = state13_b121 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b121 :
    records 640 input121 = chunk0_b121 ++ (chunk1_b121 ++ (chunk2_b121 ++ (chunk3_b121 ++ (chunk4_b121 ++ (chunk5_b121 ++ (chunk6_b121 ++ (chunk7_b121 ++ (chunk8_b121 ++ (chunk9_b121 ++ (chunk10_b121 ++ (chunk11_b121 ++ (chunk12_b121 ++ (chunk13_b121))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid121 : (records 640 input121).all (valid 7) = true := by
  rw [partition_b121]
  simp only [List.all_append, valid0_b121, valid1_b121, valid2_b121, valid3_b121, valid4_b121, valid5_b121, valid6_b121, valid7_b121, valid8_b121, valid9_b121, valid10_b121, valid11_b121, valid12_b121, valid13_b121, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b121 : state13_b121 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered121 :
    accumulate 1223817078 4194304 (records 640 input121) 0 = mask 4194304 := by
  calc
    accumulate 1223817078 4194304 (records 640 input121) 0 = state13_b121 := by
      rw [partition_b121, accumulate_append, edge0_b121, accumulate_append, edge1_b121, accumulate_append, edge2_b121, accumulate_append, edge3_b121, accumulate_append, edge4_b121, accumulate_append, edge5_b121, accumulate_append, edge6_b121, accumulate_append, edge7_b121, accumulate_append, edge8_b121, accumulate_append, edge9_b121, accumulate_append, edge10_b121, accumulate_append, edge11_b121, accumulate_append, edge12_b121, edge13_b121]
    _ = mask 4194304 := lastMask_b121

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage121 (q : ℕ) (lo : 1223817078 ≤ q) (hi : q < 1228011382) :
    Reach weight (range 132) 7 q :=
  certificate 1223817078 4194304 640 input121 witnessValid121 witnessCovered121 q lo hi

private def input122 : ℕ := 0x224ade095469db09e4295b08b32b9a89c3ea5a88e26c9a0883ac1a09632b5a0a04695a08e3cb9989d469598824cb5909148ad90884ebd80a24c9d80a04ca178a34a99789c4ead608631108721844411c121e9a0114490090277843d63b224c5c11960d8912d6a48183320829d98114ecc1077660493a30049d18022e8c38e7460c73a30c35d18718e8c0177260cb3931251c98828e4c5937261c9b931649c98c22e4c5117263883931841c98136e0c19970604cb831061c18730e0c59770628bb831c55c18c2ae0c714706408b830471b98836dcc31b6e624d3730e69b98e30dcc8976e640bb732059b98f2cdcc9156e6489b73067db1823ed8c21e6c60cf3630079b1883ad8c31d6c614eb631671b18a38d8c31c6c62cdb63126db18d34d8c61a6c634cb631865b19130d8c9176c64cb3632459b1942ad8c9946c6050b530085a98540d4c2206a6010353187da98b3ed4c51f6a624fb532275a98f3ad4c99b6a644db532c69a99434d4cb996a658cb532a65a99730d4cb186a654c3530685a18042d0c0a068638fb43187da18b3ed0c71e68634f3431879a1923ad0c89d6863ceb432671a19238d0c89c68650db432869a19732d0cb196860913330289998044ccc4a16661d0b33108199913eccc81f6663cfb332479998f3ccccb1d66650eb332675999638ccca9c66650e3332e6d999636ccca9b66660d3330095918348c8c1246460523230091918646c8c2236460d1b23028d918944c8c4226461d13230c89918544c8c5a16463d03231c8191953ec8ca1f6464cfb23247d91963cc8ca9e64650f323267991983ac8cb9d64660e323346d919836c8cc9a6460133130a9589844ac4c1a5626092b130295898648c4c1a46260923130291898048c4c4a3626211b130e8d898c44c4c5a26262913131289898e42c4c9206264503132e7d89963ec4ca9f62650fb132e7989983ac4cd1c62664db13069981814cc0c026606192b030a9581824ac0c4246061d23030c91818348c0c124606291b03108d818746c0c3236062d13031489819142c0c821606390b031a85819340c0c9206064503032081818f40c0cb9f60658fb032a7d81973cc0cc9d60660eb033671819938c0c0285e6153af3089d79834ebcc1275e6053af31699798a4cbcc4a65e6312af31695798a4abcc6a45e63122f31691798a48bcc8235e63d1af31a8d799244bcc8a25e64112f31e89799642bccaa15e6510af32685799740bccb205e65502f3347d79993ebccd9e5e668f2f33279799c3abcc02b5c61552e308a9718354b8c12a5c60552e300a9718652b8c2a95c6114ae306a5718252b8c0a95c6014ae314a1718950b8c4285c61d42e30ca1718550b8c6275c62d3ae3149d71894eb8c8a65c64132e31e99718e4cb8c6a65c64d2ae3249571914ab8ca245c64d22e32491719746b8cb235c6551ae3288d719744b8cb225c6690ae33285719842b8cda05c66902e33281719e3eb8ce9f5c6055ad300ad698654b4c2aa5a61152d306a9698254b4c0aa5a6214ad30ea5698652b4c2295a60d4ad302a5698b50b4c5285a62542d310a1698750b4c7275a6353ad3189d698b4eb4c9265a64532d32099698f4cb4ca255a64d2ad3249569914ab4caa45a65122d32691699248b4cba35a6591ad32a8d699446b4cc225a65d12d33485699942b4ce205a66902d33c7d698456b0c1ab586095ac302ad618056b0c4aa5862152c30ea9618654b0c2aa586294ac312a5618852b0c3a9586194ac318a1618b50b0c528586413ac31e9d618e4eb0c6a75864d32c3249961914cb0cba5586592ac32a9561944ab0cba45865922c32a91619448b0cc235865d1ac33489619944b0cc22586710ac33685619a42b0cea05867102c33681619e3eb0c62a5662d52b314a9598954acc6a9566314ab316a5598a52acc8285663d42b31ca1598d50acc9a7566493ab3229d59904eacc7a75665d32b32c9959954cacca26566612ab32e95599848accba4566691ab3328d599846accda25666912b33289599d42acce215667902b33a81599052a8c7a9546394aa31aa5519350a8c9285464542a320a1518f50a8cb27546553aa3289d51934ea8cc265465d32a3349551994aa8cc255466922a33291519c46a8cda3546691aa33a89519c44a8cda25467d0aa33c85519f40a8cf205464d429324a1499150a4cba7526593a932a9d49944ea4c9a7526613293349549994aa4cda45266922933291499c46a4cda35267512933889499f42a4cf215267d0293309d41974ea0cb275066932833299419c4aa0cda55067122833691419d46a0cfa25067912833899399b4c9ccea54e6712a733a91399f469ccf234e67d12733c8939a0429ccfa54c6792a633e91319e4898d0224c6811a53428929a04494d0a3486811a434289218678839da0d76831da0b76829da0976821da0776855d2147484dd21274845d2107483dd21a72865ca187285dca1672875c21c7086dc21a70865c21f6e879ba1d6e871ba1f6c879b2216a881aa2268885a220688919a23668899a266489592246488d9226628958a246289982256089182285e89d7a2b5c8a972295c8b16a2b5a8a96a295a8ad62066cc15b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab1268c45a31068c3da31766c599b1566c519b1964c61931b60c69831e5ec757b1c5ec7d731e5cc7573205ac7d6b1e5ac85632058c895b2156c89532154c954b2452c8d4b2750c9943264ece1dbbb67

private def chunk0_b122 : List Record := records 48 0x66cc15b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab1268c45a31068c3da31766c599b1566c519b1964c61931b60c69831e5ec757b1c5ec7d731e5cc7573205ac7d6b1e5ac85632058c895b2156c89532154c954b2452c8d4b2750c9943264ece1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b122 : chunk0_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk0_b122 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b122 : accumulate 1228011382 4194304 chunk0_b122 0 = state0_b122 := by
  decide +kernel

private def chunk1_b122 : List Record := records 48 0x24e908ba420e907ba434e50cb9430e50bb942ce50eb8438e10db8434e10cb843edd0f3743add0e3743ed90f36442d51035444d110b4440d11233446cd113344cc912b2448c911b244cc512b1448c5133044ac11230450bd13af456b9152e452b9162d456b5152d452b515ac4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b122 : chunk1_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk1_b122 state0_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b122 : accumulate 1228011382 4194304 chunk1_b122 state0_b122 = state1_b122 := by
  decide +kernel

private def chunk2_b122 : List Record := records 48 0x3e85499e42a4cfa0526613a832e9d41964ea0cd265066532833895419b4aa0ce245066d22833a8d419f44a0cf225067132733699399d4a9cce254e67522733e8d399e469ccfa24e67912734085399f4a98cf254c67d22633c9131a04498d0234a6851253408929a14690d0234868512430cf1073b41aed063b416ed053b412ed043b40eed0aba428e909ba4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b122 : chunk2_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk2_b122 state1_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b122 : accumulate 1228011382 4194304 chunk2_b122 state1_b122 = state2_b122 := by
  decide +kernel

private def chunk3_b122 : List Record := records 48 0x20a5518f52a8c729546354aa326a1519250a8c8a85464142a31ea151964ea8caa7546513aa3269d51984ca8cba6546692aa3329551984aa8cd245466522a3388d519b46a8cd235467512a33889519b44a8cfa1546790aa33e81519e40a8c9a852649429322a149974ea4cb27526553a93289d49934ea4cc26526692a933295499b48a4cd24526652293388d499b46a4cea2526711293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b122 : chunk3_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk3_b122 state2_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b122 : accumulate 1228011382 4194304 chunk3_b122 state2_b122 = state3_b122 := by
  decide +kernel

private def chunk4_b122 : List Record := records 48 0x2891619846b0cba35866912c33289619844b0ce215866d0ac33485619d40b0ce205866d02c33c7d618c54acc5aa5662952b312a9598d52acc6295662d4ab314a5599050acc7a85663942b31aa159934eacc927566453ab3209d598f4eaccba65665932b32a9959944caccc255665d2ab33091599748accd23566651ab3308d599b44accd225666512b33a85599c42accf205667502b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b122 : chunk4_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk4_b122 state3_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b122 : accumulate 1228011382 4194304 chunk4_b122 state3_b122 = state4_b122 := by
  decide +kernel

private def chunk5_b122 : List Record := records 48 0x2295699548b4ca245a64d22d32491699746b4cb235a6551ad3288d699844b4cba25a6690ad33285699c40b4cd205a678fad308ad618356b0c12b586055ac300ad618954b0c42a5861d52c30ca9618554b0c529586254ac310a5618752b0c3295863142c316a1618a50b0c8275863d3ac31c9d618d4eb0c9a65864932c3229961974ab0cb25586552ac32895619748b0cb245865522c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b122 : chunk5_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk5_b122 state4_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b122 : accumulate 1228011382 4194304 chunk5_b122 state4_b122 = state5_b122 := by
  decide +kernel

private def chunk6_b122 : List Record := records 48 0x2295719448b8c9a45c64922e32e8d719646b8caa35c6511ae32e89719644b8cd215c6650ae33085719b40b8cd205c66502e33c7d719d3eb8c0ab5a6015ad30ca9698554b4c22a5a60d52d304a9698154b4c4295a61d4ad30ca5698452b4c1a95a6054ad316a1698a50b4c4a85a62142d30ea1698e4eb4c6a75a6313ad3169d69924cb4c8a65a64132d31e9969944ab4c9a55a6492ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b122 : chunk6_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk6_b122 state5_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b122 : accumulate 1228011382 4194304 chunk6_b122 state5_b122 = state6_b122 := by
  decide +kernel

private def chunk7_b122 : List Record := records 48 0x2489799144bcc8225e63d12f32c85799542bcca215e64d0af32e81799640bccaa05e668faf3327d799b3cbccd1e5e664f2f33875798056b8c2aa5c61152e306a9718254b8c0aa5c60152e30ca5718552b8c2295c60d4ae304a5718152b8c0295c62942e312a1718850b8c3a85c61942e30aa1718c4eb8c5a75c6293ae3129d71914cb8c8265c63d32e31c99718d4cb8c9a55c6492ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b122 : chunk7_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk7_b122 state6_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b122 : accumulate 1228011382 4194304 chunk7_b122 state6_b122 = state7_b122 := by
  decide +kernel

private def chunk8_b122 : List Record := records 48 0x495818848c0c3a46061923030691818248c0c523606211b030e8d818646c0c5a26062913032285819042c0c721606350b032681819240c0c8a06064103031e8181973ec0cb1f60654fb032e7981993ac0cc1d6066ce3033271818050bcc2a75e6113af3069d79824ebcc0a75e62d32f3149979894cbcc6255e62d2af31495798d48bcc6245e62d22f31491799046bcc7a35e6351af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b122 : chunk8_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk8_b122 state7_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b122 : accumulate 1228011382 4194304 chunk8_b122 state7_b122 = state8_b122 := by
  decide +kernel

private def chunk9_b122 : List Record := records 48 0x2a7d91943ec8c99f64648fb232c7991953cc8ca1e6464cf323307591973ac8cc1c64668db23306d919934c8c026626152b13089589834ac4c125626052b130c91898348c4c1246260523130091898946c4c4236261d1b131889898b44c4c5226262513131c85899240c4c8a06265cfb132c7d89953ec4ca1f6265cf3133075899a38c4cc9b6260d3303029981804cc0c325606152b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b122 : chunk9_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk9_b122 state8_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b122 : accumulate 1228011382 4194304 chunk9_b122 state8_b122 = state9_b122 := by
  decide +kernel

private def chunk10_b122 : List Record := records 48 0x2475a1913ad0c79d6864ce3432471a19138d0ca1b68650d3432e65a19632d0c1226660513330089998942ccc3a1666210333227d99903eccc79f66648f3331e7999963accca1d6664ceb332c71999538ccca1c6665cdb332c6d999536cccc1a666012b230691918248c8c0a46460123230c8d918446c8c1a3646051b231289918844c8c3a26461913230a89918b42c8c7a0646390323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b122 : chunk10_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk10_b122 state9_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b122 : accumulate 1228011382 4194304 chunk10_b122 state9_b122 = state10_b122 := by
  decide +kernel

private def chunk11_b122 : List Record := records 48 0x1075b1863ad8c29d6c62ce3631471b18638d8c59b6c624db631a69b18c34d8c6996c630cb632261b1922ed8c9966c648b3632855b19328d8c0a16a6010b530a81a98440d4c0206a630fb53167da98a3ed4c49f6a644eb531e75a99336d4c89b6a658d3532869a99732d4cb196a654cb532e61a99630d4ca986a60d0b430085a18140d0c71f68630fb43167da18e3cd0c69e68630f343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b122 : chunk11_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk11_b122 state10_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b122 : accumulate 1228011382 4194304 chunk11_b122 state10_b122 = state11_b122 := by
  decide +kernel

private def chunk12_b122 : List Record := records 48 0x229d9820eecc0927460093a30045d1871ce8c18e746186ba30e31d1802ee4c19672624a3931051c98b26e4c3937262c93931845c98a22e4c710726308393026dc18332e0c09970620c3830e61c18b2ee0c51770638ab831855c18e28e0c81170608e373106db98636dcc49a6e61cd3731c61b9912edcc8176e640b3731e59b9922adcc9136e60cfb63047db1843cd8c19e6c600f363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b122 : chunk12_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk12_b122 state11_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b122 : accumulate 1228011382 4194304 chunk12_b122 state11_b122 = state12_b122 := by
  decide +kernel

private def chunk13_b122 : List Record := records 30 0x4495bc12a8d3b613c852b6116657351387d4b511c4d9341107583412c656b41408d2b411c7973313a8d2b3104996b2122915b21109d7b0144993b01409942f1469532f1389d5ac10c62210e430888238243d3402289201204ef087ac764498b8232c1b1225ad490306641053b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b122 : chunk13_b122.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b122 : ℕ := eval% accumulate 1228011382 4194304 chunk13_b122 state12_b122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b122 : accumulate 1228011382 4194304 chunk13_b122 state12_b122 = state13_b122 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b122 :
    records 654 input122 = chunk0_b122 ++ (chunk1_b122 ++ (chunk2_b122 ++ (chunk3_b122 ++ (chunk4_b122 ++ (chunk5_b122 ++ (chunk6_b122 ++ (chunk7_b122 ++ (chunk8_b122 ++ (chunk9_b122 ++ (chunk10_b122 ++ (chunk11_b122 ++ (chunk12_b122 ++ (chunk13_b122))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid122 : (records 654 input122).all (valid 7) = true := by
  rw [partition_b122]
  simp only [List.all_append, valid0_b122, valid1_b122, valid2_b122, valid3_b122, valid4_b122, valid5_b122, valid6_b122, valid7_b122, valid8_b122, valid9_b122, valid10_b122, valid11_b122, valid12_b122, valid13_b122, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b122 : state13_b122 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered122 :
    accumulate 1228011382 4194304 (records 654 input122) 0 = mask 4194304 := by
  calc
    accumulate 1228011382 4194304 (records 654 input122) 0 = state13_b122 := by
      rw [partition_b122, accumulate_append, edge0_b122, accumulate_append, edge1_b122, accumulate_append, edge2_b122, accumulate_append, edge3_b122, accumulate_append, edge4_b122, accumulate_append, edge5_b122, accumulate_append, edge6_b122, accumulate_append, edge7_b122, accumulate_append, edge8_b122, accumulate_append, edge9_b122, accumulate_append, edge10_b122, accumulate_append, edge11_b122, accumulate_append, edge12_b122, edge13_b122]
    _ = mask 4194304 := lastMask_b122

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage122 (q : ℕ) (lo : 1228011382 ≤ q) (hi : q < 1232205686) :
    Reach weight (range 132) 7 q :=
  certificate 1228011382 4194304 654 input122 witnessValid122 witnessCovered122 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1215428470≤q) (hi : q<1232205686) :
    Reach weight (range 132) 7 q := by
  by_cases t119 : q<1219622774
  · exact coverage119 q (by omega) t119
  by_cases t120 : q<1223817078
  · exact coverage120 q (by omega) t120
  by_cases t121 : q<1228011382
  · exact coverage121 q (by omega) t121
  exact coverage122 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
