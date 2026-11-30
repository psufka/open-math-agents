import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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

private def caps8 : List (List (Option ℕ)) := [[none,(some 153126791),none,none,none,none,none],[none,(some 153123905),(some 153126852),none,none,none,none],[none,(some 153120176),(some 153124024),(some 153126971),none,none,none],[none,(some 153112715),(some 153120524),(some 153124372),(some 153127319),none,none],[none,(some 153101484),(some 153113258),(some 153121067),(some 153124915),(some 153127862),none],[none,(some 153088405),(some 153102650),(some 153114424),(some 153122233),(some 153126081),(some 153129028)],[none,(some 153071020),(some 153091352),(some 153105597),(some 153117371),(some 153125180),(some 153129028)],[none,(some 153041991),(some 153074868),(some 153095200),(some 153109445),(some 153121219),(some 153129028)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 152999311),(some 153049800),(some 153082677),(some 153103009),(some 153117254),(some 153129028)],[none,(some 152953394),(some 153011085),(some 153061574),(some 153094451),(some 153114783),(some 153129028)],[none,(some 152883676),(some 152967639),(some 153025330),(some 153075819),(some 153108696),(some 153129028)],[none,(some 152798126),(some 152904008),(some 152987971),(some 153045662),(some 153096151),(some 153129028)],[none,(some 152712677),(some 152831003),(some 152936885),(some 153020848),(some 153078539),(some 153129028)],[none,(some 152600874),(some 152763166),(some 152881492),(some 152987374),(some 153071337),(some 153129028)],[none,(some 152460822),(some 152658565),(some 152820857),(some 152939183),(some 153045065),(some 153129028)],[none,(some 152283359),(some 152544785),(some 152742528),(some 152904820),(some 153023146),(some 153129028)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 152020369),(some 152389241),(some 152650667),(some 152848410),(some 153010702),(some 153129028)],[none,(some 151705110),(some 152138695),(some 152507567),(some 152768993),(some 152966736),(some 153129028)],[none,(some 151398440),(some 151867402),(some 152300987),(some 152669859),(some 152931285),(some 153129028)],[none,(some 151050018),(some 151596183),(some 152065145),(some 152498730),(some 152867602),(some 153129028)],[none,(some 150723285),(some 151311444),(some 151857609),(some 152326571),(some 152760156),(some 153129028)],[none,(some 150412793),(some 151092157),(some 151680316),(some 152226481),(some 152695443),(some 153129028)],[none,(some 149762442),(some 150846378),(some 151525742),(some 152113901),(some 152660066),(some 153129028)],[none,(some 149004321),(some 150231404),(some 151315340),(some 151994704),(some 152582863),(some 153129028)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 148082672),(some 149550486),(some 150777569),(some 151861505),(some 152540869),(some 153129028)],[none,(some 147115410),(some 148670831),(some 150138645),(some 151365728),(some 152449664),(some 153129028)],[none,(some 145741089),(some 147794774),(some 149350195),(some 150818009),(some 152045092),(some 153129028)],[none,(some 144658835),(some 146825025),(some 148878710),(some 150434131),(some 151901945),(some 153129028)],[none,(some 143354363),(some 145885918),(some 148052108),(some 150105793),(some 151661214),(some 153129028)],[none,(some 141880878),(some 144822177),(some 147353732),(some 149519922),(some 151573607),(some 153129028)],[none,(some 140195481),(some 143436299),(some 146377598),(some 148909153),(some 151075343),(some 153129028)],[none,(some 138516895),(some 142249166),(some 145489984),(some 148431283),(some 150962838),(some 153129028)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 136405478),(some 140683085),(some 144415356),(some 147656174),(some 150597473),(some 153129028)],[none,(some 134465020),(some 138937033),(some 143214640),(some 146946911),(some 150187729),(some 153129028)],[none,(some 131861055),(some 137406319),(some 141878332),(some 146155939),(some 149888210),(some 153129028)],[none,(some 129320673),(some 135101873),(some 140647137),(some 145119150),(some 149396757),(some 153129028)],[none,(some 126777367),(some 133052944),(some 138834144),(some 144379408),(some 148851421),(some 153129028)],[none,(some 124520644),(some 131054974),(some 137330551),(some 143111751),(some 148657015),(some 153129028)],[none,(some 120733826),(some 128992657),(some 135526987),(some 141802564),(some 147583764),(some 153129028)],[none,(some 115975034),(some 126279090),(some 134537921),(some 141072251),(some 147347828),(some 153129028)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 110692743),(some 121756234),(some 132060290),(some 140319121),(some 146853451),(some 153129028)],[none,(some 105509743),(some 116968320),(some 128031811),(some 138335867),(some 146594698),(some 153129028)],[none,(some 99763675),(some 112044073),(some 123502650),(some 134566141),(some 144870197),(some 153129028)],[none,(some 94427470),(some 108022506),(some 120302904),(some 131761481),(some 142824972),(some 153129028)],[none,(some 90675682),(some 104731526),(some 118326562),(some 130606960),(some 142065537),(some 153129028)],[none,(some 85201148),(some 101739173),(some 115795017),(some 129390053),(some 141670451),(some 153129028)],[none,(some 78482765),(some 96659725),(some 113197750),(some 127253594),(some 140848630),(some 153129028)],[none,(some 70828369),(some 90763163),(some 108940123),(some 125478148),(some 139533992),(some 153129028)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 62606262),(some 84423405),(some 104358199),(some 122535159),(some 139073184),(some 153129028)],[none,(some 54188854),(some 76662106),(some 98479249),(some 118414043),(some 136591003),(some 153129028)],[none,(some 46196298),(some 70726879),(some 93200131),(some 115017274),(some 134952068),(some 153129028)],[none,(some 38394760),(some 64373258),(some 88903839),(some 111377091),(some 133194234),(some 153129028)],[none,(some 31603521),(some 58329554),(some 84308052),(some 108838633),(some 131311885),(some 153129028)],[none,(some 22712119),(some 53420664),(some 80146697),(some 106125195),(some 130655776),(some 153129028)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 8173396),(some 45185371),(some 75893916),(some 102619949),(some 128598447),(some 153129028)],[none,none,(some 32703977),(some 69715952),(some 100424497),(some 127150530),(some 153129028)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 19703509),(some 58682475),(some 95694450),(some 126402995),(some 153129028)],[none,none,(some 6438188),(some 46429542),(some 85408508),(some 122420483),(some 153129028)],[none,none,none,(some 37146733),(some 77138087),(some 116117053),(some 153129028)],[none,none,none,(some 32083545),(some 74158708),(some 114150062),(some 153129028)],[none,none,none,(some 21047458),(some 71062511),(some 113137674),(some 153129028)],[none,none,none,(some 1685581),(some 61038812),(some 111053865),(some 153129028)],[none,none,none,none,(some 43760744),(some 103113975),(some 153129028)],[none,none,none,none,(some 31809958),(some 93775797),(some 153129028)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 4834491),(some 66649006),(some 127058703)],[none,none,none,none,(some 546676),(some 65244188),(some 127058703)],[none,none,none,none,none,(some 62361191),(some 127058703)],[none,none,none,none,none,(some 57849069),(some 127058703)],[none,none,none,none,none,(some 51470675),(some 127058703)],[none,none,none,none,none,(some 41287661),(some 127058703)]]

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
private def input0 : ℕ := 0x2291ab10a4502b11c4cf2a12a58f2910a552a8110611a81125d22611c4d226104792251167d790116a8c0885461042930a314185209cc28d4e600b263045131862698c2934c61c8a631241318a1e98c0184a614ba530259298a2494c6114a6288a531a3d298d1c94c01848610ba43065d21842a90c4144862c9a43104d218b2290c690486387a4302651984308cc49746620ba33125919882c8cc41546630a2331651198f208cc71046600da230a6911843488c29944608ca23026511883088c31844628ba231859118c2a88c59544634a2231a4d11902288c19d42608ea13007509843884c01c4261cda13086d09823684c49a42620d2131065098f2e84c71742638b2131a59098e2a84c8944260cea03027501803a80c41c40618e2030a7101863680c49a4063cba03265901922c80c8964064caa032251018d3a7cc61d3e62ce9f31a70f98c387cc71b3e634d9f31e68f993327cc7993e64cc1f3285cf98e3a78c61d3c62ce9e31c70f18d3878c61c3c640d9e31e6cf1903478c9993c648c9e32c5cf1952e78c99c3a648e1d32270e9903874c79c3a648d9d3226ce9963474ca9a3a650d1d32668e9943274ca9b3864cd9c32a68e1943470cb1938660d1b32e64d9983268c42c40eb1032c40ab1022c406b1012c402b1002c418ad05ab414ad04ab410ad03ab40cad02ab408ad01ab404ad072a41aa9062a416a9052a412a9042a40ea9082941ea5072941aa50629416a50529412a50928422a1082841ea1072841aa1062842a9d0a274269d09274229d082741e9d0c2642e990b2642a990a26426990ca5430950ba542c950aa5434910ca4430910ba442c910da34348d0ca34308d0ea2438890da2434890ca243c850ea1438850da143e810f2043a811628550c11430350c09430150c0143064ec153b044ec0d3b024ec053b004ec2133074cc1933054cc1133034cc2d2b0a4ac252b084ac1d2b064ac35230c48c2d230a48c25230e46c351b0c46c2d1b0a46c251b1144c41130f44c39130d44c490b1142c410b0f42c55031440c4d031240c58fb153ec50fb173cc58f3153cc5ceb163ac64e31838c5ce31936c60db2b754ea5d43a77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid0 : (records 293 input0).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered0 :
    accumulate 716306294 4194304 (records 293 input0) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage0 (q : ℕ) (lo : 716306294 ≤ q) (hi : q < 720500598) :
    Reach weight (range 132) 7 q :=
  certificate 716306294 4194304 293 input0 witnessValid0 witnessCovered0 q lo hi

private def input1 : ℕ := 0x41848a04619489847a042944c1e40884b9c5846902a22899491f40a48082586003ab3062d518114a8c18a526185283044939831e9cc58c4e604ba63005d31832c98c0964c600b263104931872498c2924c6288263105929862a94c7104a6347a53046121842c90c41548614aa430c51218a2690c69048608d23304651980328cc3184660cc233125d19882e8cc5964662caa331455198a288cc8114660cda23026d11823488c39944614ca23046511813288c4984461cc2231c59118e2888c6144463c9a231a4d11912488c19d42610e213106d09853684c21b42624d213106909873484c5984263cba131c5909922a84c9944263ca213244d09803c80c39d40618ea03067501823a80c49c40620e2030a71018b3680c51b40624da030e6d018c3280c69840648ba03225d01902e80c79740644b203205901922880c51e3e624f1f30e78f9863c7cc69d3e630e9f31474f98f387cc71c3e634e1f31870f990367cc71b3e634d9f32068f996307cca983e654b9f31a74f18e3878c69c3c644d9e3206cf18f3678c71b3c640d1e32664f1923278ca183c644e1d3266ce9923674cb9a3a654d1d32a64e9943274cb1b38654d9c3266ce1973470cb1a38660d1b32e68d998326cc32d412b1042c40eb1032c40ab1022c406b1012c402b1002c418ad05ab414ad04ab410ad03ab40cad02ab408ad072a41aa9062a416a9052a412a9042a420a507a941ca506a9418a505a9414a504a9426a10928422a1082841ea1072841aa1062842c9d0aa74289d09a74249d08a74209d07a7430990ba642c990aa64289909a6434950ca5430950ba542c950aa5434910ca4430910ba44388d0da34348d0ca34308d0ea2438890da2434890ca243e850f2143a850e21436850fa043c810ea0458a15430450c0d430250c05430050c193b054ec113b034ec093b014ec013b084cc1d33064cc1533044cc0d330b4ac292b094ac212b074ac35230c48c2d230a48c25230f46c391b0d46c311b0b46c45131044c3d130e44c35131242c450b1042c55031440c4d03173ec58fb153ec50fb173cc58f3153cc5ceb163ac64e31838c64db2b754ea5d43a77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid1 : (records 292 input1).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered1 :
    accumulate 720500598 4194304 (records 292 input1) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage1 (q : ℕ) (lo : 720500598 ≤ q) (hi : q < 724694902) :
    Reach weight (range 132) 7 q :=
  certificate 720500598 4194304 292 input1 witnessValid1 witnessCovered1 q lo hi

private def input2 : ℕ := 0x21040b4409244ac450e4ca0461e3e98419f44944a9b4294489c5c450cae2041d598118a8c30a5460c4aa30c1d518510a4c20c506088a730a3d39821e9cc28e4e6206a73103139802c98c3124c6208a63124131892894c2944a6289a531c3d298d1c94c39748618b2430a5921892890c41448618a2431a452183328cc01946618c2330861198c2a8cc51546624aa331e49198d228cc31a44608d223026911873288c31944628c223126111873088c31844638b2231859118f2688c693446408a23087509843884c19c42624d213106909873484c49942634c213225d09922c84c8954263caa13265109922884c89442640a2131e5109922684c01f40608f2030e7501863a80c29d4060cea03047501893880c51b40620da031469018c3280c79840638c203265d01912e80c81740648b203225901932a80c59e3e61cf1f30c78f98e3a7cc69d3e630e9f32070f98e387cc69c3e63cd9f31c6cf98d367cc99a3e640d1f32664f996307ccb173e654b9f31a74f1903878c79c3c638e1e31a70f1923678c89b3c640d9e31e6cf1933478cb983c650c1e32870e9933874c89c3a654d9d3246ce9963474ca9a3a650d1d32e64e9953274cb9b38658d9c32a6ce1973470cc193865cc9c32e68d9875a8196a055a8116a035a8096a015a8016a0958821620758819620558811620358809620158801620c5682d5a0a568255a085681d5a06568155a105483d520e54835520c5482d520a548255211528414a0f528394a0d528314a0b528294a1350849421150841420f50839420d508593a154e8513a134e8493a114e8413a0f4e86132174c85932154c851321a4a8652a184a85d2a1a488652218488711a1b468691a19468611a1d44871121b4486912194487d0a1e428750a1c4287d021e40875022d558a19430550c11430350c09430150c0143064ec153b044ec0d3b024ec053b084cc1d33064cc1533044cc312b0b4ac292b094ac212b074ac39230d48c31230b48c29231046c3d1b0e46c351b0c46c2d1b1144c41130f44c39131242c450b1640c55031440c4d03173ec58fb153ec5cf3163cc54f3183ac5ceb1938c60e32b754ea5d43a77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid2 : (records 293 input2).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered2 :
    accumulate 724694902 4194304 (records 293 input2) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage2 (q : ℕ) (lo : 724694902 ≤ q) (hi : q < 728889206) :
    Reach weight (range 132) 7 q :=
  certificate 724694902 4194304 293 input2 witnessValid2 witnessCovered2 q lo hi

private def input3 : ℕ := 0x3cc20502390ae2209951020eacc28952618628306493988209cc3904e61c7273025131872498c4954a61caa53144d298d1e94c11848610ba430c5521882890c5134863892431649218f2090c09a46604ca33105d198c2a8cc51546634a233184d198f208cc21b4460cda23026d11873488c41944618ca230a65118b3088c39844634ba231859118f2888c8134463c9a232249118f2488c81144604ea13126d09883684c29b42628d2131069098a3284c8974263cba131c5d09922c84c8964263cb213245509912884c11e40620ea030875018a3880c51b40638d2031a69018e3280c71840634c203245d01922c80ca1540638e9f31874f990387cc79c3e634e1f3246cf991367cc81b3e63cd9f32268f997307cca983e630e9e32270f1903878c79c3c638e1e3246cf1903678c79b3c648d1e32a64f1933278cb983c658c1e32870e9933874c91c3a658d9d32e68e9963474ca1a3a65cc9d32e6ce1953670ca1b38660d1c33064e1865c8216a075a8196a055a8116a035a8096a015a8016a0a5882562085881d62065881562045880d6202588056200588355a0c5682d5a0a568255a085681d5a06568155a105483d520e54835520c5482d520a548454a105283d4a0e528354a0c5282d4a0a5284d42125084542105083d420e5083542174e8593a154e8513a134e8493a114e8413a184c85d32164c85532144c8692a194a8612a174a86d221a488652218488711a1b468691a1946875121c4486d121a4487d0a1e428750a1c4287d021e408b55628650c15430450c0d430250c05430050c1d3b064ec153b044ec0d3b024ec2533084cc1d33064cc1533044cc312b0b4ac292b094ac212b074ac3d230e48c35230c48c2d231046c3d1b0e46c351b0c46c45131044c3d130e44c4d0b1242c450b1640c55031440c4d03173ec58fb153ec5cf3163cc54f3193ac60eb173ac64e31838c68db2c756ea9d4ba87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid3 : (records 267 input3).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered3 :
    accumulate 728889206 4194304 (records 267 input3) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage3 (q : ℕ) (lo : 728889206 ≤ q) (hi : q < 733083510) :
    Reach weight (range 132) 7 q :=
  certificate 728889206 4194304 267 input3 witnessValid3 witnessCovered3 q lo hi

private def input4 : ℕ := 0xc48eae124591a71285cfa71346cf2413269691744a881845861042b3042d518214a8c388546285a83024539881a9cc38d4e604b263104d31862698c58f4c600ca53125929882a94c3954a608ca430a5d21882a90c613486348a431845218f2090c70f4860cd23302691982328cc09946614c2331a5119853688c21b44618d2230a6911853288c59844628c223126111902a88c814446409a230c7109893684c41b42624d2131a61098c3084c91742644ba13245909912c84c91542640aa13225109833e80c01f40610f203027901803c80c41c4061ce203186d018b3680c71a40638c203245d01912e80c9964064caa031678f9883c7cc69d3e630e9f32270f990387cc79c3e64cd1f32268f995327cca193e64cc9f32a60f994307cc79d3c638e9e31e70f1933678c91b3c63cd9e32868f1923478c9993c650c1e32670e9963674cc193a658d9c32a6ce1983470cb9a38660c9c33068d998326cc3ae40cb902ae408b901ae404b900ae400b904ad410b503ad40cb502ad408b501ad404b500ad400b505ac414b104ac410b103ac40cb102ac408b101ac404b100ac41cad06ab418ad05ab414ad04ab410ad03ab40cad08aa420a907aa41ca906aa418a905aa414a90929422a5082941ea5072941aa50629416a50a28426a10928422a1082841ea1072842e9d0b2742a9d0a274269d09274229d0ca6430990ba642c990aa6428990d25432950c25436910d24432910c2443a8d0e234368d0d234328d0ea2438890da243e850f2143a850fa043c81172ad558a19430550c11430350c09430150c213b074ec193b054ec113b034ec2933094cc2133074cc1933054cc352b0c4ac2d2b0a4ac252b084ac41230f48c39230d48c31230b48c451b1046c3d1b0e46c351b0c46c49131144c41130f44c39131442c4d0b1242c59031540c51031340c5cfb163ec54fb173cc58f3193ac60eb173ac64e31838c68db2c756ea9d4ba87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid4 : (records 271 input4).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered4 :
    accumulate 733083510 4194304 (records 271 input4) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage4 (q : ℕ) (lo : 733083510 ≤ q) (hi : q < 737277814) :
    Reach weight (range 132) 7 q :=
  certificate 733083510 4194304 271 input4 witnessValid4 witnessCovered4 q lo hi

private def input5 : ℕ := 0x81e45989026815891308d38893e8d209044b089235646d0aa23c8d310206b0c210506088283103941891aa0c40c5061c628312294184249cc4904e6306a73005d31852c98c2944c6249a63144931882498c4914c620ba530c5d29892c94c5154a618aa531c49298b2494c7114a608ca430a6121892e90c4174861cba43165521892a90c7914863c8243026d1983348cc11a46608ca33185d198c2c8cc69546630aa331a4d1991248cc79146604ea23067111813888c29b44610da23066d11873488c51944620ca231461118d2c88c695446489a23224d11902688c01e42624e213126d09873684c71842640ba131e5d09902c84c91542610fa03087901833c80c49d4061cea03147101893880c71a4063cca032461018f3080ca174064cba03245d01952c80ca1540630f1f31678f98a3c7cc49e3e640e9f31e74f98e3a7cc69d3e648e1f31e70f992367ccb193e654c9f32664f995307cca183e638e9e31a74f1923878c89c3c640e1e3266cf1923678cb983c650e1d32670e9963674ca1b3a660d1d32e68e9983274cb9b38660c9c33268d9885c81d72065c81572045c80d72025c80572005c8256a085a81d6a065a8156a045a80d6a025a8056a005a82d620a5882562085881d62065881562045880d620258805620e568355a0c5682d5a0a568255a085681d5a125484552105483d520e54835520c5482d5212528454a105283d4a0e528354a0c5285542145084d42125084542105083d42174e8593a154e8513a134e8493a114e86932194c86132174c85932154c86d2a1a4a8652a184a871221b48869221948861221d468711a1b468691a1946875121c4486d121f428790a1d4287d021e408b956aac500a583a860ca182a8608a181a8604a1842760e9d832760a9d82276149984a66109983a660c9986a56189585a56149584a56209187a461c9186a46189188a36208d87a361c8d86a36248988a26208987a26288589a1624858b2062a818a2062e7d8b1f62a7d8b9e62c798c9d630758c9c630718d1b658eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid5 : (records 282 input5).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered5 :
    accumulate 737277814 4194304 (records 282 input5) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage5 (q : ℕ) (lo : 737277814 ≤ q) (hi : q < 741472118) :
    Reach weight (range 132) 7 q :=
  certificate 737277814 4194304 282 input5 witnessValid5 witnessCovered5 q lo hi

private def input6 : ℕ := 0x42a6570902c8d48893a9130983c8118993a7d18903ac08a9f5a45902c23e91390006b8c0015a61052b30c1d59821ca8c013506087a8304513984229cc40f4e6286a73163139852e98c4164c61cb263124d31823294c0994a628b2531259298c2694c5934a63492531c3d298d1e94c11a4861cc2430861218a2e90c495486408a4300711981368cc29a4660cd2330e61198c2e8cc51746634aa3318551991268cc29c4460ce2230c6d11853688c21b4462cca231861118a3088c71644634b2231a5511922888c89444608f213027909803c84c39d42628e2131c65098d3084c99742648ba13225d09902e84c99642648b213225909932a84c89542648a213047d01803e80c29e40608f203147501893a80c39d40618ea031871018b3880c51c40634da031c69018d3480c81940638ca031a6501913080ca9640650aa031e70f992367ccb193e658c1f32670f1923878c81c3c64cd9e3246cf1963478ca9a3c650d1e32668f1973278cb193c654c9e32c60f1933874ca1b3a660c9d33068e1983270c4ae410b903ae40cb902ae408b901ae404b900ae400b9052d412b5042d40eb5032d40ab5022d406b5012d402b5002d418b105ac414b104ac410b103ac40cb102ac408b101ac41cad06ab418ad05ab414ad04ab410ad092a422a9082a41ea9072a41aa9062a426a50929422a5082941ea5072941aa5062942ca10aa8428a109a8424a108a8420a107a842e9d0b2742a9d0a274269d0927434990ca6430990ba642c990da5434950ca5430950e24436910d24432910c2443a8d0e234368d0d234328d0f2243a890e22436890fa143c850ea143e810f2045cab54029610a183a860ca182a8608a181a86109d83a760c9d82a76089d85a66149984a66109983a660c9986a56189585a56149584a562291882461e91872461a9188a36208d87a361c8d86a36248988a2620898a2162685892162e818b2062a818b9f62c7d8c1e62e798c9d630758c9c630718d1b658eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid6 : (records 274 input6).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered6 :
    accumulate 741472118 4194304 (records 274 input6) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage6 (q : ℕ) (lo : 741472118 ≤ q) (hi : q < 745666422) :
    Reach weight (range 132) 7 q :=
  certificate 741472118 4194304 274 input6 witnessValid6 witnessCovered6 q lo hi

private def input7 : ℕ := 0x1052ec847a55640c42c3061961850eacc2865661062a3122d518616a8c38b526147a83063d41891aa0c58c506089a73123d39813098c2974c61cb2630c5931862a98c6124c628ba53105d298c2494c21a4860cca43046521813290c19848630aa431c4921902290c7914863c824300711985348cc21a46618ca3310611987308cc71646630b2331855198e288cc913466409a33067511813a88c01d44614e223087111853688c59944630c223225511902a88c71544648a223225111912688c11f42604fa13007d09813c84c51c42624e213166d09883684c69a4262cd2132261098d3084c99742650b213265909932a84c31f40614fa03087d01803e80c31e4060cf203047901813c80c39d40628e2031271018d3480c89840654ba03285d01932e80ca1640638f1f31a78f98f3a7cc71d3e64ce1f32070f992367cca1a3e650c9f32074f18f3a78c99c3c648e1e32070f1933678c91b3c65cd1e32c68f1953478ca1a3c64cd1e32e64f1963278cb1c3a65cd9d32a6ce9983474cb9a3a65cd9c33268e1983470c4ae410b903ae40cb902ae408b901ae404b900ae400b905ad414b504ad410b503ad40cb502ad408b501ad404b500ad400b5062c416b1052c412b1042c40eb1032c40ab1022c420ad07ab41cad06ab418ad05ab414ad04ab424a908aa420a907aa41ca906aa418a909a9424a508a9420a507a941ca506a942ca10aa8428a109a8424a108a8420a107a842e9d0b2742a9d0a274269d0d26432990c2642e990e25436950d25432950c25438910da4434910ca443a8d0e234368d0d2343c890ea2438890da243e850f2143e810f2045cab540a9600a5842860ea1832860aa182286129d842760e9d832760a9d862661699852661299842660e99872561a9586256169585256129588a46209187a461c9186a46228d882361e8d8723626898922622898a2162685892162e818b2062a818b9f62c7d8c9e630798b9e632758c1d632718d1b658eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid7 : (records 273 input7).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered7 :
    accumulate 745666422 4194304 (records 273 input7) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage7 (q : ℕ) (lo : 745666422 ≤ q) (hi : q < 749860726) :
    Reach weight (range 132) 7 q :=
  certificate 745666422 4194304 273 input7 witnessValid7 witnessCovered7 q lo hi

private def input8 : ℕ := 0x5984c9c439c4a9847156843cab322285710108b4c409566106a931231498818a4c212506188a83084541851ea0c40e506246a8304553984289cc0944e61c9a730a4d39803098c2974c614b2630e6129863094c1984a628b253105929833490c09a48624ba431855218e2890c693486408a4302711983348cc41946620c2330e61198e2e8cc59746634b2331e5519833a88c29c44610da23146911883488c39a4462cca231c61118d3088c61844644b2232059118e2c88c8154463caa231e5111922688c89344610fa13067d09813e84c01f4261cea13107109873884c61b42624da131c6509923084c89842640c2132a5909942c84c31f40614fa03087d01873c80c29e40610f2031875018a3880c89a40640d2031c69018d3480c91940640ca031e6501913080c81840658ba032859018e3c7cc69e3e62cf1f32474f9913a7cc81d3e63ce9f32670f991387cc81c3e63ce1f3286cf992367cca9a3e64cd1f32e64f996327cca193e64ce1e32470f1943678c99b3c648d9e32e68f1963478ca9a3c650d1e32c64f1963874ca1c3a658d9d33068e9993470c52e412b9042e40eb9032e40ab9022e406b9012e402b9002e416b5052d412b5042d40eb5032d40ab5022d406b5012d402b506ac418b105ac414b104ac410b103ac40cb102ac420ad07ab41cad06ab418ad05ab414ad04ab426a9092a422a9082a41ea9072a41aa909a9424a508a9420a507a941ca506a942ea10b2842aa10a28426a10928422a108284309d0ba742c9d0aa74289d09a7434990ca6430990e25436950d25432950c2543a910e24436910d24432910ea34388d0da34348d0fa243c890ea2438890fa143c850fa043c81172ad504a580a9600a5842860ea1832860aa182286149d84a76109d83a760c9d862661699852661299842660e9987a561c9586a56189585a562291882461e91872461a9188a36208d87a361c8d89a26248988a262a858a2162685892162e818b2062a818c1f62e7d8c9e630798b9e632758c1d632718d1b658eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid8 : (records 280 input8).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered8 :
    accumulate 749860726 4194304 (records 280 input8) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage8 (q : ℕ) (lo : 749860726 ≤ q) (hi : q < 754055030) :
    Reach weight (range 132) 7 q :=
  certificate 749860726 4194304 280 input8 witnessValid8 witnessCovered8 q lo hi

private def input9 : ℕ := 0x7163ea84620469448a75440022e3020d718116b0c010546008a930c39498518a4c48a5261c8a830445418820a0c2164e60caa730a4d39891e9cc40f4e63472730a6131833098c2974c628aa631251318c2698c5924c6308a631e4131843294c0994a618c253165d298b2c94c5164a6309a531c4529853490c21a48604d2430c6521883090c3984862cba43125d218c2a90c69448644924320452188328cc59846628c2331c5d198c2e8cc8154663ca2331a51198f268cc41c44628d2230e69118c3288c59944638c2231a61118f2e88c91644644b2231e5911912a88c8154464ca223205111922688c19f42604fa13007d09853c84c51d42624ea130a75098c3884c41c42630d2132065098e3284c91842640c2131e6109932e84c39f40618fa03087d01833e80c31e40628ea03186d018f3480c91940640ca03246101913080ca1740638f1f31878f9923a7cc89d3e640e9f31e74f991387cca1b3e64cd9f3246cf997347ccb1a3e654d1f32a64f9933a78c91d3c64ce1e32470f1913878cb1a3c650d1e32e64f1963278ca993c654e1d32870e9983674cb1b3a660d1d33064e9983670cc9a38660d1c316b9052e412b9042e40eb9032e40ab9022e406b9012e402b9002e418b505ad414b504ad410b503ad40cb502ad408b501ad41cb106ac418b105ac414b104ac410b103ac40cb108ab420ad07ab41cad06ab418ad05ab414ad09aa424a908aa420a907aa41ca906aa428a509a9424a508a9420a507a941ca506a942ea10b2842aa10a28426a10928422a10c2742e9d0b2742a9d0a27436990d26432990c26438950da5434950ca543a910e24436910d24432910ea34388d0da343e890f2243a890e2243e850f2143e811728352c094b0152c014b0a50c25430850c1d430650c15430a4ec253b084ec1d3b064ec35330c4cc2d330a4cc2533084cc412b0f4ac392b0d4ac312b0b4ac45231048c3d230e48c491b1146c411b0f46c391b1444c4d131244c550b1442c4d0b1740c59031540c64fb183ec5cfb193cc60f3193ac60eb1a38c68db2d758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid9 : (records 285 input9).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered9 :
    accumulate 754055030 4194304 (records 285 input9) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage9 (q : ℕ) (lo : 754055030 ≤ q) (hi : q < 758249334) :
    Reach weight (range 132) 7 q :=
  certificate 754055030 4194304 285 input9 witnessValid9 witnessCovered9 q lo hi

private def input10 : ℕ := 0x39844a8481d46984d205640432e30021698216acc389566285aa3024949861ca4c20e5262452930251418722a0c111506246a8304513988269cc4114e610c263125d31892a98c6924c63092631c45318d2298c01b4a610ca530c6129892e94c6164a62cb2531a51298f2694c7134a63892530a6921823490c3194861cc2430c61218b2c90c7154862caa43224d218f2690c8114860ce2330c6d1984368cc11b46614d2331265198c308cc81546638aa331a551990288cc81346618ea230a7511833a88c09d44614e223106d11863688c29b44628ca231c61118c3088c91744648b223245111823e84c01e42628ea131871098b3884c51c42628da131c6909923084c8984264cb213107d01833e80c49e40620f2030c7901853c80c21e40628ea031c71018f3680c71b40648d203246501943080c91840658ba032a5d01942e80c99d3e648e9f32274f9903a7cc79d3e64ce1f32a6cf995347cca1a3e648e9e32a70f1923878cb1b3c64cd9e32e68f1943478cb993c658e1d33268e9983474cc193a664d9c316b9052e412b9042e40eb9032e40ab9022e406b9012e402b9062d416b5052d412b5042d40eb5032d40ab5022d41cb106ac418b105ac414b104ac410b103ac422ad082b41ead072b41aad062b416ad052b426a9092a422a9082a41ea9072a41aa90aa9428a509a9424a508a9420a507a942ea10b2842aa10a28426a10928422a10c2742e9d0b2742a9d0a27436990d26432990c2643a950e25436950d25432950ea4438910da4434910ca443a8d0e234368d0fa243c890ea243e850f2143e811728352c094b0152c014b0a50c25430850c1d430650c2d3b0a4ec253b084ec1d3b0d4cc31330b4cc2933094cc412b0f4ac392b0d4ac312b1148c41230f48c39231246c451b1046c3d1b1444c4d131244c590b1542c510b1342c5d031640c64fb183ec5cfb193cc60f3193ac60eb1a38c68db2d758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid10 : (records 265 input10).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered10 :
    accumulate 758249334 4194304 (records 265 input10) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage10 (q : ℕ) (lo : 758249334 ≤ q) (hi : q < 762443638) :
    Reach weight (range 132) 7 q :=
  certificate 758249334 4194304 265 input10 witnessValid10 witnessCovered10 q lo hi

private def input11 : ℕ := 0x2a59889a3a7930973479308c2ed08d1f5841432c30a3d518024a4c110526008293083d49871ca4c09450608928310454184289cc4114e6288273183539813298c2984c61cb2631255318c2898c5974a634aa53046d21873490c21a48604d2430e6521883090c39848634ba431859218e2890c69448610e23304711984368cc11b46624d2331069198a328cc41946630c233205d198e2e8cc69746638b2332451198f288cc89346618ea230a7511843a88c19d44608ea23127111883888c29c44628da231869118a3488c6994463cc2231c61118d3088c61844648ba23225d11902e88c79744648b2231e5911912a88c99444648a2230a7d09863c84c21e42628ea131275098b3884c59b42640d2131a6909913284c81842658ba13265d09952c84ca1642624fa030a7d01843e80c49e40620f2031875018c3880c81b4063cda031a6d01923480c81a4063cd203266501952c80c79e3e638f1f32674f9923a7cc89d3e650e1f32470f996367cca1b3e64cd9f32674f1923a78c89d3c654e1e32670f1973678cb1b3c654d9e3286cf1973278cc1c3a660d9d33268e9983474cc9b38660d9c33268d98c5c82d720a5c82572085c81d72065c81572045c80d72025c8316a0b5a8296a095a8216a075a8196a055a839620d58831620b588296209588216207588495a11568415a0f568395a0d568315a0b56851521354849521154841520f548395216528554a145284d4a12528454a105283d4a175085942155085142135084942194e8613a174e8593a154e8513a1c4c86d321a4c86532184c8752a1c4a86d2a1a4a8652a1d48871221b48869221e468751a1c4686d1a1f44879121d4487d0a1e428114b0352c094b0152c014b0b50c29430950c21430750c19430c4ec2d3b0a4ec253b084ec1d3b0d4cc31330b4cc2933094cc452b104ac3d2b0e4ac352b0c4ac49231148c41230f48c39231246c451b1046c51131344c49131642c550b1442c4d0b1740c5903193ec60fb193cc60f3193ac60eb1a38c68db2d758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid11 : (records 278 input11).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered11 :
    accumulate 762443638 4194304 (records 278 input11) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage11 (q : ℕ) (lo : 762443638 ≤ q) (hi : q < 766637942) :
    Reach weight (range 132) 7 q :=
  certificate 762443638 4194304 278 input11 witnessValid11 witnessCovered11 q lo hi

private def input12 : ℕ := 0x22c7d7095328d309342bc800a5a60462c3081d618710acc290546187aa30c35518a18a8c38c546049a930a4549891ca4c30e52600aa830851418526a0c392506248a83163941891ca0c1164e6209a731445398a1e9cc3184c624ba631c4d318e2498c6924c6388a63066d29813694c31a4a60cd2531a51298e2694c7924a610da43006d21873490c31a48614d243046921893090c4184862cba431859218e2a90c69548640a243224921833a8cc29c46620da331669198a348cc61946634c2331e5d198e2e8cc91646644aa332051198f288cc31d44614ea23067511873888c29c4462cda23126d118a3488c81844638c2231a6111912c88c99544644aa230c7d09853e84c39e42614f213087909823c84c09e42630ea131871098c3684c8194264cc2132a5d09942e84ca9642618fa030a7d018a3c80c49e40638ea031e71018d3880c81b4064cd203246901913480cb1840654c2032661018f3c7cc71e3e64ce9f32474f9913a7cca9c3e650e1f32670f996367cca9a3e660c9f32c70f1953878c99c3c65cd9e32c6cf1953678ca1b3c65cd1e32c68f1983874cc9b38660d9c33268e18c5c82d720a5c82572085c81d72065c81572045c8356a0c5a82d6a0a5a8256a085a81d6a065a8156a0f58839620d58831620b588296209588216212568455a105683d5a0e568355a0c5685552145484d52125484552105483d5216528554a145284d4a12528454a105283d4a17508594215508514213508653a184e85d3a164e8553a1c4c86d321a4c86532184c8752a1c4a86d2a1a4a8652a1d48871221b48869221f468791a1d468711a1f44879121d448810a1f428790a0552c114b0352c094b0152c014b0b50c29430950c21430750c313b0b4ec293b094ec213b074ec39330d4cc31330b4cc2933094cc452b104ac3d2b0e4ac352b1248c45231048c3d231346c491b1146c51131344c49131642c550b1442c61031740c64fb183ec64f3183cc64eb1a38c68db2d758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid12 : (records 271 input12).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered12 :
    accumulate 766637942 4194304 (records 271 input12) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage12 (q : ℕ) (lo : 766637942 ≤ q) (hi : q < 770832246) :
    Reach weight (range 132) 7 q :=
  certificate 766637942 4194304 271 input12 witnessValid12 witnessCovered12 q lo hi

private def input13 : ℕ := 0x29832c040943cb448924ca4461f6242d1af23089591d4aa08192546146aa30051498126a4c0125262872931235498528a0c21450600a283123d418a1aa0c3174e610b2731051398a269cc6114e62c7a731659318a2c98c4964c630aa63185131823894c21b4a60cda53046d29883294c2194a62cc2531c5d298e2a94c7924a600ea43027121843690c39a48620ca430c65218d2c90c79548638aa431e51218d2890c21d4661ce23306711989368cc59a46628d23312691988348cc59946634c233166119912e8cc71746648b2331e59198f2a8cc99446644a233205119813e88c09e44618ea230a75118a3888c39c44618e2231869118b3488c51a44630ca232061118f3088c71844634c223225d11932c88c91644648aa23067d09823e84c71c4262ce2131c6d09913484c79a42638d213246509903284c91842644c2132c5d09942e84ca1642624fa03147901883c80c39e40638ea031a75018c3a80c89b40640da031c6d01923480c89a40648ca032c6101953080ca1840658ba032278f98f3c7cc71e3e634f1f32474f9913a7cca9c3e64ce1f32c6cf994367ccc1a3e65cd1f32c68f998327cc99d3c648e9e32e70f1963878ca9c3c65cd9e32c6cf1953678ca1b3c660c9e33070e99a3670cc9b38631720b5c82972095c82172075c81972055c8396a0d5a8316a0b5a8296a095a8216a075a8196a105883d620e58835620c5882d620a588256213568495a11568415a0f568395a0d568315a165485552145484d52125484552105483d5217528594a15528514a13528494a11528414a185085d42165085542145084d421a4e8653a184e85d3a164e8553a1c4c86d321a4c865321d4a8712a1b4a8692a1d48871221b4887d1a1e468751a1c4687d121e448810a1f428154b0452c0d4b0252c054b0052c31430b50c29430950c21430750c353b0c4ec2d3b0a4ec253b084ec39330d4cc31330b4cc2933114ac412b0f4ac392b0d4ac49231148c41231346c491b1146c55131444c4d131244c5d0b1642c550b1442c65031840c5d03193ec60fb193cc60f31b38c68e32d758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid13 : (records 284 input13).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered13 :
    accumulate 770832246 4194304 (records 284 input13) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage13 (q : ℕ) (lo : 770832246 ≤ q) (hi : q < 775026550) :
    Reach weight (range 132) 7 q :=
  certificate 770832246 4194304 284 input13 witnessValid13 witnessCovered13 q lo hi

private def input14 : ℕ := 0x5194aa0462042a0489f449c4a9e429048926a4348b522a7979173cb88d27524084ae30c29618514b0c08a586143ac30239598320a8c28f54600a2930e3d49802ca0c09550610a283143d41891ea0c68e5063072830e5539852a9cc3944e61c9a731645398d1c9cc0194c624ba631e4d318e2698c8924c600ea53027129853694c09b4a614d253126529883294c3194a628c2531e59298e2c94c6164a63ca253244d29912694c11c48624d2430a6921873290c71748640aa431a5521902890c794486449a4310711987388cc21c46624da331669198c328cc61846640b233265519902a8cc89446608fa23027d11893a88c39d44618ea231671118a3888c41c44630da23166d11883688c61a44630ca232061118f3088c71844648b223285511932a88c21f4262cea131475098f3684c71b42634da13246909933284c91942644ca13206509933084cb1742654ba13285d09952c84c39f40628f203127901883c80c71d40640e203226d01933480c89a40650ca032e6101963080ca9840650c2031e78f98e3c7cca1d3e64ce9f32474f996387cca9c3e650e1f32e6cf996367cca1b3e660d1f32a74f1933a78cb9c3c658e1e32a70f1963678ca9b3c660d1e33268e99a3670cc9b386197a0d5c831720b5c82972095c82172075c81972055c8396a0d5a8316a0b5a8296a095a8216a075a841620f58839620d58831620b588296213568495a11568415a0f568395a0d56859521554851521354849521154841520f5485d4a16528554a145284d4a12528454a185085d4216508554214508693a194e8613a174e8593a1d4c871321b4c86932194c8752a1c4a86d2a1d48871221b4887d1a1e468751a1f448791220428194b0552c114b0352c094b0152c014b0c50c2d430a50c25430850c1d430d4ec313b0b4ec293b094ec3d330e4cc35330c4cc2d33114ac412b0f4ac392b1348c49231148c511b1346c491b1544c51131344c5d0b1642c550b1940c61031740c64fb183ec64f3183cc68eb1b38c68e32d758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid14 : (records 273 input14).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered14 :
    accumulate 775026550 4194304 (records 273 input14) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage14 (q : ℕ) (lo : 775026550 ≤ q) (hi : q < 779220854) :
    Reach weight (range 132) 7 q :=
  certificate 775026550 4194304 273 input14 witnessValid14 witnessCovered14 q lo hi

private def input15 : ℕ := 0x61842a846a042a4429d4ca0489d48984a186445912d2389d490014b8c00b5a60852d30825698116b0c18f5661072b30239598122a8c38d5462c62a30051498126a4c3125260492930e45498622a4c3105262c7293143949891ca4c38e52608ba830259418428a0c313506248a8306613982309cc3974e618b2730a5939892a9cc3144e62c9a73184939833498c0994c62cb2631e49318e2498c21c4a610da53046d29843494c5194a61cca531e5929902a94c8944a64492530a6d21843690c49a48620d2430c69218a3090c79748634ba432255218f2a90c8144863ca2430c7519813a8cc49c4662cd2331469198b328cc51946638c233245d19902e8cc91646644b2332059198f2c8cc91546644aa3320551993288cc8944660cfa23047d11813e88c11e44624ea230e71118b3688c71a44630d2231e65118d3288c91844644c223285d11932e88c91744650b223265911922c88c29f42610fa13127909883c84c61d4263cda131c6d098d3684c89a42640d2131e6909923284c89942640ca13286109923084cb1742650ba132a5909893e80c39f40630f2031679018a3c80c49e40620f2031a7501903880c71c40648da03226d01903680c79b40650d203266901963280ca994065cc2032c6101953080c91e3e644f1f32874f9933a7cc91d3e65cd9f33068f9963a78ca1d3c64ce9e32e70f1963878ca9c3c650e1e32e6cf1963678cc1a3c660c9e33270e9993674cc1b3a668d9c3326ce1865e839720d5c831720b5c82972095c82172075c819720e5a8356a0c5a82d6a0a5a8256a085a81d6a1158841620f58839620d58831620b588296213568495a11568415a0f568395a0d5685d52165485552145484d5212548455217528594a15528514a13528494a1152861421750859421550851421a4e8653a184e85d3a1d4c871321b4c86932194c8752a1c4a86d2a1e48875221c4886d221f468791a1d4687d121e448810a0652c154b0452c0d4b0252c054b0d50c31430b50c29430950c21430d4ec313b0b4ec293b094ec41330f4cc39330d4cc31330b4cc452b104ac3d2b0e4ac4d231248c511b1346c491b1644c55131444c4d131742c590b1542c65031840c64fb183ec64f3183cc68eb1b38c68e32d758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid15 : (records 298 input15).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered15 :
    accumulate 779220854 4194304 (records 298 input15) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage15 (q : ℕ) (lo : 779220854 ≤ q) (hi : q < 783415158) :
    Reach weight (range 132) 7 q :=
  certificate 779220854 4194304 298 input15 witnessValid15 witnessCovered15 q lo hi

private def input16 : ℕ := 0x54ba05425cfa14c2390a44a2248b724095412148a081895c61842e3063169811ab0c08c586048ab3083d59841cacc30f546089a930c49498524a4c40f5263072931439498a18a4c21750610b2830259418926a0c5125061cb2731051398c269cc5134e63892731a4539803898c01a4c61cca63185d318d2c98c6164c62cb2631a55318c2a98c6934c610da53026d29883294c6974a630ba531c59298d2c94c8154a6449253067121823890c29b48628d243126921883490c59948620ca430e65218d3090c6184862cc2431461218f2c90c89548640aa431e5521902890c89348618ea330a7519813a8cc49c46630d2331669198e328cc61946628ca332061198f308cc71846634c233265d19922e8cc9164664caa33245519912a8cc19f4460cf223027911803c88c51d44618ea231671118a3888c79944638ca231a6511923088c89844650ba23285911942a88c02042624fa130e7d09863e84c49e42620f2130e79098e3a84c69d4262cea13206d098e3684c79a4264cca13226509953084ca1842658ba132a5d098b3e80c49f40620fa03187901893c80c71d40648e203266d01913680c81b4063cda03286901923480ca9940650ca032e6101963080ca1840648f1f32278f9963a7cca9d3e650e9f32674f997387ccb1c3e650e1f32e6cf998347ccc193e65ce9e32c74f1943a78cb9c3c654e1e32e6cf1963678cc9a3c660d1e33064f1993874cc1c3a668d9d3326ce9993474cd1b3861d7a065e8157a045e80d7a025e8057a005e839720d5c831720b5c82972095c82172075c83d6a0e5a8356a0c5a82d6a0a5a8256a125884562105883d620e58835620c5882d62145684d5a12568455a105683d5a0e5685d52165485552145484d5212548455217528594a15528514a13528494a1950861421750859421550851421a4e8653a184e875321c4c86d321a4c865321e4a8752a1c4a86d2a1f48879221d48871221b4887d1a1e468751a1f448791220428bd402a60ca582a9608a581a9604a580a961aa18628616a18528612a1872761a9d86276169d85276129d88a66209987a661c9986a661899892562295882561e9587256289189a4624918a236268d892362c898aa26288989a262e858b2162a858ca0630818c9f6307d8c9e634758d9c63471973ad758eadd53a97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid16 : (records 308 input16).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered16 :
    accumulate 783415158 4194304 (records 308 input16) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage16 (q : ℕ) (lo : 783415158 ≤ q) (hi : q < 787609462) :
    Reach weight (range 132) 7 q :=
  certificate 783415158 4194304 308 input16 witnessValid16 witnessCovered16 q lo hi

private def input17 : ℕ := 0x24512e1206d02a12a81810316b8c08a5c60862d30e2569811ab0c388586088ab30a4159811eacc58c566149aa30649518920a8c60d546187a931839498030a0c29650604aa831051418428a0c194506249a830c4d418a20a0c0984e610ba7316553988289cc6114e6347a730e6531893098c4184c638b2631a59318c2c98c7144c634a263224931843894c09c4a618da530a6d29843694c19b4a628ca531661298d2e94c8964a640aa531e5529922694c8934a610ea43007521843890c19c48608e243106d21843690c51a48620d2430e69218c3290c49948640ba431a5d21912a90c8154863caa43265121922890c89448640a2431e5121813c8cc01e46620ea330675198a388cc49c46628da33126d198d348cc61a4662cd2331c65198d328cc5994663cc2331c61198d308cc99746640ba33265919912c8cca154664caa33245519853e88c21f44608fa23007d11853c88c21e44604f2230079118b3a88c41d44630e2231471118e3688c69b44640d2231e69118d3488c89944640ca231e65118d3288c8984463cc2232a5d11942e88ca164464cb223285511804084c49f42628f213127909883c84c39e42640e2131e71098e3884c81b42648d213226909943284c99942658c2132a6109943084cb1742630fa03167d018a3e80c49f40630f2031679018a3c80c89d4063cea031c7501923880c81c4063ce203266d01923680c89b40640da032e6501963080ca984064cf1f32478f9913c7ccb9d3e658e9f32a74f9943a7ccb9c3e658e1f32a70f998347ccc193e65ce9e32a74f1943a78cb1c3c654e1e3306cf1973678cd1c3a664e1d33070e9993674c42f40ebd032f40abd022f406bd012f402bd002f41cb906ae418b905ae414b904ae410b9082d41eb5072d41ab5062d416b5052d412b5092c422b1082c41eb1072c41ab1062c42aad0a2b426ad092b422ad082b41ead0baa42ca90aaa428a909aa424a908aa42ea50b2942aa50a29426a50ca8430a10ba842ca10aa84369d0d274329d0c2743a990e26436990d2643c950ea5438950da543e910f2443a910e2443e8d0f2343a8d0fa243c89102145ea05530054c214b0752c194b0552c114b0352c35430c50c2d430a50c25430e4ec353b0c4ec2d3b114cc41330f4cc39330d4cc492b114ac412b0f4ac51231348c49231446c4d1b1246c59131544c51131742c590b1542c65031840c64fb1b3ac68eb1b38c68e32e75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid17 : (records 320 input17).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered17 :
    accumulate 787609462 4194304 (records 320 input17) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage17 (q : ℕ) (lo : 787609462 ≤ q) (hi : q < 791803766) :
    Reach weight (range 132) 7 q :=
  certificate 787609462 4194304 320 input17 witnessValid17 witnessCovered17 q lo hi

private def input18 : ℕ := 0xd32d083085c60072d30a29618220acc38e566206ab30c35598a16acc29254600aa930651498426a4c39252600c283005d41842ca0c49450614a2831849418b24a0c1194e614c273125939872a9cc4144e63892731a4139833898c09b4c614ca630e61318c2c98c7154c638a263224d31833a94c09d4a610e253106d29863694c29b4a60cda53166929893494c39a4a62cca531465298b3094c8174a648b2532059298f2c94c9144a640a253244d29843a90c19d48608ea430e7121863890c21c48624da430c6d21853690c59a48628d2431265218d3090c61848640ba431e5d218e2e90c79548648a243225121902890c09f46600f233127519843a8cc49b46620da331669198e328cc89846634c233245d19922c8cca1546618fa230a7d11843e88c09f44614f2231475118c3888c59c44638da231a6d118b3688c79a44638d2231a6911903288c99844648c223226111903088cb1744650ba23285911824084c0a0426010213167d09893e84c59e42628f2131079098e3a84c61d42648da13226d09903684c99a42644d213266509923284cb9842654c213167d018a3e80c71e40630f2031e75018e3a80c89c40648da03286901973280ca194065cc2032c6101933c7cc91e3e644f1f32e74f9963a7cca9d3e650e9f3306cf997367ccc9a3e660d1f32c74f1953a78cc1c3c65ce1e32c70f1983678cc1a3c660e1d3346ce9895e8217a075e8197a055e8117a035e8097a015e8017a105c83d720e5c835720c5c82d720a5c82572105a83d6a0e5a8356a0c5a82d6a0a5a84d62125884562105883d620e58835620c588595a15568515a13568495a11568415a0f5685d52165485552145484d5212548614a17528594a15528514a135286942195086142175085942155086d3a1a4e8653a184e875321c4c86d321a4c87d2a1e4a8752a1c4a87d221e48875221c4887d1a1e46881121f448791220428bd402b604a980aa600a9842960ea5832960aa58229606a5872861aa18628616a18528612a1882761e9d872761a9d86276169d88a66209987a661c9986a66249588a5620958a2462691892462a8d8a236268d892362e898b2262a898a2262e858b21632818c20634798d9d634758d9c6347197bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid18 : (records 302 input18).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered18 :
    accumulate 791803766 4194304 (records 302 input18) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage18 (q : ℕ) (lo : 791803766 ≤ q) (hi : q < 795998070) :
    Reach weight (range 132) 7 q :=
  certificate 791803766 4194304 302 input18 witnessValid18 witnessCovered18 q lo hi

private def input19 : ℕ := 0x34750a513a78fa31285d990e46c08e27524084ae30a2d698612b4c1115661872b30a4d518b1ea8c40f546209293124149822ea0c41650620aa830855418e20a0c09a4e600d27302653985309cc4974e61cba73145939872a9cc4944e6389273027131853698c4994c640aa631a55318f2898c6944c6489a63087529853894c49b4a61cda531469298c3294c5994a628ca53245929902a94c7954a64ca2530c7521803a90c39c48620da431669218a3490c59948628ca431a61218c3090c8164863cb243205521843c8cc19e46608f23302791989388cc41c4661ce233146d198f328cc81846650ba33265d19912e8cca1646648b233285519932a8cc99446614fa230e7911853c88c19e44630ea23147511893a88c69c44630e2231c6d11903488c8194463cca23226111962e88c120426010213167d098c3c84c59e42624f2131a75098c3a84c89b42650d213266509973084cb1842654c2132861098e3e80c69f40630fa03167d018d3c80c61e40648ea03267101913880c99b40648da03226d01973480ca9a4065cca032a6501973080c99e3e648f1f32c74f9943a7ccc1c3e664d1f33068f9963a78cc1c3c65ce1e3326cf1983678cc9a3c664e1d3346ce9895e8217a075e8197a055e8117a035e8097a015e8017a105c83d720e5c835720c5c82d720a5c82572115a8416a0f5a8396a0d5a8316a0b5a84d62125884562105883d620e588356216568555a145684d5a12568455a105683d5a185485d52165485552145484d52185285d4a16528554a1452869421950861421750859421c4e86d3a1a4e8653a184e875321c4c86d321f4a8792a1d4a8712a1f48879221d4887d1a1e46881121f448791220428bd40ab600ad81aa604a980aa600a9842960ea5832960aa5822961ea1872861aa18628616a1882761e9d872761a9d862762299882661e998726626958925622958a2462691892462a8d8a236268d8ba262c898aa262e858b21632818c206347d8d1e636758d1d6367197bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid19 : (records 273 input19).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered19 :
    accumulate 795998070 4194304 (records 273 input19) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage19 (q : ℕ) (lo : 795998070 ≤ q) (hi : q < 800192374) :
    Reach weight (range 132) 7 q :=
  certificate 795998070 4194304 273 input19 witnessValid19 witnessCovered19 q lo hi


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 716306294≤q) (hi : q<800192374) :
    Reach weight (range 132) 7 q := by
  by_cases h0 : q<720500598
  · exact coverage0 q (by omega) h0
  by_cases h1 : q<724694902
  · exact coverage1 q (by omega) h1
  by_cases h2 : q<728889206
  · exact coverage2 q (by omega) h2
  by_cases h3 : q<733083510
  · exact coverage3 q (by omega) h3
  by_cases h4 : q<737277814
  · exact coverage4 q (by omega) h4
  by_cases h5 : q<741472118
  · exact coverage5 q (by omega) h5
  by_cases h6 : q<745666422
  · exact coverage6 q (by omega) h6
  by_cases h7 : q<749860726
  · exact coverage7 q (by omega) h7
  by_cases h8 : q<754055030
  · exact coverage8 q (by omega) h8
  by_cases h9 : q<758249334
  · exact coverage9 q (by omega) h9
  by_cases h10 : q<762443638
  · exact coverage10 q (by omega) h10
  by_cases h11 : q<766637942
  · exact coverage11 q (by omega) h11
  by_cases h12 : q<770832246
  · exact coverage12 q (by omega) h12
  by_cases h13 : q<775026550
  · exact coverage13 q (by omega) h13
  by_cases h14 : q<779220854
  · exact coverage14 q (by omega) h14
  by_cases h15 : q<783415158
  · exact coverage15 q (by omega) h15
  by_cases h16 : q<787609462
  · exact coverage16 q (by omega) h16
  by_cases h17 : q<791803766
  · exact coverage17 q (by omega) h17
  by_cases h18 : q<795998070
  · exact coverage18 q (by omega) h18
  exact coverage19 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
