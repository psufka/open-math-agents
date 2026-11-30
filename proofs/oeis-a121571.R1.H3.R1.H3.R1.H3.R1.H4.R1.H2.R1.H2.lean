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

private def caps8 : List (List (Option ℕ)) := [[none,(some 153936654),none,none,none,none,none],[none,(some 153933768),(some 153936715),none,none,none,none],[none,(some 153930039),(some 153933887),(some 153936834),none,none,none],[none,(some 153922578),(some 153930387),(some 153934235),(some 153937182),none,none],[none,(some 153911347),(some 153923121),(some 153930930),(some 153934778),(some 153937725),none],[none,(some 153898268),(some 153912513),(some 153924287),(some 153932096),(some 153935944),(some 153938891)],[none,(some 153880883),(some 153901215),(some 153915460),(some 153927234),(some 153935043),(some 153938891)],[none,(some 153851854),(some 153884731),(some 153905063),(some 153919308),(some 153931082),(some 153938891)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 153809174),(some 153859663),(some 153892540),(some 153912872),(some 153927117),(some 153938891)],[none,(some 153763257),(some 153820948),(some 153871437),(some 153904314),(some 153924646),(some 153938891)],[none,(some 153693539),(some 153777502),(some 153835193),(some 153885682),(some 153918559),(some 153938891)],[none,(some 153607989),(some 153713871),(some 153797834),(some 153855525),(some 153906014),(some 153938891)],[none,(some 153522540),(some 153640866),(some 153746748),(some 153830711),(some 153888402),(some 153938891)],[none,(some 153410737),(some 153573029),(some 153691355),(some 153797237),(some 153881200),(some 153938891)],[none,(some 153270685),(some 153468428),(some 153630720),(some 153749046),(some 153854928),(some 153938891)],[none,(some 153093222),(some 153354648),(some 153552391),(some 153714683),(some 153833009),(some 153938891)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 152830232),(some 153199104),(some 153460530),(some 153658273),(some 153820565),(some 153938891)],[none,(some 152514973),(some 152948558),(some 153317430),(some 153578856),(some 153776599),(some 153938891)],[none,(some 152208303),(some 152677265),(some 153110850),(some 153479722),(some 153741148),(some 153938891)],[none,(some 151859881),(some 152406046),(some 152875008),(some 153308593),(some 153677465),(some 153938891)],[none,(some 151533148),(some 152121307),(some 152667472),(some 153136434),(some 153570019),(some 153938891)],[none,(some 151222656),(some 151902020),(some 152490179),(some 153036344),(some 153505306),(some 153938891)],[none,(some 150572305),(some 151656241),(some 152335605),(some 152923764),(some 153469929),(some 153938891)],[none,(some 149814184),(some 151041267),(some 152125203),(some 152804567),(some 153392726),(some 153938891)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 148892535),(some 150360349),(some 151587432),(some 152671368),(some 153350732),(some 153938891)],[none,(some 147925273),(some 149480694),(some 150948508),(some 152175591),(some 153259527),(some 153938891)],[none,(some 146550952),(some 148604637),(some 150160058),(some 151627872),(some 152854955),(some 153938891)],[none,(some 145468698),(some 147634888),(some 149688573),(some 151243994),(some 152711808),(some 153938891)],[none,(some 144164226),(some 146695781),(some 148861971),(some 150915656),(some 152471077),(some 153938891)],[none,(some 142690741),(some 145632040),(some 148163595),(some 150329785),(some 152383470),(some 153938891)],[none,(some 141005344),(some 144246162),(some 147187461),(some 149719016),(some 151885206),(some 153938891)],[none,(some 139326758),(some 143059029),(some 146299847),(some 149241146),(some 151772701),(some 153938891)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 137215341),(some 141492948),(some 145225219),(some 148466037),(some 151407336),(some 153938891)],[none,(some 135274883),(some 139746896),(some 144024503),(some 147756774),(some 150997592),(some 153938891)],[none,(some 132670918),(some 138216182),(some 142688195),(some 146965802),(some 150698073),(some 153938891)],[none,(some 130130536),(some 135911736),(some 141457000),(some 145929013),(some 150206620),(some 153938891)],[none,(some 127587230),(some 133862807),(some 139644007),(some 145189271),(some 149661284),(some 153938891)],[none,(some 125330507),(some 131864837),(some 138140414),(some 143921614),(some 149466878),(some 153938891)],[none,(some 121543689),(some 129802520),(some 136336850),(some 142612427),(some 148393627),(some 153938891)],[none,(some 116784897),(some 127088953),(some 135347784),(some 141882114),(some 148157691),(some 153938891)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 111502606),(some 122566097),(some 132870153),(some 141128984),(some 147663314),(some 153938891)],[none,(some 106319606),(some 117778183),(some 128841674),(some 139145730),(some 147404561),(some 153938891)],[none,(some 100573538),(some 112853936),(some 124312513),(some 135376004),(some 145680060),(some 153938891)],[none,(some 95237333),(some 108832369),(some 121112767),(some 132571344),(some 143634835),(some 153938891)],[none,(some 91485545),(some 105541389),(some 119136425),(some 131416823),(some 142875400),(some 153938891)],[none,(some 86011011),(some 102549036),(some 116604880),(some 130199916),(some 142480314),(some 153938891)],[none,(some 79292628),(some 97469588),(some 114007613),(some 128063457),(some 141658493),(some 153938891)],[none,(some 71638232),(some 91573026),(some 109749986),(some 126288011),(some 140343855),(some 153938891)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 63416125),(some 85233268),(some 105168062),(some 123345022),(some 139883047),(some 153938891)],[none,(some 54998717),(some 77471969),(some 99289112),(some 119223906),(some 137400866),(some 153938891)],[none,(some 47006161),(some 71536742),(some 94009994),(some 115827137),(some 135761931),(some 153938891)],[none,(some 39204623),(some 65183121),(some 89713702),(some 112186954),(some 134004097),(some 153938891)],[none,(some 32413384),(some 59139417),(some 85117915),(some 109648496),(some 132121748),(some 153938891)],[none,(some 23521982),(some 54230527),(some 80956560),(some 106935058),(some 131465639),(some 153938891)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 8983259),(some 45995234),(some 76703779),(some 103429812),(some 129408310),(some 153938891)],[none,none,(some 33513840),(some 70525815),(some 101234360),(some 127960393),(some 153938891)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 20513372),(some 59492338),(some 96504313),(some 127212858),(some 153938891)],[none,none,(some 7248051),(some 47239405),(some 86218371),(some 123230346),(some 153938891)],[none,none,none,(some 37956596),(some 77947950),(some 116926916),(some 153938891)],[none,none,none,(some 32893408),(some 74968571),(some 114959925),(some 153938891)],[none,none,none,(some 21857321),(some 71872374),(some 113947537),(some 153938891)],[none,none,none,(some 1638907),(some 61848675),(some 111863728),(some 153938891)],[none,none,none,none,(some 43714070),(some 103923838),(some 153938891)],[none,none,none,none,(some 31717121),(some 93729123),(some 153938891)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 4251594),(some 66066109),(some 126475806)],[none,none,none,none,none,(some 64661291),(some 126475806)],[none,none,none,none,none,(some 61778294),(some 126475806)],[none,none,none,none,none,(some 57266172),(some 126475806)],[none,none,none,none,none,(some 50887778),(some 126475806)],[none,none,none,none,none,(some 41274552),(some 126475806)]]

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
private def input20 : ℕ := 0x7974ea4461f6246902e2327d71174ea8808b5c60882c30e2d618320acc2125462082a30e41518c1aa8c58d5462892931049498624a4c59152624aa831645418c20a0c2194e608c273165d39892e9cc3974e620b2731655398c289cc5144e63c82730271318a3298c6184c640b2631e59318e2c98c8944c6409a630c7529843a94c19d4a610e253106d29922e94c9964a648b253265529912a94c8154a648a253225129853a90c19d48604ea430a7121883690c39b48634c243205d218f2e90c99548644aa43067d19833c8cc41d46618ea3312711988388cc81946648c233226119942e8cca9646650b233265919942a8cc99546618fa23067d11863c88c21e44630ea231871118b3888c71b44634da231e69118e3488c8194464cc223088109804084c61f4262cfa13127d098c3c84c49e4263cea131c7509913884c99b42648da13206d09943484c91a42654ca132a61098e3e80c69e40648ea03247101933680cb9a40658d203286901973280cb1940648f1f32e74f9963a7ccc9a3e660d1f33070f1993678cc1b3c664d1e33470e9993874cd1b3a6297a095e8217a075e8197a055e8117a035e8097a015e8017a115c841720f5c839720d5c831720b5c82972125a8456a105a83d6a0e5a8356a0c5a82d6a1358849621158841620f58839620d5885d5a16568555a145684d5a12568455a10568615217548595215548515213548614a17528594a15528514a1a5086542185085d421c4e86d3a1a4e8653a184e875321c4c86d321f4a8792a1d4a87d221e48875221f468791a204487d1220428bd412b602ad802b606a9812a602a9802a610a583a960ca582a9608a5882861ea1872861aa18628616a188a76209d87a761c9d86a76189d88a66209987a661c9989a56249588a562a918a24626918b2362a8d8a236268d8ba262c898aa2630858ba1632818c206347d8d1e636758d1d6367197bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid20 : (records 263 input20).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered20 :
    accumulate 800192374 4194304 (records 263 input20) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage20 (q : ℕ) (lo : 800192374 ≤ q) (hi : q < 804386678) :
    Reach weight (range 132) 7 q :=
  certificate 800192374 4194304 263 input20 witnessValid20 witnessCovered20 q lo hi

private def input21 : ℕ := 0x18c4eb443a04aa04a9e48984d9f5c40c72d30a2d698120b0c18e5861462c30055598122acc38f566107ab3123559832ea8c3145462c8aa3065d49852aa4c215526308293183949872ea0c2175060cba83105941882aa0c6925060cca7302653988309cc3984e60cc2731455398c289cc5944e6389a731c4939833a98c11d4c604ea63067131843698c39a4c61cca631e5d318e2c98c7154c618ea530a7529813a94c31c4a620da530c6d29893494c7194a630ca531e5d29932c94c8164a608f2430c75218a3890c49b48620da431669218d3290c81848640ba43245921932890c19f46600fa33087919803c8cc59d46628e2331c6d198c368cc81a4663cd2332065198d328cc8984663cc2332a5919942c8cc99646620fa230c7d11833e88c41e4461cf2230879118c3a88c71c44634e2231c6d118d3688c81a4463cd2232265118f3288c91844650ba230a8109844084c1a04260902130081098c3e84c51e42648e213266d09963484ca9a42650d2132e6509963284cb9842658c2131c7d018f3c80c71e40634f203227501973480cb1a40654d2032e6501953280c99e3e648f1f32e74f9963a7cca9d3e660e1f3326cf998367ccb9d3c660e1e3326cf1983678cd9c3a668e1d33270e98b5e8297a095e8217a075e8197a055e8117a035e8097a015e84572105c83d720e5c835720c5c82d72125a8456a105a83d6a0e5a8356a0c5a851621358849621158841620f58839620d5885d5a16568555a145684d5a12568455a185485d5216548555214548654a185285d4a16528554a1452869421950861421c4e86d3a1a4e8653a1e4c875321c4c86d321f4a8792a1d4a87d221e48875221f468791a20448810a2f506ad812b602ad802b608a981aa604a980aa600a98529612a5842960ea5832960aa5882861ea1872861aa186286229d882761e9d872761a9d892662299882661e9987266289589a5624958aa46289189a462c8d8aa36288d89a362e898b2262a898ca1630858ba1632818c206347d8d1e636758d1d6367197bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid21 : (records 278 input21).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered21 :
    accumulate 804386678 4194304 (records 278 input21) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage21 (q : ℕ) (lo : 804386678 ≤ q) (hi : q < 808580982) :
    Reach weight (range 132) 7 q :=
  certificate 804386678 4194304 278 input21 witnessValid21 witnessCovered21 q lo hi

private def input22 : ℕ := 0x40e1f5622c8a854210da65423cea35224d0a34a2392302061979801cb8c20c5a60862d3024561851eb0c411566088ab30a4159842ca8c5925462c7aa3143d51891ea8c215526209a930e49498922a4c60f5263072930a6141862ea0c2965060cd27312613988309cc4974e62caa731a51398f249cc01c4c628ca631c5931912898c09e4a60cea530a7129883694c8974a640ba53225929833c90c59c4862cda431669218d3290c79848638c2431a6121922e90c89748640ba43285921942a90c29f4660cfa330c7919813c8cc51d46628e2331c6d1990348cc79a46638d2331a691990328cc79946644c233285d19932e8cca9646650b233285519804088c31f44614fa23127911853c88c69d44628ea231a71118e3688c69b44648d2231e6911933288c91944644ca232c6111953088c9984461902130a8109824084c0a0426010213167909913a84c71d4264ce213207109933684c89b42658d213286909973084cb1842640f2031e79018e3c80c69e40644ea03267101963680cb9a40658d203306501973280cb1e3e654f1f32678f9983a7ccc9b3e664d1f33074f1973a78cd1b3c664d9e33470e98b5e8297a095e8217a075e8197a055e8117a025e8057a125c84572105c83d720e5c835720c5c82d72135a8496a115a8416a0f5a8396a0d5a8316a145884d62125884562105883d6217568595a15568515a13568495a11568615217548595215548515219528614a17528594a155286d421a508654218508753a1c4e86d3a1a4e8653a1f4c879321d4c871321b4c87d2a1e4a8752a1f48879221f468791a21448811220428bd402c606ad812b602ad802b60aa9822a606a9812a602a9802a614a584a9610a583a960ca588a8620a187a861ca186a8618a188a76209d87a761c9d86a76249988a66209987a66289589a5624958b2462a918a24626918b2362a8d8a2362e898b2262a898ca1630858ba1632818d1f636798d1e636758d1d6367197bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid22 : (records 269 input22).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered22 :
    accumulate 808580982 4194304 (records 269 input22) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage22 (q : ℕ) (lo : 808580982 ≤ q) (hi : q < 812775286) :
    Reach weight (range 132) 7 q :=
  certificate 808580982 4194304 269 input22 witnessValid22 witnessCovered22 q lo hi

private def input23 : ℕ := 0x20ca05c260da052258eb12004171811cb8c18d5c6086ae3102d71861cb4c20e5a62072c31241598720acc30f56620aa931449498924a4c591526307a93145941892aa0c4945063492831c454182349cc6954e63c9a731e4539863698c5194c638c263186131902e98c9164c644b263245131833c94c11e4a620ea530c71298b3694c49b4a620da531c6529932e94c9964a648aa53067d21813c90c41d4862cda431a69218c3490c69948638c243225d21932a90c99448614fa33067d19873c8cc31e46610f2332069198f348cc69a46648ca3320651991308ccb1746650ba330e7d11863e88c51e44624f2231c75118c3a88c79c44640da231e6d118e3688c81a4463cd223266511953088cb174461d02130c8109844084c1204260502131c7d098d3e84c59f42628fa131c79098d3c84c61e42648ea13227509933884c81c42650da13266d09943484cb994265cc2131c7d01903c80c89d4065cda032c6d01973480cb1a4065cca032c78f9943c7ccc1d3e65ce9f33270f998387ccd1b3e664d1f33470f1993878cd1b3c664d9e33670e99a3874c62f416bd052f412bd042f40ebd032f40abd022f406bd092e422b9082e41eb9072e41ab9062e426b5092d422b5082d41eb5072d41ab50aac428b109ac424b108ac420b107ac42ead0b2b42aad0a2b426ad092b432a90c2a42ea90b2a42aa90a2a434a50ca9430a50ba942ca50aa9436a10d28432a10c2843a9d0e274369d0d274329d0fa643c990ea6438990fa543c950fa443c91102343e8d0f234428910224408500ac600b1822b606ad812b602ad802b60aa9822a606a9812a602a9802a616a58529612a5842960ea58329622a1882861ea1872861aa188a76209d87a761c9d892662299882661e998a2562695892562c918aa46289189a462e8d8b2362a8d8a2362e898b22632858c216367d8d1f636798d1e6367597bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid23 : (records 259 input23).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered23 :
    accumulate 812775286 4194304 (records 259 input23) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage23 (q : ℕ) (lo : 812775286 ≤ q) (hi : q < 816969590) :
    Reach weight (range 132) 7 q :=
  certificate 812775286 4194304 259 input23 witnessValid23 witnessCovered23 q lo hi

private def input24 : ℕ := 0x8512b20225798122b4c20e5a61862d30a4161811eb0c31056618aaa31449518d1ea8c58f5461cba93085d49872ca4c39750628b2831055418d26a0c71250618d2730269398b2a9cc8934e60cea63047531833898c49b4c624d263245931902898c09f4a624ea531671298a3894c61b4a624da531c65298c3294c8984a64caa53007d218a3a90c49d48630e243147121893890c41c48624da432261218f3090c99748648ba43285921932c90ca154861cfa330c7d19853e8cc41e46630ea331675198a3a8cc69b46644d23320691992328cc8994664cc233226119952e8cc49f44618fa231679118a3c88c69d44630ea231e71118d3888c81b4463cda23246911913488c99944658c2232a6111943088cb174461d02130c8109854084c2204260902131c7d098c3e84c91d42644ea13247109913884ca9b4265cd2132a6909943484cb9942658ca132e6109903c80c79e40638f2031a7901923a80c89d40658e2032a7101943880c99c4065cda032c6d01973480cb1a40654f1f32878f999387ccc1c3e668d9f33074f1993878cc9b3c66ce1d318bd05af414bd04af410bd03af40cbd02af408bd09ae424b908ae420b907ae41cb906ae418b909ad424b508ad420b507ad41cb506ad42cb10aac428b109ac424b108ac420b107ac42ead0b2b42aad0a2b426ad0caa430a90baa42ca90aaa434a50ca9430a50ba942ca50e28436a10d28432a10c2843a9d0e274369d0d274329d0fa643c990ea6438990fa543c950fa443c91102343e8d10a2440891021404b180ac600b182ab608ad81ab604ad80ab600ad832a60aa9822a606a9812a602a9802a618a585a9614a584a9610a583a9622a1882861ea1872861aa188a76209d87a761c9d8926622998a2562695892562c918aa4628918ba362c8d8aa362e898b22632858c21634818d9f6347d8d9e634798e1d6367597bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid24 : (records 258 input24).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered24 :
    accumulate 816969590 4194304 (records 258 input24) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage24 (q : ℕ) (lo : 816969590 ≤ q) (hi : q < 821163894) :
    Reach weight (range 132) 7 q :=
  certificate 816969590 4194304 258 input24 witnessValid24 witnessCovered24 q lo hi

private def input25 : ℕ := 0x6104eb04c9e469449137042d1b123269891d3cb880095e61042f3081d798320b8c0115a60482d30449618024b0c0945661c92b30a51518a26a8c5125462c7aa30c5d49852ea4c71152620c283165d41892ca0c4165062ca2831e494180369cc11a4e620ca731261398a2e9cc6964e634aa7318553990289cc7944e61cda631469318c3298c9164c644b2631e5931902a98c19f4a60cf2530279298b3894c51c4a624e253186d298b3694c49b4a634d253206529942c94c29f48608fa43007d218a3a90c39d4862cda431e6521903090ca1748650aa430a7d19893c8cc31e46610f2331675198a3a8cc71c46640da331c6d1991348cc79a46640ca331e651993308cca964660d0223167d11873e88c59e44638ea23187511913888c79c44648da23226d118f3688ca1a44644d2232e6111953088c420426190213088109834084c71f42630fa131c79098d3c84c91d4263cea132c6d09933684cb1a42658ca13207d018f3e80c91e4063cf203287501953680ca1b40660d2032e6901963c7cca1e3e660e9f33270f998387ccc9d3c660e9e33270f19a3678c330418bd05af414bd04af410bd03af40cbd02af426b9092e422b9082e41eb9072e41ab90a2d426b5092d422b5082d41eb5072d42eb10b2c42ab10a2c426b1092c422b1082c41eb10c2b42ead0b2b42aad0a2b426ad0d2a432a90c2a42ea90b2a434a50ca9430a50ba9438a10da8434a10ca8430a10ea74389d0da74349d0fa643c990ea643e950f2543e910f244408d10a244089012c602b1802c60aad822b606ad812b602ad802b60ca982aa608a981aa604a980aa600a98629616a58529612a5842960ea588a8620a187a861ca189276229d882761e9d8727626998926622998aa56289589a5624958ba462c918aa4628918ba362c8d8aa3630898ba2632858c21634818d9f6347d8d9e634798e1d6367597bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid25 : (records 258 input25).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered25 :
    accumulate 821163894 4194304 (records 258 input25) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage25 (q : ℕ) (lo : 821163894 ≤ q) (hi : q < 825358198) :
    Reach weight (range 132) 7 q :=
  certificate 821163894 4194304 258 input25 witnessValid25 witnessCovered25 q lo hi

private def input26 : ℕ := 0x14b986423482758214f2256250ea352264fa348268db123885711550ac9027524083af3081979811cb8c18d5c60082d3023d698024b0c09756604a2b3084d598924acc49156620aaa31849518b24a8c2175260cba931455498d24a4c6125263882931a41498e1ea4c29950620c283165d418c2ca0c5965062caa831c4d4185349cc3994e618ca731661398e2e9cc5974e638ca631e61318e3098c9174c640ba631e5d31932c98c9144c604fa53067929813c94c01e4a628ea531671298a3694c7194a648c253285d29932c94c31f48608fa43027d21803e90c59c4863cd2431a6921913290c8194863cca43246121913090ca9748650ba43285921942a90c41f46614fa33147919893c8cc41e46618f2331675198a3a8cc71c46634e233206d198f348cc99946654c233286119804288c1a0446090223167d118c3c88c59e44628f2232075118f3a88c69d44644e223207111923688c79b44650d223266911943288cb1844650c223108109874084c32042638fa132079098d3c84c91d42658da13266d09963284c81f40638fa03247901913c80c81e40658ea032c7101953880cb9b40658da032a6d01983480cc194065cf1f32a78f9983a7ccc9c3e664d9f3346cf18760819820560811820360809820160801820e5e8357a0c5e82d7a0a5e8257a085e81d7a065e84d72125c84572105c83d720e5c83572155a8516a135a8496a115a8416a0f5a85d62165885562145884d62125884562185685d5a16568555a14568695219548615217548694a19528614a1c5086d421a50865421d4e8713a1b4e8693a1f4c879321d4c87d2a1e4a87d221e488851a20468851220448c141ac604b180ac600b1832b60aad822b606ad812b602ad802b60ca982aa608a981aa604a980aa618a585a9614a584a9610a583a9622a1882861ea187286249d88a76209d87a762699892662a958a25626958ba462c918aa462e8d8b2362a8d8ca2630898ba2632858c21634818d9f6347d8d9e634798e1d6367597bae75aeb1d5baa7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid26 : (records 273 input26).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered26 :
    accumulate 825358198 4194304 (records 273 input26) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage26 (q : ℕ) (lo : 825358198 ≤ q) (hi : q < 829552502) :
    Reach weight (range 132) 7 q :=
  certificate 825358198 4194304 273 input26 witnessValid26 witnessCovered26 q lo hi

private def input27 : ℕ := 0x18829582288b92229d71060ebcc58e5862482b3066151882ea8c39654614b2a31a41518130a4c49752628b2930e59498c26a4c5135263892931849498c22a4c68f52608ca831261418830a0c61750620ba831659418d28a0c8135063c92831e454183369cc41a4e614d2731e59398e2c9cc7954e644a2732051398f289cc8134e63c9a73007d31833c98c09e4c638ca631665318e3098c8174c644b263285531932a98c29f4a624ea531871298a3894c69b4a630da53166d29903494c71a4a640ca531e65298d3294ca974a650ba53265d29942c94c39e48610f243067921823c90c59d48628ea431075218a3890c81a4863cd2431a6921903290c99848644c2432c5d21942e90c99748654b243008119873e8cc31f46624f233107919873c8cc31e46634ea331875198b3a8cc79c46638e233206d198e368cc89a46640d23324651991328cc99846654ba33008511844088c02044630fa23167d11883e88c59e44640ea231e75118e3a88c91c44640e2231e7111923688ca1a44658ca232e6111963088c4a04262102130e81098f3e84c71f4263cf2131c79098d3c84c91d42658e2132e6d09953684ca1b4265cd2132e6509923e80c89f4063cfa03267901923c80cb1d40654ea032e7101963880cb9b40660d2032e78f9963c7ccc9d3e660e9f33270f999367ccd1d3c664e9e33074f1993878cd1b3c66ce1d30cc5043040ec1033040ac10230406c10130402c1003041cbd06af418bd05af414bd04af410bd03af428b909ae424b908ae420b907ae41cb906ae42cb50aad428b509ad424b508ad420b507ad42eb10b2c42ab10a2c426b1092c422b10c2b42ead0b2b42aad0a2b434a90caa430a90baa436a50d29432a50c2943aa10e28436a10d28432a10ea74389d0da743e990f2643a990fa543c95102443e910f244428d1023442891022460a11630358c09630158c01630656c155b0456c0d5b0256c055b0056c1d530654c15530454c0d530254c354b0c52c2d4b0a52c254b1250c45431050c3d430e50c493b114ec413b144cc4d33124cc592b154ac512b134ac5d231648c55231746c591b1546c65131844c5d131942c610b1a40c6cfb1a3ec6cf31a3cc70eb2f75ceb5d63ab7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid27 : (records 297 input27).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered27 :
    accumulate 829552502 4194304 (records 297 input27) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage27 (q : ℕ) (lo : 829552502 ≤ q) (hi : q < 833746806) :
    Reach weight (range 132) 7 q :=
  certificate 829552502 4194304 297 input27 witnessValid27 witnessCovered27 q lo hi

private def input28 : ℕ := 0x184ceb110a614aa1244d3aa12c5d32912e652291228522812469a91436d0899e6440462f30a21798210bcc20d5c60492d30059618a1ab0c58c5860ca2b31045598c20acc09854610baa3144d518d22a8c611546347aa3046149852ea4c6935263092931c45498e1ea4c01b50600d2830865418930a0c29850628ba831655418e26a0c69350608ea7302753981389cc31b4e610da73046d3988329cc3994e618ca731661398a309cc7974e638ba731a5d398f2a9cc7154e640a273067931893a98c31d4c630da631c65318d3298c9974c64cb263245531853c94c19e4a604f2531471298e3694c69b4a630da53166d298f3494c8194a63cca532c5d29952c94ca164a650aa53067d21843c90c61d48624ea431c71218b3890c71b48634da43226921903490c79a48634d243226521923090ca9748650ba4302811980408cc51f46624fa33107d198b3c8cc51e46624f2331079198e3a8cc69d46640e2331e71198e388cc89b46640da331e6d1993348cc91a46644d23320691992328cca98466090a23008511854088c1a0446050223187d118b3e88c51f44634f223147911903a88c79d44638ea231a75118f3888c91b44650d2232e6511963288ca994465cc2232c6111953088c5204262102130e8109864084c81f42638fa132279098e3c84c69e42648ea132c7109953884ca1c4265cda13286d09983484cb9a42648fa03227d01933c80c89e4065cea032c7501943a80cb1c40654e203306d01973680cc1a40660ca032e78f9963c7ccd1d3e664e9f33074f99a387ccc9c3e66ce1e33270f187628198a05628118a03628098a01628018a0960821820760819820560811820360809820160801820e5e8357a0c5e82d7a0a5e8257a085e81d7a155c85172135c84972115c841720f5c8596a155a8516a135a8496a115a8416a0f5a85d62165885562145884d6212588655a185685d5a16568555a1456869521954861521b528694a19528614a1d50871421b508694219508753a1c4e86d3a1f4c87932204a87d2a1e4a881221f488851a20468851220448c55828558c11630358c09630158c01630656c155b0456c0d5b0256c055b0854c1d530654c15530454c0d530d52c314b0b52c294b0952c49431150c41430f50c493b114ec5133134cc4933164ac552b144ac4d2b1748c59231548c5d1b1646c65131844c650b1842c6d031a40c6cfb1a3ec70f31b3cc70eb2f75ceb5d63ab7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid28 : (records 321 input28).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered28 :
    accumulate 833746806 4194304 (records 321 input28) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage28 (q : ℕ) (lo : 833746806 ≤ q) (hi : q < 837941110) :
    Reach weight (range 132) 7 q :=
  certificate 833746806 4194304 321 input28 witnessValid28 witnessCovered28 q lo hi

private def input29 : ℕ := 0x38751a511845c9050ebcc10f5c6245ae30a4569891cb4c114586189ac3044d618c1cb0c58d58610aab30655598230a8c31654620aaa30e55518d22a8c2185262cb2930e59498c2aa4c6925263c82931c3d498038a0c11b50614d2830469419126a0c6935063c8a83067539823a9cc19c4e608e273046d398a349cc49a4e630c2731661398d2e9cc7964e63caa73027931873a98c31d4c628e2631271318c3698c59b4c628da631c69318d3298c6194c644c263206131942e98c9174c648b2630e7d29833e94c41e4a614f253087929833c94c61d4a62cea531475298e3894c69c4a62ce2531471298e3694c69b4a630da531c69298d3494c8194a63cca53226129952c94ca164a620fa430e7d21833e90c49e4861cf2430c7921853c90c21e48630ea431675218a3a90c71c48630e2431e6d218d3690c91a48644d243206921913290c8194863cca43286121933090ca9748650ba432a59218b3e8cc49e46620f2331c75198d3a8cc81c46638e2331a711993348cc89a46650ca3326651995308cc1a1446190223068111824088c61f4462cfa23147d118e3c88c69e44630f223167911923a88c89d44640ea23267111943688c99b44648da23226d11973488cb1a44654d223286911973288cb1944654ca23286511973088c5a0426290213128109884084c3a04263cfa131c7d098d3e84c91e42644f2132079098f3c84c91d42654e2132e6d09953684ca1b42660d2132e6909983284c91f40640fa031e7d01913c80cb9d40658ea03287501973880cb1c40660da032e6d01993480cc1a40660f1f32e78f99a3a7ccc9d3e660e9f33670f99a387ccc9d3c66ce1e310c503b140cc502b1408c501b1404c500b1400c504b0410c103b040cc102b0408c101b0404c100b0400c107af41cbd06af418bd05af414bd04af410bd0b2e42ab90a2e426b9092e422b9082e41eb90bad42cb50aad428b509ad424b508ad420b50bac42cb10aac428b109ac424b10cab430ad0bab42cad0aab436a90d2a432a90c2a438a50da9434a50ca9430a50ea8438a10da8434a10ca843c9d0ea74389d0da743e990f26440950fa543c95102443e9110a34408d10a24408918ab0500b582ac608b181ac604b180ac600b183ab60cad82ab608ad81ab604ad842a60ea9832a60aa9822a61aa58629616a58529612a58928622a188286269d89276229d8a2662699892662c958aa5628958ba462c918aa462e8d8b23632898c22632858c21636818d206367d8e1e636798e1d65eeb9d6bac7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid29 : (records 332 input29).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered29 :
    accumulate 837941110 4194304 (records 332 input29) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage29 (q : ℕ) (lo : 837941110 ≤ q) (hi : q < 842135414) :
    Reach weight (range 132) 7 q :=
  certificate 837941110 4194304 332 input29 witnessValid29 witnessCovered29 q lo hi

private def input30 : ℕ := 0x69546b848953eb8438954ac46984ea843224ea0499e48a04c9f449846976e43142f22c8d791748b88082626187ae3063d718a18b8c0135a60892d30645698720b4c2905a61872d31635698328b0c113586049ac30c4961842cacc4155663092b30069518332a8c594546349aa3184d518b26a8c79054604ca93145d498a2ca4c51552624aa93184d498d24a4c21b5060cda830c69418434a0c09a50618ca831661418930a0c59750628ba831e51419026a0c7935063c928302753982389cc01c4e620da730a6d3988329cc6984e62cc273146139902e9cc7174e644b273205939922a9cc8154e63caa7322513990289cc8934e610fa63067d31853c98c49d4c618ea631471318e3498c7994c648c2631e6131942e98c9974c648ba632a5931833e94c09f4a624f2531079298b3a94c71c4a630e2531e6d298e3694c69b4a630da531e6929913294c9984a658ba532a5d29942e94ca164a624fa43107d21873e90c49e48618f2430a79218c3a90c59d48640da431a6d21913490c79a4864cca432a6121943090c99848658ba432a5d21942e90ca964860902330081198b3e8cc49f46620fa331879198a3c8cc49e46634ea3320711991368cc81b4663cda3328691995328cca194664cca332a611994308cc2214460d0a230e8111864088c2a04461102230681118e3e88c69f44630fa231c79118d3c88c91d44644ea232075118f3a88c99c44648e223227111943688c99b44648da232e6911953488cb9944654ca232e61118b4084c520426250213108109874084c91f42644fa131e7d09923c84c89e42640f2132c7509943a84c99d4265ce2132c7109953884cb9b42654da13306909923e80c89f4064cf203247901913c80cb9d40658ea032e7101963880cc1b40664d2033078f9973c7ccc9d3e66ce1f33470f99b3a78cd1d3c664e9e33670f19a3878c4b1410c503b140cc502b1408c501b1404c500b1400c50530412c1043040ec1033040ac10230406c10130402c10030420bd07af41cbd06af418bd05af414bd04af42cb90aae428b909ae424b908ae420b907ae42eb50b2d42ab50a2d426b5092d422b50c2c42eb10b2c42ab10a2c426b10d2b432ad0c2b42ead0b2b42aad0daa434a90caa430a90e29436a50d29432a50c2943aa10e28436a10d2843e9d0f2743a9d0e274369d0fa643c99102543e9510244428d1023442891022462ac140ad600b582ac608b181ac604b180ac600b1842b60ead832b60aad822b606ad842a60ea9832a60aa9822a61ca586a9618a585a9614a589a8624a188a86289d89a76249d8a2662699892662e958b2562a958a2562e918b246308d8ba3632898c22632858da0634818e1f6367d8e1e636798e1d65eeb9d6bac7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid30 : (records 355 input30).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered30 :
    accumulate 842135414 4194304 (records 355 input30) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage30 (q : ℕ) (lo : 842135414 ≤ q) (hi : q < 846329718) :
    Reach weight (range 132) 7 q :=
  certificate 842135414 4194304 355 input30 witnessValid30 witnessCovered30 q lo hi

private def input31 : ℕ := 0x1444fb2134791a71187da91b40c085a95c48d3a820e21798026b8c2135a61c8ad30645698820b4c58d5a62c62d30455618028b0c3925862082c3046159882cacc2155661ca2b31a41598e1eacc21954608caa31459518b2aa8c6935462c9aa30669498532a4c21952618c293145949892ca4c5155262ca2931e4d498d26a4c613526349293046d418136a0c41a50634ba831c59418d2ca0c81550630aa831e51418e28a0c813506409283047539813a9cc31c4e614da7314693988349cc39a4e62cca731a61398b309cc9164e640aa731e553991289cc7944e610fa630a7931833c98c51d4c618ea631871318b3898c51c4c624e2631a6d318a3698c8194c63cca63246131903098c7984c654ba632a5931942c98c39f4a618fa53127929863c94c29e4a62cea531c71298d3894c61c4a634da53246529923094ca974a60102430e7d218a3c90c41e48614f2431c71218d3890c81b4863cda431a6d21933490c89a48640d243246521913290cb1848654c243286121933090c0214660d023302811980408cc59f46628fa331879198a3c8cc49e4663cea331a751991388cc81c4663ce233206d1994348cc99a46658ca332a651994328cc99946654c233286119844288c1a1446050a23008511884088c3204461502230681118e3e88c69f44630fa231a79118c3c88c99d44648ea23227511903a88c79d4464ce223227111953688c99b44648da232e6911953488ca1a4465cca232c65118c4084c520426250213247d09913e84c99e42644f213207909963a84ca1d4264cea132c7109953884ca1c4265cda132c6d09983484c91f40644fa03287901973a80cb1d40654ea03306d01993480cd9d3e668e9f33274f99b387ccd1c3e66ce9e33274f19b3878c332412c5043140ec5033140ac50231406c50131402c50031416c10530412c1043040ec1033040ac10230406c10130402c10030420bd07af41cbd06af418bd05af414bd0bae42cb90aae428b909ae424b908ae420b90bad42cb50aad428b509ad424b508ad430b10bac42cb10aac428b109ac434ad0cab430ad0bab42cad0e2a436a90d2a432a90c2a438a50da9434a50ca943aa10e28436a10d2843e9d0f2743a9d0e2743e990f264409510a44409110a34408d10a24408918ab0504b580ad600b5832c60ab1822c606b1812c602b1802c610ad83ab60cad82ab608ad852a612a9842a60ea9832a60aa987a961ca586a9618a585a9626a18928622a18a276269d892762a998a26626998ba562c958aa562e918b246328d8c2362e8d8ca2630898da0634818e1f6367d8e1e636798e1d65eeb9d6bac7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid31 : (records 344 input31).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered31 :
    accumulate 846329718 4194304 (records 344 input31) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage31 (q : ℕ) (lo : 846329718 ≤ q) (hi : q < 850524022) :
    Reach weight (range 132) 7 q :=
  certificate 846329718 4194304 344 input31 witnessValid31 witnessCovered31 q lo hi

private def input32 : ℕ := 0xa173cb443984eb0451b4aac441d4ea8489f4ca44a9d6842d33122e7d891948b88008606042b03042d79851eb8c50e5c608a2d31045698c1cb4c3165661ca2b3104d598c24acc51256608d2a30265518530a8c616546349aa30c65498c2ea4c6945264492931c49498f20a4c01d50610e283086d418336a0c11b50614d2830869418832a0c31950614ca832055418e2aa0c894506409a8302753988389cc39c4e618e2730871398a349cc49a4e620d2731a61398f2e9cc7964e648aa732255398f2a9cc9144e644a273067d31803e98c29e4c610f263067931813c98c49d4c638da631a6d318c3698c59b4c63cd2631c6931913298c7994c638ca63226131942e98ca164c6010253147929893c94c39e4a614f2531c75298c3a94c59d4a63ce2531c71298c3894c79b4a638da531a6d29913494c79a4a64cca53246529943094c9984a658ba53008121863e90c59e48628f243127921883c90c71d48634ea43187521903890c79c48644da43206d218f3690c99a48644d243206921943290c91948644ca432a6121943090c9984861502330881198c3e8cc59f46628fa33127d198c3c8cc51e46644ea331e751992388cc89c46640e2331e711993368cc81b46654d23328691993348ccb9946654ca3328651995308cc2214460d0a23028511804288c3a04461902230881118e3e88c69f44630fa231c79118d3c88c99d44648ea23227511903a88c79d44650e223267111953688ca1b44654d2232869118c4084c5a0426290213128109923e84c89f4264cf213247909913c84c81e4265cea132c7509953a84cb9c42660da132e6d09993484cc1a42650fa032a7901943c80cb9d40658ea032a7501993680cc1b40664d2033278f99b3a7ccd1d3e664e9f33874f19b3a78cd9c3c61d92066481592046480d9202648059200648298a09628218a07628198a05628118a03628098a01628018a0b608298209608218207608198205608118203608098201608457a105e83d7a0e5e8357a0c5e82d7a0a5e85d72165c85572145c84d72125c84572175a8596a155a8516a135a8496a185885d6216588556214588695a19568615a1756871521b54869521954861521d528714a1b528694a1952875421c5086d421f4e8793a1d4e8713a1f4c87932214a8812a21488812221468811a21448c958ab0506b5812d602b5802d60cb182ac608b181ac604b180ac610ad83ab60cad82ab608ad852a612a9842a60ea9832a620a587a961ca586a9618a585a9628a189a8624a18a276269d892762a998a26626998ba562c958aa5630918ba46328d8c2362e8d8ca2630898d21636818d206387d8d9f638798e1d65eeb9d6bac7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid32 : (records 351 input32).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered32 :
    accumulate 850524022 4194304 (records 351 input32) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage32 (q : ℕ) (lo : 850524022 ≤ q) (hi : q < 854718326) :
    Reach weight (range 132) 7 q :=
  certificate 850524022 4194304 351 input32 witnessValid32 witnessCovered32 q lo hi

private def input33 : ℕ := 0x30a1e6220cfa05e230e9e5c234e22582111a65224cab821c91911d48b48082626004303001981820ac0c1935c61492e30651698128b4c1935a6089ad31241698720b4c21758614b2c3065561812ab0c3945861c92c3183d618d1cb0c60d58610c2b3065d59862aacc51456620a2b3184d598b26acc69156610caa3125d518c2ca8c5965463c9aa31a49518f20a8c11b52614d2930869498632a4c21952604ca930c61498e2aa4c7145263c92930871418636a0c29b50608da830c69418534a0c4985063cba831c5d418d2ea0c81650638b2832055419028a0c8135064492830c7539813a9cc39c4e628da730c6d3985369cc51a4e62cca73146539922e9cc8164e640aa7326513991289cc31f4c60cfa630a7931813c98c61d4c62cea63107531873a98c51c4c638da631a6d318b3698c9194c640ca631e6531933098ca174c650b263008129893e94c51e4a620f2530e79298d3a94c61d4a62cea532071298e3894c69c4a644da53206d298f3694c71b4a634da532c6129952e94c0a04862cfa43147d21893e90c39f4862cf243127921873c90c61d48640e2431e71218d3890c91b4864cd243226921943290c9994865cc2432c612181428cc0214661902330a811982408cc0a0466010233187d198a3e8cc71e46630f233167919913a8cc81d4663cea3326711992388cc89c4663ce233266d1995348cca1a4665cca332c651995328cca1946658c2330c8511844288c1a1446090a23028511894088c320446110223187d11903c88c79e44638f223267511923a88c89d44654e223267111923888cb9b44658da232a6d11933688ca9a4465cca231881098b4084c52042648fa13207d09933c84c91e42644f2132e7509963a84ca1d4265ce2132c7109983684cb9b42660d213287d01933e80c91f40658f2032a7901943c80c99e40660ea032e7501963a80cc9c40660e203326d01983680cc9a40660f1f33674f99a3a7ccd9c3e66ce9e33474f19b3878c43240ec9033240ac90232406c90132402c90032416c50531412c5043140ec5033140ac50231406c50131402c50031418c105b0414c104b0410c103b040cc102b0408c101b0424bd08af420bd07af41cbd06af418bd05af42eb90b2e42ab90a2e426b9092e422b90bad42cb50aad428b509ad430b10bac42cb10aac428b10d2b432ad0c2b438a90daa434a90caa43aa50e29436a50d29432a50ea8438a10da843e9d0f2743a9d102643e990f264429510254429110244448d10a34408d10a2464ac541ad604b580ad600b583ac60cb182ac608b181ac604b1852b612ad842b60ead832b60aad85aa614a984aa610a983aa60ca988a9620a587a961ca586a9618a58a28626a189286289d89a76249d8b2662a998a26626998ba562c958aa5632918c2462e918ca36308d8ca2630898d21636818d206387d8e9e638798e1d660ebdd73ad7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid33 : (records 374 input33).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered33 :
    accumulate 854718326 4194304 (records 374 input33) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage33 (q : ℕ) (lo : 854718326 ≤ q) (hi : q < 858912630) :
    Reach weight (range 132) 7 q :=
  certificate 854718326 4194304 374 input33 witnessValid33 witnessCovered33 q lo hi

private def input34 : ℕ := 0x24c9d62208fa15e24cd3622675a91236d48c1c6645d2af214a969244ea48004646003313082181831abcc38b5e61c4af30c49718726b4c4905a61c82d3143d69802eb0c31658614aac3124d618c22b0c60f58608c2b3125959882cacc3965663c82b31a41598632a8c09954624c2a30a61518c2ca8c59554628aaa31a51519026a8c81154604da93006d498732a4c19952618c293165d498e2ca4c59652638a293204d499124a4c81252604e2830a6d418236a0c49a5062cc2831c5d41912aa0c71550634aa830e7539853a9cc21d4e604ea7310713985389cc59b4e624da731469398f309cc8974e640ba731e5d39863e98c09f4c60cf263147531893a98c71c4c634e2631a6d31903498c7994c648c263285d318a3e94c41f4a62cf2531279298e3a94c69d4a640e2531a7129903694c79b4a648d253286529933294ca984a60902430081218a3e90c49f4861cfa431279218e3a90c69d48644e2432071218f3890c71c48648da43206d218f3690ca1a4864cd243246921913490ca9948650ca43266521973090cb1848654c24328612182428cc0a1466010a330e811986408cc2204660d023304811981408cc69f4662cfa33147d198e3c8cc61e4662cf233247519913a8cc81d4663cea3326711991388cc81c46650da33266d1995348ccb1946654ca33286519874288c1a14462902230e81118f3e88c71f44634fa231e79118e3c88c99d44644ea232c7111953888ca1c4465cda232a6d11943688cc1a4465cd2232c6911983288cb994463902131a81098c4084c5a042648fa13267909913c84cb9d42658ea132a7509973884cc9a42660d2132c7d01953e80c99f4065cf2032c7901953c80ca1e40660ea032e7501993880cc1c40668da03326d01983680cc9a40670e9e33674f19b3878c4b2410c903b240cc902b2408c901b2404c900b2400c905b1414c504b1410c503b140cc502b1408c501b1404c500b1418c105b0414c104b0410c103b040cc102b0408c1092f422bd082f41ebd072f41abd062f42eb90b2e42ab90a2e426b9092e430b50bad42cb50aad428b509ad432b10c2c42eb10b2c42ab10a2c436ad0d2b432ad0c2b43aa90e2a436a90d2a432a90ea9438a50da9434a50ca943ca10ea8438a10da843e9d0f2743a9d102643e9910a54409510a44409111234428d102344289192b1508b581ad604b580ad600b5842c60eb1832c60ab1822c606b1852b612ad842b60ead832b616a9852a612a9842a60ea988a9620a587a961ca586a9628a189a8624a18aa76289d89a76249d8b2662a998a26626998ba562c958aa5632918c2462e918ca36308d8ca2630898d21638818da063a7d8e1f63a798e1e660ebdd73ad7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid34 : (records 355 input34).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered34 :
    accumulate 858912630 4194304 (records 355 input34) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage34 (q : ℕ) (lo : 858912630 ≤ q) (hi : q < 863106934) :
    Reach weight (range 132) 7 q :=
  certificate 858912630 4194304 355 input34 witnessValid34 witnessCovered34 q lo hi

private def input35 : ℕ := 0x21638755818387560913c8958993885509b387950963a99408a20e886a06a4351b32041d898206c4c1076061c62f30255718126b8c60d5c600bad30855698528b4c50f5a6306ad30e55618928b0c612586307ac31a39618230acc01856624b2b31451598b26acc7125663482b3026d518634a8c29954604caa30c61518530a8c59754628b2a3204d518f22a8c19b52604da93006d498932a4c41952618ca931661498c2ca4c913526449a931c4d498836a0c21b50624d2831069418a32a0c41950630c283205d418f2ea0c69750644aa832055419128a0c794506489a83007939883a9cc39d4e618e2730a713987369cc69a4e62cd2731665398d309cc9974e650aa73265539883e98c39f4c614fa63087d31873c98c61d4c62cea631e6d318e3698c69b4c63cd263266531923298c9184c658ba63285d31834094c59f4a628fa53127d29873e94c61e4a62cf253127929883c94c69d4a630ea531c71298d3894c89b4a644d253286529933294cb984a650c253008521844090c0a0486010243147d21893e90c41f4862cf243147921893c90c81d48638ea431a7521903890c79c4863cda43246921953290c9994865cc2432c6121953090ca18486110a3300851988408cc2a04660d02331a7d198b3e8cc71e46648ea332275198f3a8cc99c46648e23322711995368cc99b4665cd2332c691995348cca1a4665cca332c651995328ccb984661d0a230c8511854288c1a1446250223108111864088c81f44638fa231a7d118f3c88c71e44650ea23267511923a88ca1c4465cda232c6d11943688cc1a4465cd2231c81098d4084c62042650fa13247d09913e84ca1e4264cf213247909973a84cb1d42654ea13307109973884cc9b42660da13326909963e80ca9f40650fa03267d01973c80cb1e40654f203287901983a80cd1b40664da033278f9983c7cce1d3e66ce9f33674f18964821920764819920564811920364809920164801920c6282d8a0a628258a086281d8a06628158a046280d8a0262831820b6082982096082182076081982056084d7a125e8457a105e83d7a0e5e8357a0c5e85d72165c85572145c84d72185a85d6a165a8556a145a86562185885d621658855621b568695a19568615a1d54871521b548695219548754a1c5286d4a1a5287d421e50875421c5087d3a1e4e8753a204c87d32214a8812a21488812222468851a20468851232500b982ad608b581ad604b580ad600b5842c60eb1832c60ab1822c616ad852b612ad842b60ead832b618a985aa614a984aa610a983aa622a5882961ea5872961aa58a28626a1892862a9d8a276269d8b2662a998a2662e958b25632918c246328d8c23632898d21638818da063a7d8e1f63a798e1e660ebdd73ad7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid35 : (records 357 input35).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered35 :
    accumulate 863106934 4194304 (records 357 input35) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage35 (q : ℕ) (lo : 863106934 ≤ q) (hi : q < 867301238) :
    Reach weight (range 132) 7 q :=
  certificate 863106934 4194304 357 input35 witnessValid35 witnessCovered35 q lo hi

private def input36 : ℕ := 0x20c1a68200d2658254b235823cf2454250ea354244fb522295891252b88ea35c40433030c2d79832cb8c0155c62c6ae3065569802ab4c5915a6306ad3065961872ab0c612586307ac30a61598130acc39756628aab31c49599022acc11b54608d2a30269518832a8c39954624c2a3165d518d2aa8c89354608e2930271498536a4c6165263caa931c51498738a0c21b5062cd2830e69418932a0c71750634ba831e5541823e9cc09f4e608f2730c7539843a9cc51c4e61ce273126d398c349cc59a4e640c2731e61398e309cca154e64caa73265139893e98c21f4c624f263107931853c98c69d4c630ea631675318d3898c79b4c638da631a6d318f3498c9194c648c2632c5d31952e98c2204a60d02530481298b3e94c51f4a624fa53147929893c94c79d4a638ea53207129923694ca1a4a648d2532c6529933294cb184a650c2530a8121844090c0204862cfa431679218a3c90c81c4863ce243266d21923690c89b48640da432a6921943490c99a4865cca432a6521943290c99948654c2430a851984428cc121466050a3300851989408cc4204661902330881198e3e8cc69f46630fa331e79198e3c8cc69e46630f233267519913a8cc79d46650e23326711992388ccb1b46654da33286d1997348ccb1a46654d2332e651996328cca99466250a230c85118b4088c4a04461d0223227d11903e88c79f44638fa231a7d11923c88c81e44654ea23287511933a88c91d44650e2232e6d11963688ca9b44660d2233065118e4084c62042650fa13267d09923e84ca9e42650f213267909973a84cb1d42660e213326d09983684cb1f40654fa032c7901943c80cc1d40668e203327101983880cd1b40664da033478f9993c7ccd9d3e670e9e33674f18a6482592086481d92066481592046480d9202648059200648318a0b628298a09628218a07628198a05628118a0d60831820b6082982096082182076081982056084d7a125e8457a105e83d7a0e5e8357a185c85d72165c85572145c84d72185a85d6a165a8556a145a869621958861621758859621c5686d5a1a568655a1856875521c5486d521a54865521d528714a1b528694a1f50879421d50871421f4e8793a204c8852a204a8852220488891a21468c9402e60ab5822d606b5812d602b5802d610b183ac60cb182ac608b185ab614ad84ab610ad83ab618a985aa614a984aa610a983aa622a5882961ea5872962aa18a28626a1892862c9d8aa76289d89a762e998b2662a998a2662e958b25632918c246328d8c23636858d21638818da063a7d8e1f63a798e1e660ebdd73ad7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid36 : (records 340 input36).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered36 :
    accumulate 867301238 4194304 (records 340 input36) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage36 (q : ℕ) (lo : 867301238 ≤ q) (hi : q < 871495542) :
    Reach weight (range 132) 7 q :=
  certificate 867301238 4194304 340 input36 witnessValid36 witnessCovered36 q lo hi

private def input37 : ℕ := 0xcc2958244ca458260d22562410a650240d3822861c1123cd4800c606045b03002181840cc0c08f5e61c62f30451718924b8c58e5c618a2d31445698130b0c315586308ac30669598234acc01a5660ccab30e61598330acc4965662caab31c4d599024acc712566408ab30671518436a8c09b54600daa30669518a30a8c71654640a2a30075498338a4c11c52604e293066d498136a4c79652640aa93204d49843aa0c41c50614e283106d418736a0c29b50620d283126541922ca0c8165063cb2832255419328a0c09f4e608f27312753988389cc39c4e630da73146d3989369cc69a4e634ca7322613990309cc9174e644ba73285539804098c49f4c620fa630e7d31853e98c49e4c638ea631c7131903698c79b4c634da63266931913498c9994c644ca632c6131943098cb174c6010253187d298a3e94c49f4a630f2531679298a3c94c79d4a638ea531a7529923894c81c4a63ce253266d29943494cb194a654ca53266529824290c0a1486010a43088121824090c02048630fa43167d218e3c90c59e48628f2432275218f3a90c91c48644e243207121923690ca9a48650d243266921973290ca9948650ca432e612186428cc121466010a3310811987408cc2a046630fa332079198f3c8cc71e4664cea33247519903a8cca9c46650e23324711996368cc99b4665cd2332a691998328ccb99466190a23168111913e88c81f4463cfa23247911913c88c79e44658ea232a7511943a88c99d4465ce2232c7111953888ca1c4465cda232c6d11983288c720426310213267d09923e84cb1e42654f213287909983a84cb1d42660e213326d09993484cb9f40658fa032e7901963c80ca9e40664ea033075019a3880cc9c40668da03326d019c3a7ccd9d3e670e9e316c90532412c9043240ec9033240ac90232406c90132402c90032418c505b1414c504b1410c503b140cc502b141cc106b0418c105b0414c104b0410c103b040cc109af424bd08af420bd07af41cbd06af430b90bae42cb90aae428b90cad430b50bad42cb50aad428b50d2c432b10c2c42eb10e2b436ad0d2b432ad0c2b43aa90e2a436a90d2a43aa50e29436a50fa843ca10ea8438a10fa743c9d10a64409910a54409511244429110244448d10a3464a0973015cc0173065ac156b045ac0d6b025ac056b005ac25630858c1d630658c15630c56c2d5b0a56c255b0856c1d5b0d54c31530b54c29530954c454b1052c3d4b0e52c55431450c4d43164ec553b144ec4d3b174cc5933154cc612b174ac65231848c651b1846c69131b42c690b1c40c6d031d3ec70fb1d3cc70f331760ebdd73ad7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid37 : (records 344 input37).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered37 :
    accumulate 871495542 4194304 (records 344 input37) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage37 (q : ℕ) (lo : 871495542 ≤ q) (hi : q < 875689846) :
    Reach weight (range 132) 7 q :=
  certificate 871495542 4194304 344 input37 witnessValid37 witnessCovered37 q lo hi

private def input38 : ℕ := 0x3cd1f5c2050a6562551a44e2308ba22685a11c4eb081866460c82f3063d798914bcc1175c614b2e3025971802ab8c60f5c600bad30a55698328b4c5925a6347ad30461618a26b0c29956620c2b30e61598330acc49756624b2b31455598f20acc29b54600daa31069518334a8c29954638baa31a59518f26a8c01d52610e2930671498138a4c31b52604da93006d498734a4c49952620ca931861499228a4c91352618ea830875418838a0c49b50618da831669418934a0c59950638c283245d41912ea0c81650640aa83087939823c9cc09e4e618ea73166d3990329cca174e648ba73285539932a9cc51f4c624fa630c7d318b3c98c51e4c61cf2631c75318d3a98c61d4c62cea632071318d3898c71b4c64cca632c6131834094c69e4a630f2531679298a3c94c89d4a640ea531c7529933894c99b4a648da532c6929943494cb994a658ca532a6529973094c121486010a43088121834090c61f48628fa431c79218d3c90c61e4862cf243247521913a90c99c48650da432c6921943490cb9948654ca4328652187428cc3214662102330c81198f3e8cc71f46634fa332079198e3c8cc89d46654e23328711993388ccb9b46658da332a6d1995348ccb99466250a23108511864288c91f44644fa23207d118f3e88c99e44648f223227911963a88ca1d44654e223306d11973688cb1b44660ca232081098e4084c6a042658fa13287d09933e84cb1e42650f2132e7509993884cc1c42668da13326d09983684cc9a4265cfa032c7d01953e80cb9e40658f2032a7901983a80cc9c40668da03326d019b3c7ccd1e3e664f1f33874f99c3a78c333416c90532412c9043240ec9033240ac90232406c90132402c906b1418c505b1414c504b1410c503b140cc502b141cc106b0418c105b0414c104b0410c103b0428bd09af424bd08af420bd07af41cbd06af430b90bae42cb90aae428b90cad430b50bad42cb50aad434b10cac430b10bac438ad0dab434ad0cab43aa90e2a436a90ea9438a50da943ea10f2843aa10fa743c9d10a64409910a54409511244429110244448d10a3464a017b025cc0573005cc196b055ac116b035ac096b015ac29630958c21630758c19630c56c2d5b0a56c255b0856c1d5b0d54c31530b54c29530954c454b1052c3d4b0e52c59431550c51431350c593b154ec513b174cc5933154cc652b184ac5d2b1948c61231946c611b1a44c6d0b1a42c71031e3ec74fb1c3ec74f331760ebdd73ad7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid38 : (records 326 input38).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered38 :
    accumulate 875689846 4194304 (records 326 input38) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage38 (q : ℕ) (lo : 875689846 ≤ q) (hi : q < 879884150) :
    Reach weight (range 132) 7 q :=
  certificate 875689846 4194304 326 input38 witnessValid38 witnessCovered38 q lo hi

private def input39 : ℕ := 0x81b4aac499f46a8459174454bb722491911950b08186646002b230049798420bcc38e5e61c6af3122979832eb8c3135c6288ae3085969882ab4c2155a63092d3184169872eb0c3945863892c31c45618632acc318566389ab31e45598536a8c01b54614caa31a5d51902ca8c79654638b2a31e55519028a8c694546449aa31e4d518138a4c21b52624d293146549902ea4c79652638b2931c55498d2aa4c91352600fa830675418938a0c41c50614e283146d418936a0c59a50634ca831665418a32a0c7975064caa832455419328a0c29f4e60cfa73047d39803e9cc21e4e60cf2730479398b3a9cc51d4e620ea7316713990349cc79a4e638d2731a693991329cc6994e644c2731e6139952e9cc9974e648ba73048131814098c59f4c628fa63107d318b3c98c51e4c630ea632071318d3898c81b4c648d2632c6131834294c0a14a6010a530c81298b3e94c69e4a630f2531679298a3c94c79d4a64ce253247129913894c81c4a650da53246d29963494ca9a4a650d2532e6529963294c221486010a430a8121844090c1a048630fa43167d218e3c90c69e48648ea43207521923890cb9a48654d2432a652181448cc421466110a3314811989408cc4204661902332279198f3c8cc71e46650ea3326751996388cca1c4664ce2332e6d1996368cca9b46650da3330691997348ccc194662d0a23148511894288c620446250223267d11923e88c89f44648f223227911903c88cb9d44658ea23287511953888cc1b44664d223306911983288c7a04263902131a8109963e84ca1f42658f2132a7909943c84cc1d42664e213307109973e80cb1f4065cf2032c79019a3a80cc9d40660ea033471019a3680cd9e3e670e9f33874f187668199a05668119a03668099a01668019a0b64829920964821920764819920564811920364809920e628358a0c6282d8a0a628258a086281d8a0662839820d60831820b6082982096082182145e84d7a125e8457a105e83d7a0e5e86572185c85d72165c85572145c8696a195a8616a175a8596a155a86d621a588656218588755a1c5686d5a1a568655a1d54871521b548794a1d528714a1b5287d421e50875421f4e8793a214c88132224a8852a204a8892221488812222468851a33564a057b005ec0d73025cc0573005cc196b055ac116b035ac096b015ac29630958c21630758c19630d56c315b0b56c295b0956c215b0d54c31530b54c29530954c494b1152c414b0f52c59431550c51431350c5d3b164ec553b144ec5d33164cc5533194ac612b174ac65231848c651b1846c69131b42c690b1d40c71031e3ec74fb1c3ec74f331760ebdd73ad7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid39 : (records 351 input39).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered39 :
    accumulate 879884150 4194304 (records 351 input39) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage39 (q : ℕ) (lo : 879884150 ≤ q) (hi : q < 884078454) :
    Reach weight (range 132) 7 q :=
  certificate 879884150 4194304 351 input39 witnessValid39 witnessCovered39 q lo hi


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 800192374≤q) (hi : q<884078454) :
    Reach weight (range 132) 7 q := by
  by_cases h20 : q<804386678
  · exact coverage20 q (by omega) h20
  by_cases h21 : q<808580982
  · exact coverage21 q (by omega) h21
  by_cases h22 : q<812775286
  · exact coverage22 q (by omega) h22
  by_cases h23 : q<816969590
  · exact coverage23 q (by omega) h23
  by_cases h24 : q<821163894
  · exact coverage24 q (by omega) h24
  by_cases h25 : q<825358198
  · exact coverage25 q (by omega) h25
  by_cases h26 : q<829552502
  · exact coverage26 q (by omega) h26
  by_cases h27 : q<833746806
  · exact coverage27 q (by omega) h27
  by_cases h28 : q<837941110
  · exact coverage28 q (by omega) h28
  by_cases h29 : q<842135414
  · exact coverage29 q (by omega) h29
  by_cases h30 : q<846329718
  · exact coverage30 q (by omega) h30
  by_cases h31 : q<850524022
  · exact coverage31 q (by omega) h31
  by_cases h32 : q<854718326
  · exact coverage32 q (by omega) h32
  by_cases h33 : q<858912630
  · exact coverage33 q (by omega) h33
  by_cases h34 : q<863106934
  · exact coverage34 q (by omega) h34
  by_cases h35 : q<867301238
  · exact coverage35 q (by omega) h35
  by_cases h36 : q<871495542
  · exact coverage36 q (by omega) h36
  by_cases h37 : q<875689846
  · exact coverage37 q (by omega) h37
  by_cases h38 : q<879884150
  · exact coverage38 q (by omega) h38
  exact coverage39 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
