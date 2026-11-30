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

private def caps8 : List (List (Option ℕ)) := [[none,(some 152768889),none,none,none,none,none],[none,(some 152766003),(some 152768950),none,none,none,none],[none,(some 152762274),(some 152766122),(some 152769069),none,none,none],[none,(some 152754813),(some 152762622),(some 152766470),(some 152769417),none,none],[none,(some 152743582),(some 152755356),(some 152763165),(some 152767013),(some 152769960),none],[none,(some 152730503),(some 152744748),(some 152756522),(some 152764331),(some 152768179),(some 152771126)],[none,(some 152713118),(some 152733450),(some 152747695),(some 152759469),(some 152767278),(some 152771126)],[none,(some 152684089),(some 152716966),(some 152737298),(some 152751543),(some 152763317),(some 152771126)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 152641409),(some 152691898),(some 152724775),(some 152745107),(some 152759352),(some 152771126)],[none,(some 152595492),(some 152653183),(some 152703672),(some 152736549),(some 152756881),(some 152771126)],[none,(some 152525774),(some 152609737),(some 152667428),(some 152717917),(some 152750794),(some 152771126)],[none,(some 152440224),(some 152546106),(some 152630069),(some 152687760),(some 152738249),(some 152771126)],[none,(some 152354775),(some 152473101),(some 152578983),(some 152662946),(some 152720637),(some 152771126)],[none,(some 152242972),(some 152405264),(some 152523590),(some 152629472),(some 152713435),(some 152771126)],[none,(some 152102920),(some 152300663),(some 152462955),(some 152581281),(some 152687163),(some 152771126)],[none,(some 151925457),(some 152186883),(some 152384626),(some 152546918),(some 152665244),(some 152771126)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 151662467),(some 152031339),(some 152292765),(some 152490508),(some 152652800),(some 152771126)],[none,(some 151347208),(some 151780793),(some 152149665),(some 152411091),(some 152608834),(some 152771126)],[none,(some 151040538),(some 151509500),(some 151943085),(some 152311957),(some 152573383),(some 152771126)],[none,(some 150692116),(some 151238281),(some 151707243),(some 152140828),(some 152509700),(some 152771126)],[none,(some 150365383),(some 150953542),(some 151499707),(some 151968669),(some 152402254),(some 152771126)],[none,(some 150054891),(some 150734255),(some 151322414),(some 151868579),(some 152337541),(some 152771126)],[none,(some 149404540),(some 150488476),(some 151167840),(some 151755999),(some 152302164),(some 152771126)],[none,(some 148646419),(some 149873502),(some 150957438),(some 151636802),(some 152224961),(some 152771126)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 147724770),(some 149192584),(some 150419667),(some 151503603),(some 152182967),(some 152771126)],[none,(some 146757508),(some 148312929),(some 149780743),(some 151007826),(some 152091762),(some 152771126)],[none,(some 145383187),(some 147436872),(some 148992293),(some 150460107),(some 151687190),(some 152771126)],[none,(some 144300933),(some 146467123),(some 148520808),(some 150076229),(some 151544043),(some 152771126)],[none,(some 142996461),(some 145528016),(some 147694206),(some 149747891),(some 151303312),(some 152771126)],[none,(some 141522976),(some 144464275),(some 146995830),(some 149162020),(some 151215705),(some 152771126)],[none,(some 139837579),(some 143078397),(some 146019696),(some 148551251),(some 150717441),(some 152771126)],[none,(some 138158993),(some 141891264),(some 145132082),(some 148073381),(some 150604936),(some 152771126)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 136047576),(some 140325183),(some 144057454),(some 147298272),(some 150239571),(some 152771126)],[none,(some 134107118),(some 138579131),(some 142856738),(some 146589009),(some 149829827),(some 152771126)],[none,(some 131503153),(some 137048417),(some 141520430),(some 145798037),(some 149530308),(some 152771126)],[none,(some 128962771),(some 134743971),(some 140289235),(some 144761248),(some 149038855),(some 152771126)],[none,(some 126419465),(some 132695042),(some 138476242),(some 144021506),(some 148493519),(some 152771126)],[none,(some 124162742),(some 130697072),(some 136972649),(some 142753849),(some 148299113),(some 152771126)],[none,(some 120375924),(some 128634755),(some 135169085),(some 141444662),(some 147225862),(some 152771126)],[none,(some 115617132),(some 125921188),(some 134180019),(some 140714349),(some 146989926),(some 152771126)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 110334841),(some 121398332),(some 131702388),(some 139961219),(some 146495549),(some 152771126)],[none,(some 105151841),(some 116610418),(some 127673909),(some 137977965),(some 146236796),(some 152771126)],[none,(some 99405773),(some 111686171),(some 123144748),(some 134208239),(some 144512295),(some 152771126)],[none,(some 94069568),(some 107664604),(some 119945002),(some 131403579),(some 142467070),(some 152771126)],[none,(some 90317780),(some 104373624),(some 117968660),(some 130249058),(some 141707635),(some 152771126)],[none,(some 84843246),(some 101381271),(some 115437115),(some 129032151),(some 141312549),(some 152771126)],[none,(some 78124863),(some 96301823),(some 112839848),(some 126895692),(some 140490728),(some 152771126)],[none,(some 70470467),(some 90405261),(some 108582221),(some 125120246),(some 139176090),(some 152771126)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 62248360),(some 84065503),(some 104000297),(some 122177257),(some 138715282),(some 152771126)],[none,(some 53830952),(some 76304204),(some 98121347),(some 118056141),(some 136233101),(some 152771126)],[none,(some 45838396),(some 70368977),(some 92842229),(some 114659372),(some 134594166),(some 152771126)],[none,(some 38036858),(some 64015356),(some 88545937),(some 111019189),(some 132836332),(some 152771126)],[none,(some 31245619),(some 57971652),(some 83950150),(some 108480731),(some 130953983),(some 152771126)],[none,(some 22354217),(some 53062762),(some 79788795),(some 105767293),(some 130297874),(some 152771126)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 7815494),(some 44827469),(some 75536014),(some 102262047),(some 128240545),(some 152771126)],[none,none,(some 32346075),(some 69358050),(some 100066595),(some 126792628),(some 152771126)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 19345607),(some 58324573),(some 95336548),(some 126045093),(some 152771126)],[none,none,(some 6080286),(some 46071640),(some 85050606),(some 122062581),(some 152771126)],[none,none,none,(some 36788831),(some 76780185),(some 115759151),(some 152771126)],[none,none,none,(some 31725643),(some 73800806),(some 113792160),(some 152771126)],[none,none,none,(some 20689556),(some 70704609),(some 112779772),(some 152771126)],[none,none,none,(some 1622305),(some 60680910),(some 110695963),(some 152771126)],[none,none,none,none,(some 43697468),(some 102756073),(some 152771126)],[none,none,none,none,(some 31701353),(some 93712521),(some 152771126)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 4186476),(some 66000991),(some 126410688)],[none,none,none,none,none,(some 64596173),(some 126410688)],[none,none,none,none,none,(some 61713176),(some 126410688)],[none,none,none,none,none,(some 57201054),(some 126410688)],[none,none,none,none,none,(some 50822660),(some 126410688)],[none,none,none,none,none,(some 41310214),(some 126410688)]]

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
private def input40 : ℕ := 0x105d2af13268dae11a7912d11e713aa11879c10c4ec48009626083b130445798816bcc1975c614b2e30259718a26b8c3135c60cbad30859698a26b4c2985861caac31051618c26b0c5135863092c31845618f20b0c29a56600d2b31c55598f26acc7135661cdaa30a6d518436a8c41a5462ccaa31465518c30a8c79754634b2a3225151833aa4c11d52618da93066d498e30a4c69852630c2932259498f2ca4c89452604fa83047941803ca0c39d50610ea83126d418836a0c69a50638ca832061418e30a0c69850640ba83265941853e9cc01f4e614f2730879398a3a9cc61c4e628e2731a6d398b369cc79a4e644ca731e653993309cc8984e640c2731e6139952e9cca174e650aa73068131814098c59f4c62cf2631279318e3a98c89c4c640e2631e71318e3898c89b4c63cda63286931933498c9994c65cc2632c6131824294c0214a61d02530a8129844094c1204a634fa53167d298a3e94c69e4a62cf2532075298f3a94c99c4a648e253266d29923694cb9a4a654d253286929963294ca994a6150a43088521824290c0a1486010a43108121874090c3204861502431a7d218c3e90c71e48634f2432075218f3a90c99c48644e2432c6d21953690ca1b4865cd2432a6921943490ca994860d123304891980448cc4a1466210a330c851985428cc2214662d023314811988408cc81f4663cfa331c7d198d3e8cc91e46640f233287519933a8ccb9c46658e2332a711994388cca9b46660d2332e691998328cc4a14461d0a231881118b4088c99f44648fa23227d11933c88cb9d44658ea232a7511943a88cb1c44660da23326911983488c8a04263d02131c81098d4084cb9f42658fa132e7909963c84ca1e42660ea13347109993884cc1c4265cfa032c7d01983c80cc9d4066ce2033678f99a3c7cce1d3e6219a07668199a05668119a03668099a01668019a0c6482d920a6482592086481d9206648159204648398a0d628318a0b628298a09628218a0762841820f60839820d60831820b608298209608557a145e84d7a125e8457a105e83d7a195c86172175c85972155c8696a195a8616a175a8596a1b58869621958861621d568715a1b568695a1956879521d54871521b5487d4a1e528754a1c5286d4a1f50879421d5087d3a1e4e88532204c8892a214a8812a22488852222468cd412f602bd802f606b9812e602b9802e60eb5832d60ab5822d606b5812d616b1852c612b1842c60eb186ab618ad85ab614ad84ab61ca986aa618a985aa614a984aa624a588a9620a587a962ca18aa8628a18ba762c9d8aa762e998b26632958c25632918c246328d8da2634898da1634858ea0638818f1f63a7d8e9e662ec1d7bae7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid40 : (records 353 input40).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered40 :
    accumulate 884078454 4194304 (records 353 input40) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage40 (q : ℕ) (lo : 884078454 ≤ q) (hi : q < 888272758) :
    Reach weight (range 132) 7 q :=
  certificate 884078454 4194304 353 input40 witnessValid40 witnessCovered40 q lo hi

private def input41 : ℕ := 0x30a54b4422050a84b9d46a8489b6e454e3622489a11348c88a2a5845d4ac2449559000ec8c0066461443130851718926b8c1185a618b2d3105569862ab4c5915a610cac30265618330b0c4965863c8ac3006d598730acc79356604eaa30671518038a8c29b54618d2a31065518f2ca8c71654644aaa32051519226a8c09d52600ea930c71498438a4c39b52618da931a6149912ca4c9135260cf283047941843aa0c51c50620e283166d418936a0c41b50634d2832261418d30a0c99750648ba83225d41833e9cc09f4e610f273147539893a9cc59c4e628e2732069398f349cc9984e658ba73285d39804298c2204c60d02630481318c3e98c51f4c624fa631879318b3c98c51e4c638ea63247131913898c81b4c63cda63286931963298cb984c658c263088529814294c3204a634fa53187d298e3c94c69e4a630f253267529923a94c79d4a648e2532a6d29943694cb9a4a658ca532a6529854290c221486090a43128121884090c3a04861902430a81218e3e90c69f4863cf2431c7921933a90c81d48654e243287121943690c99b4865cd2432c692182448cc0a2466250a330e851986428cc2a1466110a3314811988408cc89f46640fa331e7d198e3e8cc91e46644f2332079198f3c8cca9d46650ea3326751997388ccb1c46654e23328711997368ccb1b46654da3330691998328cc6214462d0a231085118e4088c5a04464cfa23247d11913e88c99e44648f223227911973a88cb1d44654ea23287511983688cc9a44660d223228109904084c7a04263902132e7d09963e84ca1f42658f2132a7909993a84cc1d42664e213346d09993684cc1f4065cfa033079019b3880cd1c4066cf1f33478f989668219a07668199a05668119a03668099a01668019a0c6482d920a6482592086481d920664815920e628358a0c6282d8a0a628258a0862841820f60839820d60831820b6082982165e8557a145e84d7a125e8457a105e83d7a1a5c86572185c85d72165c855721a5a8656a185a85d6a1c5886d621a588656218588755a1c5686d5a1a568655a1e54875521c5486d521f528794a1d528714a1f5087942204e87d3a1e4e88532204c8892a214a8812a22488852222468cd41af604bd80af600bd822e606b9812e602b9802e610b583ad60cb582ad608b581ad618b185ac614b184ac610b183ac61aad862b616ad852b612ad87aa61ca986aa618a985aa624a588a9620a58ba862ca18aa8628a18ba762c9d8aa762e998b26632958c25632918da2634898da1634858ea0638818f1f63a7d8e9e662ec1d7bae7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid41 : (records 339 input41).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered41 :
    accumulate 888272758 4194304 (records 339 input41) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage41 (q : ℕ) (lo : 888272758 ≤ q) (hi : q < 892467062) :
    Reach weight (range 132) 7 q :=
  certificate 888272758 4194304 339 input41 witnessValid41 witnessCovered41 q lo hi

private def input42 : ℕ := 0x58c1c60220a285a234ca45a244f215a21cf28542411a65022c7bc22651c91732d88e1d664143b23021991820ac8c2105e60882f3143179842eb8c1965c63482e30e55698728b4c6925a63092d31845698234b0c49758630a2c31651619022b0c69158600e2b30e65598730acc71756630bab31a55599126acc8125660ceaa30275518538a8c19b54630caa31665518e2ea8c79654644aaa3205551843aa4c49b52618da931269498a32a4c71852644ba932459498f2ca4c89452608f2831671418838a0c39c50624da832261418f30a0c91750654b283285941932aa0c39f4e61cf2730879398c3a9cc59d4e624ea731a6d3990349cc8994e640ca731e6539962e9cca974e650ba73008531814098c0204c630fa63127d318a3c98c79d4c638ea63247131933698c91b4c644da632c6131824294c0a14a6010a53108129844094c71f4a634fa532079298f3c94c71e4a634f253227529943894c99c4a648e2532a6d29943694c99b4a65cd2532a6929943494cb994a658ca53008921864290c2a1486110a43128121884090c3a0486150243207d218f3e90c69f4863cf2431c79218d3c90c99d48648ea43287121933890cb9b4865cd2432a6921983290c1a246605123312851988428cc3a1466190a330a85198c408cc520466250233108119913e8cc81f4663cfa33207919963a8cca9d4664cea332e711996388cca9c4665cda332c6d1999348ccc1a46660ca331885118b4288c521446250a23188111933e88c89f44650f223267911923c88cb1d44654ea23307111973888cc9b44660da23326911924084c8a04264102131e8109973e84cb9e42658f2132a79099a3884cc9c42668da132e7d019a3a80cc9d40670f1f33678f989668219a07668199a05668119a03668099a01668019a0d64831920b648299209648219207648199205648418a0f628398a0d628318a0b628298a096284582106083d820e60835820c6082d820a6085d7a165e8557a145e84d7a125e8457a105e83d7a1a5c86572185c85d72165c8696a195a8616a1c5886d621a588656218588755a1c5686d5a1a5687d521e54875521c5487d4a1e528754a1c5287d421e508813a1f4e88532204c8892a214a88d2222488852222468cd41af604bd80af600bd82ae608b981ae604b980ae600b9842d60eb5832d60ab5822d618b185ac614b184ac610b183ac61cad86ab618ad85ab614ad84ab620a987aa61ca986aa618a985aa626a58929622a58ba862ca18aa862e9d8b2762a9d8c2662e998ca5630958ca46348d8da2634898e21636858ea0638818f1f63a7d8e9e662ec1d7bae7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid42 : (records 343 input42).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered42 :
    accumulate 892467062 4194304 (records 343 input42) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage42 (q : ℕ) (lo : 892467062 ≤ q) (hi : q < 896661366) :
    Reach weight (range 132) 7 q :=
  certificate 892467062 4194304 343 input42 witnessValid42 witnessCovered42 q lo hi

private def input43 : ℕ := 0x19550bc42a246b0479f44b04c1e42ac42264ea048224ea04a9d6c4392b323875990b52c488a76246932e224a9691950b4808a646004b230619918610c4c28c606009af30049798522bcc1915e6206af3184d718a26b8c5925c610bad3125969862cb4c19a58604cac31651618c26b0c71258638aab32051598d28acc913566409ab30275518638a8c29c54618daa30a6d518734a8c7185463cbaa32459518f2aa8c81454618ea93087549813aa4c49c52620e293146d498836a4c39b52630d2931665498e30a4c61852644ba93205d49922ca4c89652640b293245149823ea0c11e50620ea831471418938a0c51b50638d2831a69419032a0c9185064cba832a5941863e9cc19f4e624f2731875398f369cc71b4e640d27324653994309cca974e650ba73048531804298c0a04c630fa631879318b3c98c51e4c644ea632075318f3a98c71d4c64ce263247131913898c79c4c64cda63246d31913698ca1a4c65cca632c6531973098ca984c6150a53088529834294c0214a61d02531c7d29903c94c79e4a638f253267529953894c99c4a658da532a6d29973494cb1a4a60112430e8521854290c1a1486050a43128121874090c32048640fa431e7d218d3e90c79e48650ea432c7121953890ca1c4864ce2432e6d21963690ca1b4865cd2430a891983448cc1224660512330089198a428cc4a1466210a331881198b408cc52046648fa33227d198f3e8cc99e46640f2332e7519943a8ccb9c46658e2332a711997368ccc9a466310a231685118e4088c6204464cfa23247d11963c88cb9d44658ea23307111983688cc9a4464d0213248109914084c8204263d02132e7d09963e84ca9f4265cf2132c7909983a84cd9c42664e213346d09983e80cc1e40668ea033671019c3c7ccd9e3e6299a09668219a07668199a05668119a03668099a01668019a0e64835920c6482d920a6482592086481d9206648418a0f628398a0d628318a0b628298a096284582106083d820e60835820c6082d82175e8597a155e8517a135e8497a115e86972195c86172175c86d6a1a5a8656a185a871621b58869621958861621d568715a1b568695a1f54879521d54871521f528794a1d5287d421e508813a224c88532204c88d2a224a8852a23488892221488891a33508bd81af604bd80af600bd82ae608b981ae604b980ae600b9842d60eb5832d60ab5822d61ab1862c616b1852c612b1842c61ead872b61aad862b616ad882a61ea9872a61aa9862a626a5892962ea18b2862aa18ba762c9d8aa7632998c2662e998ca5630958d246348d8da2634898e21636858f2063a818e2063c7d8e9f662ec1d7bae7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid43 : (records 347 input43).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered43 :
    accumulate 896661366 4194304 (records 347 input43) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage43 (q : ℕ) (lo : 896661366 ≤ q) (hi : q < 900855670) :
    Reach weight (range 132) 7 q :=
  certificate 896661366 4194304 347 input43 witnessValid43 witnessCovered43 q lo hi

private def input44 : ℕ := 0xb188d3270166922e120713ab124852aa126792aa1144dd90d34e487a56647922f2021999810accc38b606109af30049798820bcc28f5e6286af30a5d71832eb8c5155c620a2e31649718e22b8c3975a624b2d31655698e26b4c6915a63c82d30065618730b0c31858630aac31651618d26b0c21c56618d2b31861598c2eacc71656640aab32251598d28acc81356604eaa30a71518834a8c9165463caaa30875498738a4c31b52644ba93245949912ca4c89552610f2830c75418a38a0c69b5062cda83146d418e34a0c69a50640ca831a65419130a0ca9650650b283285541853e9cc49e4e61cf27316753990369cc69b4e644d2732069398f349cc9994e64cc2732a5d39864098c2204c62cfa631c79318d3c98c59e4c640ea63266d31923698cb9a4c658ca632a6531973098c0224a61d0a530c8529834294c1214a62102530c8129854094c79f4a640f2531e79298e3c94c69e4a658e253267129973694cb1b4a654da53286d29884290c221486190243207d218f3e90c81e4863cf2432a7521943a90c91d48658e2432a7121943890cb9b48650da43306921973490c32246615123308891981448cc3a1466290233247d19903e8cc99e46648f233227919963a8cca9d46658e233306d1997368ccc9a46660d2331885118e4088c62044658fa232a7d11943e88c99f4464cf223307511993888cc1c44664da23326911934084c920426450213208109973e84cb1f42660f2132e79099b3884cc9e40660f2033875019b3a80cd1d4066ce2033878f9866882d9a0a668259a086681d9a06668159a046680d9a02668059a0e64835920c6482d920a6482592086481d9211628418a0f628398a0d628318a0b628298a126084582106083d820e60835820c6085d7a165e8557a145e84d7a125e8457a1a5c86572185c86d6a1a5a8656a185a871621b588696219588755a1c5686d5a1f54879521d5487d4a1e528754a1f5087942214e8813a224c88532204c88d2a224a8852a23488892222468cd42af608bd81af604bd80af600bd832e60ab9822e606b9812e602b9802e614b584ad610b583ad60cb582ad61ab1862c616b1852c612b1882b61ead872b61aad862b616ad88aa620a987aa61ca986aa618a98a29626a5892962ea18b2862aa18ba762c9d8ca6630998ba6632958c25634918d23636898d22638858da163e818f2063a818f1f662ec1d7bae7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid44 : (records 317 input44).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered44 :
    accumulate 900855670 4194304 (records 317 input44) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage44 (q : ℕ) (lo : 900855670 ≤ q) (hi : q < 905049974) :
    Reach weight (range 132) 7 q :=
  certificate 900855670 4194304 317 input44 witnessValid44 witnessCovered44 q lo hi

private def input45 : ℕ := 0x81e46b047127643d43122ea5711e48b881066660c2b330231918716c0c0165e608a2f30c49798820bcc48f5e624bae31649718e1eb8c1185a6348ad30665618232b0c418586389ac31c49619022b0c79158608eab3006d598632acc8165663ca2b30c7551833aa8c51b5462cd2a31865518b32a8c79854644b2a3225551883aa4c31d52628e293166d498936a4c79852648ba93225d49932ca4c91652618fa83067d41813ea0c21e50608f283027941873aa0c69b50640d2832065419330a0cb1750654ba83285d41942ca0c0204e624f2731c75398f349cc9194e644ca732a613994309ccb174e6050a630e8131844098c1204c638fa631a7d318c3e98c71e4c634f263247531923898ca1b4c64cda632e6931963498cb994c654ca63008929884294c1a14a6290253128129884094c3204a640fa531c7d29913c94c79e4a638f253287529923a94cb1c4a64ce2532e6d29963694cb9a4a6111243068921814490c4a1486210a430a8521844290c520486250243207921953a90c99d48654e243287121973690ca9b48660d24330652187448cc3224660912330289198c428cc521466250a33188119923e8cc89f46650f233267919953a8cca1d46664d2333069198e4288c6a14464102231c8111963e88ca9f44650fa23267d11973c88ca1e44660ea23327111983888cc9b4464d0213248109914084cc1f4265cfa13307909973c84cd1d4266ce213347109983e80cc9e40660f2033875019b3a80ce1e3e619a20568811a20168801a20b668299a09668219a07668199a05668119a03668099a0166839920d64831920b648299209648219207648458a106283d8a0e628358a0c6282d8a126084582106083d820e60835820c6085d7a165e8557a145e84d7a125e86d721a5c86572185c8716a1b5a8696a195a8616a1d58871621b588696219588755a1c5686d5a1f54879521d5487d4a1e528754a1f5087942214e8813a224c88532204c88d2a224a8852a23488892222468d159a855ec117b035ec097b015ec017b065cc1573045cc0d73025cc05730a5ac256b085ac1d6b065ac35630c58c2d630a58c25631056c3d5b0e56c355b0c56c45531054c3d530e54c35531452c4d4b1252c5d431650c5543174ec593b194cc6133174cc652b184ac69231a46c6d131a44c710b1f40c79031d40c78fb32762ec1d7bae7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid45 : (records 315 input45).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered45 :
    accumulate 905049974 4194304 (records 315 input45) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage45 (q : ℕ) (lo : 905049974 ≤ q) (hi : q < 909244278) :
    Reach weight (range 132) 7 q :=
  certificate 905049974 4194304 315 input45 witnessValid45 witnessCovered45 q lo hi

private def input46 : ℕ := 0x5d0a65223493b21471c91850bc8108666045b230c2191811cc4c1155e6189af30849798b1cbcc60d5e62c62f30665718f22b8c70f5c61cbad31651698e26b4c7165862cb2c31c51618c28b0c6935860ceab30475598436acc31a5662cc2b31c5d59912aacc71556644a2b3007d51863aa8c29d54610eaa30675518638a8c29c5462cdaa3126d518d32a8c6195462ccaa31c6151932ca8c91654644aaa3265151833ea4c19e52600f2930875498c34a4c71852650aa930a7d41843ea0c39e50610f2831a71418e36a0c79950648c2832c5d41942ea0c9975062cf273127939873c9cc81c4e63cda731c6d3993349cc89a4e650ca7322653994309cc9984e60d0a63048531814298c0214c62102630e8131854098c2204c638fa631a7d318c3e98c79e4c638f2631a79318c3c98c91d4c644ea63267131933698ca1a4c6091253028929804494c5a04a62102530e81298e3e94c69f4a648f2532079298f3c94ca9d4a650ea53247529973894cb1c4a65cda532c6d29953694cc1a4a60d1243048921814490c022486290a430e8521864290c2a1486290243247d21913e90c79f48640f2432c7521933a90ca9c4865cda432c6d21993490cc1a48660ca430e891986448cc621466350233188119943e8cc99f46648fa33227d19943c8cc99e46648f2332a751997388ccc9b466350a23188511914088c8204463902232e7d11963e88ca9f44658f2233075119a3888cc1c446510213268109924084c8a04265cfa133675099a3a84cd1f40664f2033079019c3a80cd9d40674f1f33878f9866a821a20768819a20568811a20368809a20168801a20c6682d9a0a668259a086681d9a06668159a046680d9a0f64839920d64831920b648299209648498a11628418a0f628398a0d628318a0b6284d82126084582106083d820e60835820c6085d7a165e8557a145e84d7a125e86d721a5c86572185c8716a1b5a8696a195a8616a1d58871621b588696219588795a1d568715a1b5687d521e54875521f528794a205087d421e508853a204e88932214c88d2a224a88d2222488d1432f60abd822f606bd812f602bd802f60cb982ae608b981ae604b985ad614b584ad610b583ad60cb5872c61ab1862c616b1852c612b188ab620ad87ab61cad86ab618ad88aa620a987aa61ca986aa628a589a9624a58ba862ca18c2762e9d8ca6630998ca5630958d246368d8d23636898d2263a858e2163e818f2063a818f1f664ec5d83af7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid46 : (records 328 input46).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered46 :
    accumulate 909244278 4194304 (records 328 input46) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage46 (q : ℕ) (lo : 909244278 ≤ q) (hi : q < 913438582) :
    Reach weight (range 132) 7 q :=
  certificate 909244278 4194304 328 input46 witnessValid46 witnessCovered46 q lo hi

private def input47 : ℕ := 0x7532e1186542c11a41e10c44dc90236040c23330031918316c8c28a626008303063d818716c0c40a60604aaf30851798226bcc3125e62c72f31435798332b8c4175c624aae31c4d718e24b8c2195a628a2d32049699022b4c09c58600e2c3046d618634b0c39958628c2c31c59619028b0c7945864092c30475598932acc69856638bab31e5159883aa8c69954634c2a3265951942aa8c41c52630da93166d498a36a4c71a5263cca931a65498c32a4c8985263cc293285949932ca4ca155264ca293107d41843ca0c19e5062cea831c71418e36a0c91950644ca832065418f32a0ca9750650ba8328594182409cc51f4e624fa73107d39873e9cc59e4e638ea7320713992369cc81b4e644d27328653992329ccb984e650c2730c8531854298c1214c6250263108131874098c2204c638fa63187d31903c98c71e4c634f263267531923a98ca9b4c650da632e6931963498ca9a4c65cca632c6531804694c1a24a6091253008929894294c3a14a6190a531881298a4094c4a04a648fa53227d29903e94c89e4a640f2531e7929963a94ca9d4a650ea532e7129973694cb1b4a654da53306529854490c1a2486051243008921884290c321486310243168121894090c91f48644fa43207d21933c90c89e48640f2431e7921973a90ca9d48650ea432e7121953890cc1b4865cda4330692189448cc4224661d12330a89198c428cc99f46660e233326d1999348cc721446310a23228111904088c7a04463902231a8111973c88cb1e44664ea233075119a3888cc9c44668da23326d11944084c92042660fa13327909983c84cd1d4266ce213327d019a3c80ce9e3e619aa086881da20668815a2046880da20268805a200688319a0b668299a09668219a07668199a05668119a106483d920e64835920c6482d920a648259212628458a106283d8a0e628358a0c6284d82126084582106083d820e6083582185e85d7a165e8557a145e84d7a1c5c86d721a5c86572185c8716a1b5a8696a195a875621c5886d621a5887d5a1e568755a1c5686d5a1f54879521f528794a205087d42214e8813a234c88932214c8912a234a8892a2348889223450cbd82af608bd81af604bd80af610b983ae60cb982ae608b981ae616b5852d612b5842d60eb5872c61ab1862c616b1852c622ad882b61ead872b61aad88aa620a987aa61ca98a29626a5892962ea18b286329d8c2762e9d8ca6630998ca5636918d246368d8d23638898da263a858e2163e818f2063a818f1f664ec5d83af7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid47 : (records 333 input47).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered47 :
    accumulate 913438582 4194304 (records 333 input47) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage47 (q : ℕ) (lo : 913438582 ≤ q) (hi : q < 917632886) :
    Reach weight (range 132) 7 q :=
  certificate 913438582 4194304 333 input47 witnessValid47 witnessCovered47 q lo hi

private def input48 : ℕ := 0xd28792a9008813ad110912ab1268542912045d11340dc8f265c40433330235918118c8c388646206313163d798a1ebcc6155c628aae31a49718036b4c7125a60cdac30669618632b0c39858630b2c31e51618f26b0c89258614eab30675598638acc11c5662cd2b3166159902cacc89456608faa3027d51883aa8c31d54628e2a3146d518e34a8c89854638c2a32659519328a8c01f52604f293147549893aa4c31d52630da93126d499032a4c99652650aa93127941883ca0c31e50638e283206d419234a0c81a5063cd2832465419330a0ca97506010273167d39883e9cc39f4e628f2731a753990389cc79c4e648da73206d3994349cc99a4e648d2732a653994329ccb184e654c273286139804498c2a14c6110a63048531814298c4204c61902630a8131903e98c79f4c640f2631e79318d3c98c91d4c644ea632c7131953898c99c4c658da63286d31973498cb994c6151253088929834494c1224a6011253128529884294c3214a62d0253148129894094c89f4a640fa53247929913c94c81e4a63cf2532e7129953894cb9b4a664d253306929983294c1a3486091a43028d21844490c1a2486250a43108521874290c620486290243267d21923e90c89f48640fa43247921913c90cb9d48654ea43287521973890cc1b48660d24310891986448cc621466290a331c8119943e8cc99f46654f233267919983a8ccd1b46664da33306d1999348cc9204464502231e8111973e88ca9f4465cf2232a7911983a88cd1c44664e223326d11954084ca204264d0213307d09993c84cd1d4266ce2133279019d3c7cc3b540cd502b5408d501b5404d500b5400d504b4410d103b440cd102b4408d101b4404d100b4400d10633416cd0533412cd043340ecd033340acd083241ec9073241ac90632416c90532426c50931422c5083141ec5073141ac50631426c10930422c1083041ec1073041ac10c2f42ebd0b2f42abd0a2f426bd0e2e436b90d2e432b90c2e43ab50e2d436b50d2d432b50eac438b10dac434b10fab43cad0eab438ad0faa43ca90fa943ca510284429d102744699112644299122544695112544691112446aad1432f60abd822f606bd812f602bd842e60eb9832e60ab9822e606b9862d616b5852d612b5842d60eb5882c61eb1872c61ab1862c616b188ab620ad87ab61cad86ab622a9882a61ea9872a62aa58a29626a58c2862ea18ca76309d8ba7632998c26636918d246368d8d23638898da263a858e2163e818f20664ec5d83af7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid48 : (records 332 input48).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered48 :
    accumulate 917632886 4194304 (records 332 input48) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage48 (q : ℕ) (lo : 917632886 ≤ q) (hi : q < 921827190) :
    Reach weight (range 132) 7 q :=
  certificate 917632886 4194304 332 input48 witnessValid48 witnessCovered48 q lo hi

private def input49 : ℕ := 0x245932f1167922d11e753ac1306d3aa12e75b1104ccc810a6660c8313142d898120c0c40c60608baf30855798426bcc4115e60cd2e30865718730b8c5975c620bae31a51718c26b8c7925c604dad30a69698730b4c2985a638aad31a51698e26b4c6935a63c92d30671618436b0c51858634bac31c59618f2ab0c69558640a2c31a51619124b0c31b56620d2b31865598b32acc81756640b2b3225559803ca8c31d5462ce2a31471518838a8c59b54624daa32065518d32a8c81854648baa32a5951922ca8c9955460cfa93087949823ca4c09e5262cea931475498e36a4c69b52638d2931869498e32a4ca165264cb2930a7d418a3ca0c39e50634e283206d418f36a0c71b50634da832469419232a0ca1850650ba830085398b3c9cc51e4e640ea731c75398d3a9cc89c4e63ce273266d3992369cca9a4e64cd2732a653993329cca184e60112630e8531854298c2214c62902630e81318f3e98c71f4c634fa631a7931943a98c91d4c658e263287131963698ca9b4c650da63306931983298c1234a6051a53008d29854494c1224a60112531685298a4294c4a14a61d0a530c8529933e94c91f4a644fa531e7d29933c94c91e4a644f2532e7529973894cb1c4a654e253306929983294c2234860d1a43048d21814690c3a2486191243088921834490c122486290a431085218e4090c6a04862d0243148121923e90ca1e48648f2432e7521963a90ca9d48650ea43307121993490cc1a4862512331089198e428cc6214662d0a332081198e408cca9f46650fa332c7919953c8ccc1d46664e23330711999368cc8214463d0a231c85118d4288c9204463d02232e7d11963e88cb1e44654f223347511993a88cc1d44668e2233271119a3688cb20426550213288109934084cc9f42668f2133279099b3a84cd9c42668fa03327d019b3c80cd1e40664f2033875019b3a80ce9e3e621aa076a819aa056a811aa036a809aa016a801aa0968821a20768819a20568811a20368809a20168801a20e668359a0c6682d9a0a668259a086681d9a06668159a1164841920f64839920d64831920b648299213628498a11628418a0f628398a0d62851821360849821160841820f6083982185e85d7a165e8557a145e871721b5c86972195c8756a1c5a86d6a1a5a8656a1d58871621b5887d5a1e568755a1c5687d521e5487d4a1e528854220508853a204e88d32224c88532244a88d2a224a88d2222488d55a2875ec197b055ec117b035ec097b085cc1d73065cc1573045cc316b0b5ac296b095ac216b075ac41630f58c39630d58c31630b58c455b1056c3d5b0e56c49531154c41530f54c39531552c514b1352c65431850c5d43194ec613b194cc61331a4ac6d231a48c6d1b1a46c71131b44c750b1c42c7d031e40cc9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid49 : (records 365 input49).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered49 :
    accumulate 921827190 4194304 (records 365 input49) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage49 (q : ℕ) (lo : 921827190 ≤ q) (hi : q < 926021494) :
    Reach weight (range 132) 7 q :=
  certificate 921827190 4194304 365 input49 witnessValid49 witnessCovered49 q lo hi

private def input50 : ℕ := 0xa40a158943edc8c1b6e45913520221998618c4c1175e614aaf30251798824bcc5175c630b2e31855718038b4c01b5a61ccad30865698332b4c6165a62cb2d31851699022b4c09c58600e2c30c6d618436b0c31a5861ccac31461618e2eb0c79558618eab30475598938acc41c5661ce2b3106d598b34acc79856644bab32459599328acc91456644a2b3067d51823ea8c09f5460cf2a30479518a3aa8c31d54628e2a3186d518b36a8c79954644c2a3285d51803ea4c31e52610f293147549893aa4c39d5262ce2931471498e36a4c69b5264cc293226149952ca4c49f50620f2830e79418d3aa0c71c50640da832269419132a0ca985064cc2832a5d4183409cc1204e60102731879398b3c9cc89c4e640e273266d3996349cca9a4e64cd2732a653994329ccb184e60d1263008931884298c1a14c62d0263148131894098c3a04c63cfa631c7d318d3e98c91e4c644f2632079318e3c98c91d4c658e2632e6d31963698ca9b4c65cd263306531824694c0a34a61912530889298b4294c5214a6250a530e85298b4094c5204a64cfa53207d29933c94c91e4a644f2532e7529963a94ca1d4a65ce2532c7129983694cc9a4a660d253088d21824690c0a34862112430e8921854490c1a24862d0a431485218c4090c5a048648fa43227d21943c90c99e48648f2432e7521953a90cc1c48660da433269218b448cc5224662112330e89198e428cc62146658fa332a7d19943e8cc99f4665cf2332a7919943c8ccc1d46668e2333271199a368ccc9b466390a23268111924088c8a04465cfa232c7d11973c88cd1d4466ce223347111993888cba04265902132a8109944084c9a042668fa13327d09983e84cd1e42664f2133079099b3e80cc9f4066cf203347901896a821aa076a819aa056a811aa036a809aa016a801aa0a68825a2086881da20668815a2046880da20268805a200688399a0d668319a0b668299a09668219a07668199a126484592106483d920e64835920c6482d9213628498a11628418a0f628398a0d6285582146084d82126084582106083d82185e85d7a165e8557a145e875721c5c86d721a5c865721d5a8716a1b5a8696a195a875621c5886d621f568795a1d5687d521e5487d4a1e528854220508853a204e88d32224c8912a234a8892a23488892235568a217b075ec197b055ec117b035ec2573085cc1d73065cc1573045cc356b0c5ac2d6b0a5ac256b1158c41630f58c39630d58c31631156c415b0f56c395b1254c45531054c3d531652c554b1452c4d4b1950c61431750c653b184ec6533184cc692b1b48c69231b46c691b1c44c750b1c42c7d031e40cc9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid50 : (records 350 input50).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered50 :
    accumulate 926021494 4194304 (records 350 input50) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage50 (q : ℕ) (lo : 926021494 ≤ q) (hi : q < 930215798) :
    Reach weight (range 132) 7 q :=
  certificate 926021494 4194304 350 input50 witnessValid50 witnessCovered50 q lo hi

private def input51 : ℕ := 0x1a3ad841173cd446153ed0429c52b04c206a43943220211a18216ccc108666103b330e31918514c8c38e6260c6b130a31898520c0c48c60608baf3025d798826bcc6115e6307af30869718132b8c6965c634aae31c51718f24b8c11c5a600dad30469698c2ab4c8145a64492d30275618138b0c29b58604dac30a69618b32b0c51858638b2c3225161823aacc61a56628cab3225d59932cacc89556604faa30a7951823ca8c59d54628eaa31871518b38a8c61b5462cdaa31a65519130a8c79854650baa32a5951942aa8c31f52610fa930c7949823ca4c51d52624ea931c71498e36a4c79a52648ca932265499032a4c91852644c2932c5d49942ea4ca16526010283167941893ca0c39e50640e2831e71418d38a0c81b5063cda831c6d419432a0cb9850658c2832a61419430a0cb17506050a7300853984409cc1204e6010273187d398a3e9cc71e4e63cea731c753991389cc81c4e63ce273246d3991369cca1a4e64cd2732e653995329cc1a24c6091263028931804498c4214c61d0a630c8531854298c5a04c62102630e8131923e98c89f4c640fa631e7d31923c98c81e4c63cf2632c7531943a98cb1c4c654e2632c6d31953698cc1a4c660ca63009129844694c1a34a6051a53008d29864494c2a24a6111253068929814494c6214a6290a53128529884294c7204a6350253267d29923e94ca1e4a64cf253247929973a94cb1d4a660e2532e7129983694cc9a4a6151a43088d21834690c1234861d12430a8921844490c621486250a431c81218d4090c99f48648fa432a7921953a90cc1c48660da433269218b448cc4a24662112330e89198c428cc8a04664102331e81198e408cc6a04665cfa332e7919963c8cca9e46650f2333275199a388ccc1c46668da33326d19914288c7a14464d0223248111914088c8204465cfa232c7d11983c88cb9e44668ea23327511974084cb20426550213288109983e84cd1e42664f2133875099b3a84cd9f40668f203387501896a821aa076a819aa056a811aa036a809aa016a801aa0b68829a20968821a20768819a20568811a20368809a201688399a0d668319a0b668299a09668219a0766849921164841920f64839920d6483192146284d8a12628458a106283d8a0e62859821560851821360849821160841820f608657a185e85d7a165e8557a145e875721c5c86d721a5c865721d5a8716a1b5a8696a1e58875621c5886d621f568795a1d5687d521e548814a1f528794a215088142224e8853a204e88d32224c8912a234a8892a23488d55a2885ec1d7b065ec157b045ec2973095cc2173075cc1973055cc356b0c5ac2d6b0a5ac256b1158c41630f58c39630d58c495b1156c415b0f56c395b1254c45531054c594b1552c514b1352c65431850c653b184ec6533184cc692b1b48c69231b46c691b1d44c71131e42c750b1c42c7d031e40cc9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid51 : (records 376 input51).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered51 :
    accumulate 930215798 4194304 (records 376 input51) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage51 (q : ℕ) (lo : 930215798 ≤ q) (hi : q < 934410102) :
    Reach weight (range 132) 7 q :=
  certificate 930215798 4194304 376 input51 witnessValid51 witnessCovered51 q lo hi

private def input52 : ℕ := 0xc9a86224cfb820009a9830cd0c18a666104b33023d91851cc4c1116062473030c3981871ac0c2175e614b2f30e51798528bcc4935e63482f31441798336b8c2995c62cbae31c55718d2ab8c7135c64092e3086d698334b4c4995a61ccad30e61698e2ab4c8125a60ceac30075618538b0c31a5861ccac31a61618b30b0c79758648a2c32051619126b0c01e56620eab30a75598b32acc6985664cbab3245d59863ea8c29f54608faa3027d51863ca8c11e54620eaa31671518a38a8c71b54634daa32069518e34a8c89954644c2a3206151962ea8ca1554614fa93087d49833ea4c11f5261cf2931875498e38a4c71b52634da93186d499130a4ca9752650ba930081418b3ea0c51f5062cf283147941893ca0c71d50634ea832071418e38a0c91b50640da832269419432a0c9195065cc28308853980429cc3a04e60d0273167d398e3c9cc81c4e65cd2732a693994349ccb994e654ca7328653997309cc0234c60d1263008931884298c3a14c6190a631681318a4098c4a04c6210263247d31913e98c91e4c644f2632079318f3c98cb1d4c650ea63267531973898cb1c4c654e2632e6d31963698cc9a4c660d2630a8d29844694c0a34a61912530a8929844494c6214a6290a531c81298c4094c5a04a648fa53227d29943c94c91e4a654ea532e7129864690c2a34860d1a43048d21814690c4224861d12430c8921854490c6214863d02431c81218d4090c62048654fa43287d21933e90c91f48658f2432e7521983890cc9b48664d2431689198a448cc422466410a331e85198e428cc9204664502331e8119973e8ccb1f46650fa332e7919963c8cca9e46664ea333075199a388ccc9c46668da33326d19924288c8214463d0a23248111914088cc1f44668ea233275119b3888cd1c4465d02132c8109954084ca2042668fa13327d099a3c84cc9e42670ea13387d019b3e80cd1f40670f2033679018a6a825aa086a81daa066a815aa046a80daa026a805aa006a82da20a68825a2086881da20668815a2046880da20268805a20e668359a0c6682d9a0a668259a086684d92126484592106483d920e64835920c648558a146284d8a12628458a106283d8a166085582146084d82126084582106083d82195e8617a175e8597a155e875721c5c86d721a5c865721d5a8716a1b5a8696a1f58879621d58871621b5887d5a1e568755a205487d521e548814a1f528854220508893a214e8813a244c88d32224c8912a234a88d2235568a0183085ec1d7b065ec157b045ec2973095cc2173075cc19730d5ac316b0b5ac296b095ac45631058c3d630e58c35631256c455b1056c3d5b1354c49531154c594b1552c514b1950c6143194ec613b194cc692b1b48c69231c46c6d1b1d44c71131f42c790b1d42c7d031e40cc9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid52 : (records 366 input52).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered52 :
    accumulate 934410102 4194304 (records 366 input52) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage52 (q : ℕ) (lo : 934410102 ≤ q) (hi : q < 938604406) :
    Reach weight (range 132) 7 q :=
  certificate 934410102 4194304 366 input52 witnessValid52 witnessCovered52 q lo hi

private def input53 : ℕ := 0x20ba86023cf235a2092255820423430c21998120c8c2126060c9303064581812ebcc2165e62c9af31c41798c20bcc21a5c618cae30865719124b8c09c5a620d2d31065698b30b4c8165a63cb2d32251699226b4c8935a604eac30671618238b0c09c58624dac3086d618336b0c59958628cac31265618d30b0c618586489ac3007d59863aacc29d56630dab3166d598a36acc41b56638d2b31669599130acc81856650aab30e7d51863ea8c29f5460cfaa30679518c3aa8c69c54630e2a31671518a38a8c71b54640d2a32465519330a8c91854658baa3285d51883ea4c31f52614fa93127949883ca4c31e52614f2931675498d38a4c71b52634da932665499430a4c91852654b2930881418240a0c0a0506010283147d41893ea0c61e50628f283127941883ca0c71d50640e283246d419036a0c79b5064cd2832269419332a0cb1850650c28308853983429cc1214e61d02730c81398e3e9cc69f4e62cfa731a7939923a9cc81d4e644e273286d3997349cca1a4e65cca732c653995329cc0234c6151263088931834498c1224c6051263008931884298c3a14c6190a631881318b4098c5204c6250263227d318f3e98c99e4c648f2632079318f3c98cb9d4c658ea63287531973698cb1b4c664d263029129804894c2a34a6091a53028d29894494c4224a61d12530c8929854494c2224a62d0a531485298d4094c6204a650fa53247d29963c94ca9e4a650f253267929973a94cb1d4a660e253326d29983694c323486151a43088d21834690c123486251243108921864490c2a2486350a43148521904090c72048658fa432a7d21943e90c99f4865cf2432a7921943c90c99e48660ea43306d21993490c6224662d123314891990428cc7a1466390a331a851990408cc7a04665cfa332c7d19973c8cca9e46668ea33327519983a8ccd1c46664e233346d19924288c8a1446410a23288111934088c920446450223327911983c88cd9d44668ea233275119b3888cba04265902132a81099a3e84cd9e42668f2133279099c3a84ce1f4066cfa033879019b3c80c5b5414d504b5410d503b540cd502b5408d501b5404d500b5400d50634416d10534412d1043440ed1033440ad10234406d1083341ecd073341acd0633416cd0533412cd09b2424c908b2420c907b241cc906b242cc50ab1428c509b1424c508b1420c507b142ec10b3042ac10a30426c10930422c10830434bd0caf430bd0baf42cbd0eae438b90dae434b90ead438b50dad43eb10f2c43ab10e2c43ead0f2b440a90faa43ca91029442a110284449d10a74409d12a64489911a64449912254469511a446aa05830060c297b095ec217b075ec197b055ec2d730a5cc2573085cc1d73065cc396b0d5ac316b0b5ac296b1158c41630f58c39631256c455b1056c4d531254c45531752c594b1552c514b1950c6143194ec613b1b4ac692b1b48c711b1b46c75131c44c7d0b1e42c750b1f40cc9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid53 : (records 381 input53).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered53 :
    accumulate 938604406 4194304 (records 381 input53) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage53 (q : ℕ) (lo : 938604406 ≤ q) (hi : q < 942798710) :
    Reach weight (range 132) 7 q :=
  certificate 938604406 4194304 381 input53 witnessValid53 witnessCovered53 q lo hi

private def input54 : ℕ := 0x4cda26024cb2a562450a75423c83d2145de11a3cd88d26624103b430035998114ccc388666008b23044589821ec4c50d6262c63130645818222c0c290606147b030c5d798a24bcc5915e614dae30869718632b8c6965c638aae31c5171823ab4c7165a63caad30a75618738b0c29c58610e2c30c6d618d30b0c91658608fab3107559853aacc59c56628e2b31271598d34acc61a5663ccab31c65599130acca9656614faa3067d51823ea8c09f54614f2a30879518b3aa8c51d54638e2a31871518f36a8c61b54644d2a32069519330a8c91854654baa3285d51873ea4c31f52624f2930c79498d3aa4c59d52638e2931e6d498e36a4c91a5264cca932465499032a4c9985261102830081418b3ea0c49f50630f2831279418f3aa0c71d50640e283266d419236a0c89b50640da831e6d419434a0c91a50658ca832a65419432a0c9995065cc2830a853984429cc1214e61d02730881398d3e9cc61f4e63cf2731c7939923a9cc89d4e640ea731e753994389cc91c4e650da732a693994349ccb994e654ca73028d31854498c2224c60d1263048931804498c5a14c6290a63108531874298c6204c62d0263267d31923e98c89f4c640fa631e7d31933c98c89e4c658ea632a7531963898ca9c4c660da63326931814894c0244a6191a53088d29834694c1234a6011a53108929864494c2a24a6350a531e81298c4094cb1f4a654fa532c7929953c94c99e4a660ea532e7529993894cc9b4a6211a430e8d21864690c2a3486111a43068d21824690c4224861d12430c89218e4290c5a14864102431e81218e4090c6a048658fa432a7d21943e90c99f4865cf2432c7921953c90ca1e48660ea43347121993890cc1c48668da43326d218c448cc5a2466410a331c85198d428cc9204664502332081198f408ccb9f46654fa332e7919963c8ccd1d46664ea333075199b388ccd1c46664e233346d19934288c921446450a232085118f4288ca204464d0223248111983e88cc1e4466cea233475119b3888cba04265902132a81099b3e84cd1f4266cf2133479099c3e80cd9f40674f2033879019b3c80c5b5414d504b5410d503b540cd502b5408d501b5404d500b5418d105b4414d104b4410d103b440cd102b4408d1083341ecd073341acd0633416cd0533426c90932422c9083241ec9073241ac90b3142ac50a31426c50931422c5083141ec50bb042cc10ab0428c109b0424c108b0434bd0caf430bd0baf43ab90e2e436b90d2e43ab50e2d436b50fac43cb10eac438b10fab43cad102a43ea910a9440a510a8440a111274429d12a64489911a64449912254469511a446aa09830160c01830a5ec257b085ec1d7b065ec31730b5cc2973095cc2173075cc3d6b0e5ac356b0c5ac2d6b1158c41630f58c39631356c495b1156c51531354c49531752c594b1552c65431850c653b184ec69331b4ac692b1c48c6d231c46c6d1b1d44c71131f42c790b1d42cc9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid54 : (records 379 input54).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered54 :
    accumulate 942798710 4194304 (records 379 input54) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage54 (q : ℕ) (lo : 942798710 ≤ q) (hi : q < 946993014) :
    Reach weight (range 132) 7 q :=
  certificate 942798710 4194304 379 input54 witnessValid54 witnessCovered54 q lo hi

private def input55 : ℕ := 0xba34ca4489674434f3922491b10d52cc8ca564435531220ad81204cc0800b686083b430435998118ccc388666144333083d918816c8c2926262873131035898026c0c392606049303124181891cc0c0195e600c2f30859798928bcc4145e618a2f30671718138b8c21b5c60cdae3026d718934b8c7965c63ca2e3204d71823ab4c01d5a610dad30e65698a30b4c7175a644aad32055699128b4c9135a600f2c30c7561853ab0c19d58608eac30275618b34b0c9175864ca2c3067d59823eacc21e56608f2b3127559873aacc29d56628e2b3166d598a36acc61a56638cab32061598f30acc99756648bab3285559873ea8c31f54624f2a30a79518c3aa8c51d54638e2a31a71518f36a8c69b54640d2a31e69519332a8ca1854650baa3008149873ea4c29f52628f2930e79498e3aa4c69d5262cea931e71498e38a4c81b5263cda931c6d499134a4c91952658c293266149962ea4c0215061502830881418040a0c59f50628fa831a79418b3ca0c51e50640ea832471419038a0c91b50644da83206d419534a0c99a5065cca832c65419532a0ca195065cc2832c61419530a0c3214e60d0a7302853989409cc4204e61d02730a813984409cc79f4e634fa73187d398d3c9cc89d4e650e27326713996369cca9b4e650da732e693995349ccc194e65cca73068d31804698c3a24c61112630689318b4298c4a14c6210a630e85318d4098c5a04c6290263267d31923e98c89f4c64cf263247931913c98cb9d4c658ea63307131983498c2244a60d2253049129814894c0244a6191a53048d298a4494c4a24a61912531c85298c4294c5a14a64102531e8129963e94ca9f4a650fa53267d29973c94cb1e4a654f253307529973a94cc9c4a660da53108d21874690c323486151a43088d218b4490c522486251243108921874490c721486350a432281218e4090c6a04865cfa432c7d21943e90cb9e48658f2432a7921943c90cc9d48660ea43347121993890cd1b4863512331889198b448cc522466450a332085198f428cc7214664d023324811991408cc82046660fa332e7d19983c8ccb9e46668ea333275199b388ccd1c466490a23228511964088caa0446510223327d11983e88cc9e44670ea233675119a3a88cd9c4466102132e8109964084cd9f42670f2133679099a3c84ce9f40670fa03367d019d3c80ce1e4066cf20318d505b5414d504b5410d503b540cd502b5408d501b5418d105b4414d104b4410d103b440cd102b4422cd083341ecd073341acd0633416cd0533428c909b2424c908b2420c907b241cc906b242ec50b3142ac50a31426c50931422c5083142ec10b3042ac10a30426c10930422c10d2f432bd0c2f42ebd0eae438b90dae43cb50ead438b50dad43eb10f2c43ab10fab43cad102a442a51029442a110284469d11274429d12a64489911a64449912254469501b0604c180b0600c185af614bd84af610bd83af60cbd862e616b9852e612b9842e60eb9882d61eb5872d61ab5862d616b5892c622b1882c61eb1872c626ad892b622ad8a2a626a9892a62ea58b2962aa58ca8630a18ca76309d8d26636958d25638918da46388d8ea2638898fa163c858ea1666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid55 : (records 409 input55).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered55 :
    accumulate 946993014 4194304 (records 409 input55) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage55 (q : ℕ) (lo : 946993014 ≤ q) (hi : q < 951187318) :
    Reach weight (range 132) 7 q :=
  certificate 946993014 4194304 409 input55 witnessValid55 witnessCovered55 q lo hi

private def input56 : ℕ := 0x5209d988c408588993c95508d2ef08c9d704411b722ea971010cd0c18b666047b230c35918c1cc0c50d60608c2f3105d79882cbcc3945e6388af31a45798e1ebcc09c5c618dae30a6d718336b8c11b5c634b2e3244d71823ab4c21c5a618dad3086d698336b4c39a5a628cad31a61698c30b4c8955a644a2d31e5169803cb0c11d58618e2c3126d618c32b0c59958640c2c31c6161922eb0c91658648aac3225561863aacc61c56634dab31e65599130acc81856654bab3285d59932eacca1656614faa31479518d3aa8c51d5463ce2a31a71518c38a8c79b54648d2a32665519232a8c81954654c2a32c5d518140a4c02052624fa931679498a3ca4c39e52638ea932071498f38a4c71b52644d2932069499432a4c99952658c2932861499330a4c121506050a830085418440a0c120506010283147d418e3ca0c69e5062cf2832275418e3aa0c99c50648e2832071419634a0ca9a50650d2832e65419632a0ca995065cc2832c614180449cc3214e6150a7308853982429cc4a04e62102730e813985409cc81f4e63cfa731c7d398d3e9cc79e4e634f273267539923a9ccb1c4e654e27328713996369ccb9a4e654d27330653997329cc1a34c6091a63028d31804698c3224c61512630689318c4298c5a14c6250a631c81318c4098c91f4c64cf263247931973a98cb1d4c65ce263089129824894c0a44a60122530a8d298b4494c5224a62512530e89298d4294c6214a62d0a53228129904094c7a04a63902532e7d29963e94cb9e4a654f253287929983a94cd1c4a664e253326d29894690c4234861d1a430c8d21854690c2234862d1243148921894490c7a1486390a431a85218c4290c9204864502432c7d21953e90ca1f4865cf2432c7921953c90ca1e48664ea433075219a3890cc9c48668da43326d218e448cc6a246631123316891992428cc8a1466410a331e851992408ccc1f4665cfa33307919973c8ccd1d46664ea333671199a388cc9a1446490a23228511964088ca204464d0223327d119a3c88cc9e44670ea233675119b3888cc204265d0213387d099b3e84cd1f42670f2133679099d3e80ce1f4066cfa033a79019c3c80c635416d50535412d5043540ed5033540ad5023541cd106b4418d105b4414d104b4410d103b440cd10933422cd083341ecd073341acd0633416cd0a32426c90932422c9083241ec90bb142cc50ab1428c509b1424c508b142ec10b3042ac10a30426c10930434bd0caf430bd0eae438b90dae43eb50f2d43ab50e2d436b50fac43cb10eac43ead0f2b442a9102a442a51029444a110a8440a111a74449d10a744a9912264469911264489501b0604c180b0600c185af614bd84af610bd83af61ab9862e616b9852e612b9842e60eb9882d61eb5872d61ab5862d624b188ac620b187ac628ad89ab624ad8a2a626a9892a62ea58b2962aa58ca8630a18ca7634998da5634958e24636918ea36388d8f2263a898e2263e858f21666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid56 : (records 381 input56).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered56 :
    accumulate 951187318 4194304 (records 381 input56) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage56 (q : ℕ) (lo : 951187318 ≤ q) (hi : q < 955381622) :
    Reach weight (range 132) 7 q :=
  certificate 951187318 4194304 381 input56 witnessValid56 witnessCovered56 q lo hi

private def input57 : ℕ := 0xf369d708142a9588e44a150a0448d408e50d0892b5e42d6ae20821a98212d0c0876861463330451898028c4c2126260c8b13044589802ec0c096606109b030e3d81891cc0c50d60604caf30065798430bcc1985e628aaf31051798d26bcc7115e614e2e30671718636b8c29b5c614d2e31465718f2ab8c7155c6489ae30875698438b4c11c5a618dad31069698734b4c9165a648aad3244d69873ab0c29d5860ceac3166d618a36b0c6195862ccac31c6161912eb0c8175864cb2c3245961942ab0c89558614fab3067d59823eacc41d5662ce2b31c6d598f34acc69a56644cab31c65599330acc89856654bab3265d59942aacc02054628faa30e7d51863ea8c49e54638eaa31675519038a8c79c54638e2a31a6d519334a8c91a54640d2a32665519530a8cb175460902930281498b3ea4c51f5261cfa930c7d498a3ca4c49e52620f2930e79498e3aa4c61d52644e2932071498f38a4c71c52648da93206d499234a4cb9852658c2932861498442a0c0215061d02830c81418440a0c71f50638f283187941923aa0c89d50640ea832671419038a0cb9a50658d2832869419732a0cb1950654ca832e614182449cc0a24e61d0a7304853987409cc3204e640fa731e7d398d3e9cc81e4e63cf273287539933a9cc91d4e644ea732c713994389ccb1b4e650da732e693998329cc0244c6151a63068d31814698c0234c61912631885318b4298c5214c6250a631c81318c4098ca9e4c650f263267931973a98cb1d4c660e2630a9129844894c1a44a6092253009129894694c4234a6191a530a8d298b4494c4a24a62112530e89298e4294c6214a64502532081298f4094c7204a658fa532e7929953c94ca1e4a664ea53347129993894cd1b4a664da53128d21884690c3a3486191a430a8d218c4490c5a24862912431e8521924090c8204863d02432e7d21963e90ca1f4865cf2432c7921953c90cd1d48664ea433075219a3890cc9c48668da431c89198d448cc622466490a332085198f428cca204664d0233228119983e8ccc1e4666cea33347519993a8ccd9c466510a23268511924288cba04465902232a8111944088cd1f44664fa23307d119a3c88cc9e44670ea233081099b3e84ce1e4266cf2133a7d019c3e80ce9e40670f20318d505b5414d504b5410d503b540cd502b541cd106b4418d105b4414d104b4410d103b440cd10933422cd083341ecd073341acd063342cc90ab2428c909b2424c908b2420c907b242ec50b3142ac50a31426c50931422c50bb042cc10ab0428c109b0436bd0d2f432bd0c2f43cb90eae438b90dae43eb50f2d43ab50e2d43eb10f2c43ab10fab43cad10aa440a910a9440a51128442a110284469d11274429d12a64489911a6448950031608c181b0604c180b0600c1862f616bd852f612bd842f60ebd86ae618b985ae614b984ae622b5882d61eb5872d61ab5892c622b1882c61eb18a2b626ad892b628a989aa624a98ba962ca58aa9632a18c28634998da5634958e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid57 : (records 391 input57).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered57 :
    accumulate 955381622 4194304 (records 391 input57) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage57 (q : ℕ) (lo : 955381622 ≤ q) (hi : q < 959575926) :
    Reach weight (range 132) 7 q :=
  certificate 955381622 4194304 391 input57 witnessValid57 witnessCovered57 q lo hi

private def input58 : ℕ := 0x2cc9d6c210ca368244b1e68234d295c26cfa8522792254c224abd2248db91c52c0800a686105b330a4191811ec8c50d646285b23045589802ac4c014626009b130e45898920c4c1195e608c2f31e4179843ab8c19c5c604e2e30c6d718536b8c8145c608ead31071698736b4c41a5a624cad31a6169912cb4c8165a64caad31e5569873ab0c31d58620e2c3166d618a36b0c71a58628d2c31a6161922cb0c89658650aac30c7d59853eacc31e56628e2b31c6d599232acc8195664cc2b3226159952eacca1756650b2b32855598240a8c0a05461cfaa30c7d518b3ca8c39e54634eaa31875518f38a8c69c54644daa3206d518f36a8c89a54650caa32a61518240a4c59f52620fa930e7d498c3ca4c59e52628f2931e75498d3aa4c61d52644e2932071498e38a4c91b52644da93206d498f36a4c89a5264cca932e61499430a4c221506090a830285418042a0c4205061d02830c81418540a0c2205060d02831c7d418c3ea0c61e5063cea832671419436a0c91b5065cd2832a69419434a0cb995060d127302893980449cc4a14e6210a730885398b409cc5204e62502732079398f3c9cca1d4e64cea7324753997389cca9c4e650e2732e6d3996369ccc1a4e65cd273306539804a98c1244c60522630a8d31844698c0a34c6011a63128931884498c3a24c61912631885318b4298ca1f4c64cfa63247d31963c98ca9e4c64cf263307531973a98cc1c4c668da63326d31983698cc9a4c6152253089129834894c1244a6251a53108d29874694c2a34a63112531689298a4494c4224a63d0a531c85298d4294c9204a64502532081298f4094cb9f4a658fa532a7d29973c94cb1e4a654f2533275299a3894cc9c4a668da53326d298b4690c523486211a430e8d21864690c6224862d12431489218e4290c6a1486490243228121904090cb9f48658fa432a7d21973c90cb1e48668ea433075219b3890cd1c48664e243346d218e448cc6a246631123326851992428cc8a1466410a331e851994408cc9a0466490233307d19993c8ccc1e4666cea33347519993a8ccd9c466550a23268511924288cba04465902232a81119a3e88cc9f44660fa233479119c3a88cd9d446610213387d099b3e84ce9e42670f2133679099d3e80ce1f40674f2031cd506b5418d505b5414d504b5410d503b540cd502b541cd106b4418d105b4414d104b4410d10933422cd083341ecd073341acd063342cc90ab2428c909b2424c908b2420c907b242ec50b3142ac50a31426c50931430c10bb042cc10ab0428c109b0436bd0d2f432bd0c2f43eb90f2e43ab90e2e436b90fad43cb50ead438b50fac43cb1102b43ead0f2b442a9102a442a51029444a110a8440a111a74449d12a64489911a64489500b1600c582b0608c181b0604c180b0600c1862f616bd852f612bd842f60ebd86ae618b985ae614b984ae622b5882d61eb5872d61ab5892c622b18a2b626ad892b62aa98a2a626a9892a62ea58b29632a18d27636998d26636958d2563a918e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid58 : (records 393 input58).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered58 :
    accumulate 959575926 4194304 (records 393 input58) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage58 (q : ℕ) (lo : 959575926 ≤ q) (hi : q < 963770230) :
    Reach weight (range 132) 7 q :=
  certificate 959575926 4194304 393 input58 witnessValid58 witnessCovered58 q lo hi

private def input59 : ℕ := 0x1c4de90c5ab8800b6a6104b530425a98018d0c30d666185333123591861ac8c116626248b13183989822ac0c09560618a3030251818526c0c49160608caf3105d79862ebcc5955e614eae30c71718538b8c21c5c624dae30a6d718b32b8c7975c638bae32459718f2cb8c9155c64ca2e3245171853ab4c19d5a600ead30e71698438b4c59a5a62ccad31a6169902eb4c9155a640aad3127561883ab0c59c58628e2c30e71618d34b0c79958638cac3245961942ab0c99558620fab30e7d59833eacc41e5661cf2b30c79598c3aacc61c56630dab32065599130acca975662cfaa3147d51883ea8c71d54634eaa31875519138a8c79c54634e2a3246d519036a8c99a5464ccaa32c61518440a4c1a0526090293187d498b3ea4c49f5262cf2931479498f3aa4c71d52634ea932471499336a4c91b52644da93206d499534a4c999526150a830885418242a0c4205061d02830a81418440a0c69f50630fa832475419338a0c91c50644e2832a6d419436a0cb9a50658d2832869419732a0ca9950611127306893981449cc0224e6250a7310853987429cc3214e6150a731681398a409cc4a04e6210273227d39903e9cc79f4e638fa732279398f3c9cca9d4e650ea732e713994389ccb9b4e660d273306539824a98c1a44c60122630e8d31864698c1a34c6091a63028d318a4498c4a24c61d12630c8931854498c7214c6310a631685318a4298c8204c6350263287d31933e98cb9e4c658f263307531993898cd1b4c664da63306d31864894c2a44a6112253049129814894c5234a6211a530e8d29864694c2a34a63112531689298a4494c4a24a6410a531e85298e4294c6a14a64902532281298f4094cb9f4a658fa532a7d29973c94cb1e4a668ea53327529993894c5a3486291a43128d21884690c3a34863512431889218b4490c8a1486410a431e85218e4290c6a14864d0243248121914090cb1f4865cf2433475219b3890cd1c48664e2432089198f448cc72246635123326851992428cc8a1466410a332c811995408cca204664d0233327d19983e8ccc1e46670ea333675199a3a8ccd9c466590a232a8511944288cba0446590223347d11993e88cd9e44668f2233875119b3a88cca04266102133a7d099c3e84cd9f42674f2133879099b3c84ce9f40674f2031cd506b5418d505b5414d504b5410d503b540cd507b441cd106b4418d105b4414d104b4410d109b3424cd08b3420cd07b341ccd06b342ec90b3242ac90a32426c90932422c9083242ec50b3142ac50a31426c50c3042ec10b3042ac10a30438bd0daf434bd0caf430bd0fae43cb90eae438b90fad43cb50ead43eb10f2c440ad0fab442a9102a442a51029444a110a84469d112744a991226446991225404c580b1600c582b0608c181b0604c180b0600c186af618bd85af614bd84af61cb986ae618b985ae614b984ae622b5882d61eb5872d61ab589ac624b188ac628ad89ab624ad8aaa628a989aa630a58ba962ca58d27636998d26638958da563a918e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid59 : (records 394 input59).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered59 :
    accumulate 963770230 4194304 (records 394 input59) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage59 (q : ℕ) (lo : 963770230 ≤ q) (hi : q < 967964534) :
    Reach weight (range 132) 7 q :=
  certificate 963770230 4194304 394 input59 witnessValid59 witnessCovered59 q lo hi


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 884078454≤q) (hi : q<967964534) :
    Reach weight (range 132) 7 q := by
  by_cases h40 : q<888272758
  · exact coverage40 q (by omega) h40
  by_cases h41 : q<892467062
  · exact coverage41 q (by omega) h41
  by_cases h42 : q<896661366
  · exact coverage42 q (by omega) h42
  by_cases h43 : q<900855670
  · exact coverage43 q (by omega) h43
  by_cases h44 : q<905049974
  · exact coverage44 q (by omega) h44
  by_cases h45 : q<909244278
  · exact coverage45 q (by omega) h45
  by_cases h46 : q<913438582
  · exact coverage46 q (by omega) h46
  by_cases h47 : q<917632886
  · exact coverage47 q (by omega) h47
  by_cases h48 : q<921827190
  · exact coverage48 q (by omega) h48
  by_cases h49 : q<926021494
  · exact coverage49 q (by omega) h49
  by_cases h50 : q<930215798
  · exact coverage50 q (by omega) h50
  by_cases h51 : q<934410102
  · exact coverage51 q (by omega) h51
  by_cases h52 : q<938604406
  · exact coverage52 q (by omega) h52
  by_cases h53 : q<942798710
  · exact coverage53 q (by omega) h53
  by_cases h54 : q<946993014
  · exact coverage54 q (by omega) h54
  by_cases h55 : q<951187318
  · exact coverage55 q (by omega) h55
  by_cases h56 : q<955381622
  · exact coverage56 q (by omega) h56
  by_cases h57 : q<959575926
  · exact coverage57 q (by omega) h57
  by_cases h58 : q<963770230
  · exact coverage58 q (by omega) h58
  exact coverage59 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
