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

private def caps8 : List (List (Option ℕ)) := [[none,(some 151409751),none,none,none,none,none],[none,(some 151406865),(some 151409812),none,none,none,none],[none,(some 151403136),(some 151406984),(some 151409931),none,none,none],[none,(some 151395675),(some 151403484),(some 151407332),(some 151410279),none,none],[none,(some 151384444),(some 151396218),(some 151404027),(some 151407875),(some 151410822),none],[none,(some 151371365),(some 151385610),(some 151397384),(some 151405193),(some 151409041),(some 151411988)],[none,(some 151353980),(some 151374312),(some 151388557),(some 151400331),(some 151408140),(some 151411988)],[none,(some 151324951),(some 151357828),(some 151378160),(some 151392405),(some 151404179),(some 151411988)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 151282271),(some 151332760),(some 151365637),(some 151385969),(some 151400214),(some 151411988)],[none,(some 151236354),(some 151294045),(some 151344534),(some 151377411),(some 151397743),(some 151411988)],[none,(some 151166636),(some 151250599),(some 151308290),(some 151358779),(some 151391656),(some 151411988)],[none,(some 151081086),(some 151186968),(some 151270931),(some 151328622),(some 151379111),(some 151411988)],[none,(some 150995637),(some 151113963),(some 151219845),(some 151303808),(some 151361499),(some 151411988)],[none,(some 150883834),(some 151046126),(some 151164452),(some 151270334),(some 151354297),(some 151411988)],[none,(some 150743782),(some 150941525),(some 151103817),(some 151222143),(some 151328025),(some 151411988)],[none,(some 150566319),(some 150827745),(some 151025488),(some 151187780),(some 151306106),(some 151411988)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 150303329),(some 150672201),(some 150933627),(some 151131370),(some 151293662),(some 151411988)],[none,(some 149988070),(some 150421655),(some 150790527),(some 151051953),(some 151249696),(some 151411988)],[none,(some 149681400),(some 150150362),(some 150583947),(some 150952819),(some 151214245),(some 151411988)],[none,(some 149332978),(some 149879143),(some 150348105),(some 150781690),(some 151150562),(some 151411988)],[none,(some 149006245),(some 149594404),(some 150140569),(some 150609531),(some 151043116),(some 151411988)],[none,(some 148695753),(some 149375117),(some 149963276),(some 150509441),(some 150978403),(some 151411988)],[none,(some 148045402),(some 149129338),(some 149808702),(some 150396861),(some 150943026),(some 151411988)],[none,(some 147287281),(some 148514364),(some 149598300),(some 150277664),(some 150865823),(some 151411988)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 146365632),(some 147833446),(some 149060529),(some 150144465),(some 150823829),(some 151411988)],[none,(some 145398370),(some 146953791),(some 148421605),(some 149648688),(some 150732624),(some 151411988)],[none,(some 144024049),(some 146077734),(some 147633155),(some 149100969),(some 150328052),(some 151411988)],[none,(some 142941795),(some 145107985),(some 147161670),(some 148717091),(some 150184905),(some 151411988)],[none,(some 141637323),(some 144168878),(some 146335068),(some 148388753),(some 149944174),(some 151411988)],[none,(some 140163838),(some 143105137),(some 145636692),(some 147802882),(some 149856567),(some 151411988)],[none,(some 138478441),(some 141719259),(some 144660558),(some 147192113),(some 149358303),(some 151411988)],[none,(some 136799855),(some 140532126),(some 143772944),(some 146714243),(some 149245798),(some 151411988)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 134688438),(some 138966045),(some 142698316),(some 145939134),(some 148880433),(some 151411988)],[none,(some 132747980),(some 137219993),(some 141497600),(some 145229871),(some 148470689),(some 151411988)],[none,(some 130144015),(some 135689279),(some 140161292),(some 144438899),(some 148171170),(some 151411988)],[none,(some 127603633),(some 133384833),(some 138930097),(some 143402110),(some 147679717),(some 151411988)],[none,(some 125060327),(some 131335904),(some 137117104),(some 142662368),(some 147134381),(some 151411988)],[none,(some 122803604),(some 129337934),(some 135613511),(some 141394711),(some 146939975),(some 151411988)],[none,(some 119016786),(some 127275617),(some 133809947),(some 140085524),(some 145866724),(some 151411988)],[none,(some 114257994),(some 124562050),(some 132820881),(some 139355211),(some 145630788),(some 151411988)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 108975703),(some 120039194),(some 130343250),(some 138602081),(some 145136411),(some 151411988)],[none,(some 103792703),(some 115251280),(some 126314771),(some 136618827),(some 144877658),(some 151411988)],[none,(some 98046635),(some 110327033),(some 121785610),(some 132849101),(some 143153157),(some 151411988)],[none,(some 92710430),(some 106305466),(some 118585864),(some 130044441),(some 141107932),(some 151411988)],[none,(some 88958642),(some 103014486),(some 116609522),(some 128889920),(some 140348497),(some 151411988)],[none,(some 83484108),(some 100022133),(some 114077977),(some 127673013),(some 139953411),(some 151411988)],[none,(some 76765725),(some 94942685),(some 111480710),(some 125536554),(some 139131590),(some 151411988)],[none,(some 69111329),(some 89046123),(some 107223083),(some 123761108),(some 137816952),(some 151411988)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 60889222),(some 82706365),(some 102641159),(some 120818119),(some 137356144),(some 151411988)],[none,(some 52471814),(some 74945066),(some 96762209),(some 116697003),(some 134873963),(some 151411988)],[none,(some 44479258),(some 69009839),(some 91483091),(some 113300234),(some 133235028),(some 151411988)],[none,(some 36677720),(some 62656218),(some 87186799),(some 109660051),(some 131477194),(some 151411988)],[none,(some 29886481),(some 56612514),(some 82591012),(some 107121593),(some 129594845),(some 151411988)],[none,(some 20995079),(some 51703624),(some 78429657),(some 104408155),(some 128938736),(some 151411988)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 6456356),(some 43468331),(some 74176876),(some 100902909),(some 126881407),(some 151411988)],[none,none,(some 30986937),(some 67998912),(some 98707457),(some 125433490),(some 151411988)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 17986469),(some 56965435),(some 93977410),(some 124685955),(some 151411988)],[none,none,(some 4721148),(some 44712502),(some 83691468),(some 120703443),(some 151411988)],[none,none,none,(some 35429693),(some 75421047),(some 114400013),(some 151411988)],[none,none,none,(some 30366505),(some 72441668),(some 112433022),(some 151411988)],[none,none,none,(some 19330418),(some 69345471),(some 111420634),(some 151411988)],[none,none,none,(some 1627346),(some 59321772),(some 109336825),(some 151411988)],[none,none,none,none,(some 43702509),(some 101396935),(some 151411988)],[none,none,none,none,(some 31839253),(some 93717562),(some 151411988)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 4021952),(some 65836467),(some 126246164)],[none,none,none,none,none,(some 64431649),(some 126246164)],[none,none,none,none,none,(some 61548652),(some 126246164)],[none,none,none,none,none,(some 57036530),(some 126246164)],[none,none,none,none,none,(some 50658136),(some 126246164)],[none,none,none,none,none,(some 41263741),(some 126246164)]]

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
private def input60 : ℕ := 0x71156bc442348bc472a6443d63024695791f50b482086a6045343142d998614ccc311646108b23005989842ac4c11562608a3130c49898922c4c41062608ab030055818628c0c29460608a303124d818724c0c5116061c8b030269798432bcc1995e608caf3145d79892cbcc5955e63c8af30a75718638b8c49b5c618dae3166571922eb8c8975c63caae3027969803cb4c31d5a610ead31271698b36b4c59a5a638cad3225d69922cb4c9155a64ca2d3047d61813eb0c01f58614f2c3027961893ab0c31d5862ce2c31471618838b0c61b58624dac32065618d32b0c91858620f2b30e7959843cacc61d56640dab31c6d599034acc79a56640cab32861599230acca97566010aa30681518040a8c59f54628faa31679518f38a8c71c54648daa3206d519434a8c91a54650caa32665519530a8c2a05261102930681498240a4c0a0526010293167d49893ea4c61e5262cf2932275498e3aa4c91c52644e293266d499236a4c89b5264cd2932c65499630a4c022506190a830885418342a0c121506010a831281418840a0c3a05061502830881418e3ea0c81e50638f2832675419438a0c99c50648e2832e6d419536a0ca1b5065cd2832c69419732a0c0234e601127312853987429cc2a14e631027316813989409cc91f4e644fa73267939923c9cc89e4e63cf2732c7539943a9cca9c4e650e2732e6d3998349ccc194e60d2a63049531814a98c0254c6112263049131814898c4234c6191a630a8d31844698c1a34c6051a631689318a4498c4224c61912631c85318d4298c8204c63d02631c8131963e98ca1f4c65cf2632c7931953c98cc1d4c668e263327131983898cd1b4c664da630e9129864894c2a44a6112253069129824894c5a34a6291a53128d29874694c3234a63112531689298a4494c8a14a6410a531e85298e4294c6a14a64d0253248129914094c8204a63d02532e7d29963e94cb9e4a658f253347529993a94cc1d4a66ce253347129993894cd1b4a62d1a43148d21894690c4234861d1a431c89218d4490c6224862d1243148921914290c8214864d0243248121914090cc1f4865cfa43307921973c90cd1d4866ce24334712190448cc7a246635123326851992428cc8a146655023328811993408ccc9f46660fa33347919993c8cce1d4666cea332c8511944288c9a14465d02232c8111954088cd9f44668fa23327d119b3c88cd1e44664f2233875119a4084cca04266102133a7d099c3e84cd9f42670f2133a7d019d3c80c73541ad50635416d50535412d5043540ed5083441ed1073441ad10634416d10534412d109b3424cd08b3420cd07b341ccd06b342ec90b3242ac90a32426c90932422c90c3142ec50b3142ac50a31426c50c3042ec10b3042ac10a30438bd0daf434bd0caf430bd0fae43cb90eae438b90fad43cb50ead43eb10f2c440ad10aa440a910a9440a511a8444a110a84489d11a74449d12a64489911a64489501b1604c580b1600c5833060ac18230606c18130602c1803061abd862f616bd852f612bd872e61ab9862e616b9852e622b5882d61eb5872d626b1892c62aad8a2b626ad892b62ca98aaa628a989aa630a58ba9634a18d27636998d26638958da563a918e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid60 : (records 417 input60).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered60 :
    accumulate 967964534 4194304 (records 417 input60) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage60 (q : ℕ) (lo : 967964534 ≤ q) (hi : q < 972158838) :
    Reach weight (range 132) 7 q :=
  certificate 967964534 4194304 417 input60 witnessValid60 witnessCovered60 q lo hi

private def input61 : ℕ := 0xa3c89908612b578902cad608f42a558934aa1488214d0c20e666087333023999811accc40b6662483231239918b1ac8c50c64604b313005989842ac4c60e62604b303005981842ac0c49260620c2f3145d798a2cbcc5955e63c92f31c4979843ab8c29c5c624dae3106d718536b8c61a5c628cae3265971912cb8c01f5a618ead30a7569833ab4c41c5a618e2d30e6d698d34b4c8185a648b2d3067d61823eb0c09f58618f2c30a7961833cb0c31d5862ce2c31471618f34b0c79958634cac3206161942eb0ca9658614fab30c79598c3aacc59d56638e2b31a71599036acc79b56644d2b32069599132acca9856654bab30085518440a8c61f5462cfaa3127d518b3ca8c51e54640eaa31e75518d3aa8c81c54648daa3226d519036a8ca1a54648d2a32c65519530a8c1a1526050a930c81498540a4c1a0526010293187d498b3ea4c69e52628f2932275498f3aa4c71d5264ce2932471499138a4c91b52658d2932a69499434a4c99a5265cca932865499730a4c0225061d0a830285418940a0c3a05061502831c7d418d3ea0c81e5063cf2831c7941913aa0ca9c5064ce2832e6d419536a0ca1b5065cd2832c69419534a0cb995060512730089398b429cc4a14e61d0a730c85398a409cc4a04e648fa73227d39903e9cc79f4e648f2732e7539943a9ccb9c4e654e2732e6d3998349ccc194e60d2a63049531814a98c2244c60d2263049131804898c4234c6191a631689318a4498c3a24c6390a63188531914098c7a04c63902631a8131973e98cb1f4c654fa63287d31973c98cb1e4c650f263327531983a98cd1c4c664e2633071319a3698c4a44a61d22530a9129844894c5234a6251a53108d29874694c7224a63512531689298a4494c8a14a6410a531e8529934094c9204a6450253208129983e94cb9f4a660f2532e79299a3a94cc9d4a66ce2533471298c4690c5a3486291a43128d21884690c722486351243188921924290c8214863d0a43248121914090cc1f4865cfa433079219b3a90cd1d48664ea433671219a3890c7a246639123328851993428cc921466450a332e811996408ccaa0466510233347d19993e8ccc1f46668f2333279199c3a8ccba1446590a23288511974088cb20446550223367d119a3e88cc9f44670f2233679119a3c88cd204266502133081099c3e84ce9e42670f2133c7d019d3e80c33641cd506b5418d505b5414d504b5410d5083441ed1073441ad10634416d10534426cd0933422cd083341ecd073341acd0bb242cc90ab2428c909b2424c908b2430c50bb142cc50ab1428c50cb0430c10bb042cc10ab0428c10e2f436bd0d2f432bd0fae43cb90eae43eb50f2d43ab50fac43cb110ab440ad10aa440a91129442a51029446a11128442a112a74489d11a74449d12a64489901b1604c580b1600c5833060ac18230606c18130602c1803061abd862f616bd852f612bd87ae61cb986ae618b985ae622b5882d61eb5872d628b189ac624b18aab628ad89ab62ca98aaa628a989aa632a58c2962ea58d286349d8da6634998e25636958ea4638918f2363a8d8e2363e898f22640858fa1666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid61 : (records 399 input61).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered61 :
    accumulate 972158838 4194304 (records 399 input61) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage61 (q : ℕ) (lo : 972158838 ≤ q) (hi : q < 976353142) :
    Reach weight (range 132) 7 q :=
  certificate 972158838 4194304 399 input61 witnessValid61 witnessCovered61 q lo hi

private def input62 : ℕ := 0x64d1e6220072c6023cc2a582591a65426d22550281132222b5710f5ab8818c6a61043530a1da98318d0c308686008b330c35998718ccc40b6661c93231041918720c8c48d64600ab130a51898624c4c01860604b3030e5581822ac0c4126062ca2f3204d798f26bcc09d5c62cdae3146d718636b8c7195c634cae31c61718d30b8c9965c60cfad3047d69823cb4c29d5a628e2d31071698836b4c61a5a640c2d31e61698e30b4c6985a648b2d3225969922ab4c19f5860cf2c30279618b3ab0c51d58630e2c31e69618f32b0c69958640c2c32a5d61952cb0ca1658650aac30e7d59883cacc71d56630eab31675598f38acc79b56640d2b31e69599332acc89956658c2b32a61599330acc02054630faa3167d518b3ca8c51e54644eaa32075518d3aa8c99c54648e2a32271519336a8cb1a5464cd2a32a65519432a8c1215261902930a81498140a4c61f52638f2931a79498c3ca4c91d52640ea932471499138a4c81c52650da93266d499236a4cb9a52654d2932865498144a0c022506210a830e85418242a0c4a05061d02830c81418f3ea0c89e50640f2831e79418e3ca0c69e50650ea83267541913aa0cb1c50654e2832671419736a0ca9b5065cd283068d3982469cc0a34e6011a730c893985449cc2224e62d0a7312853988429cc3a14e63102731681398a409cc99f4e640fa73247939913c9ccb1d4e654ea7328753996389cca9c4e65cda7332693998349cc1a54c6092a63029531804a98c2a44c60d2263029131804898c4a34c6211a630e8d31864698c6224c62d1263188531924098c7a04c65cfa632c7d31973c98cb1e4c654f263287931993a98cc1d4c664e263346d31894894c3a44a6152253188d298a4694c4a34a6211a531c89298d4494c9214a6450a53248129914094cc1f4a65cfa533079299a3a94cc9d4a66ce2533471298c4690c5a3486291a431c89218d4490c6224864d0a43248521914290c8214863d0a43288121934090c92048660fa433079219b3a90cd1d48664ea4336712191448cc8224663d12332a851994428cc9a14665d02332c811995408ccd1f46664fa33347919993c8cce1d4666cea332c8511984088cba0446590223387d119b3e88cd1f44670f2233679119a4084cca042674fa13387d099d3c84cf1f4061db2066c815b2046c80db2026c805b2006c841aa0f6a839aa0d6a831aa0b6a829aa096a845a2106883da20e68835a20c6882da20a688519a13668499a11668419a0f668399a176485992156485192136484992186285d8a16628558a146286582186085d821660855821d5e8717a1b5e8697a195e87d721e5c875721f5a8796a1f588796221568815a21548815222528854a205288d42225088542254e8913a234e8893a254c8913236508c581b1604c580b1600c5833060ac18230606c18130602c1872f61abd862f616bd852f620b987ae61cb986ae618b985ae624b588ad620b587ad61cb58a2c626b1892c62cad8aab628ad89ab62ca98aaa628a98ca9630a58ba9634a18da76349d8da6634998e2563c918ea4638918fa363c8d8ea3640898fa263c899021666ec9d8bb07

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid62 : (records 401 input62).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered62 :
    accumulate 976353142 4194304 (records 401 input62) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage62 (q : ℕ) (lo : 976353142 ≤ q) (hi : q < 980547446) :
    Reach weight (range 132) 7 q :=
  certificate 976353142 4194304 401 input62 witnessValid62 witnessCovered62 q lo hi

private def input63 : ℕ := 0xe78fb41224d52f12465d91934e48ca1704893af2040db18118d4c4096a6104b530239a18118d0c00c686085b430641998b18ccc50c66600ab230a4d918922c8c2916461c83230c41918c1cc8c2176260cbb13085989812cc4c0986061cab030e51818924c0c29a5e608d2f30865798232bcc4985e61cc2f3204579833cb8c09e5c600f2e30e75718a38b8c51b5c634c2e3205d71932cb8c9955c648aae3027d69833cb4c41d5a62ce2d30e71698c36b4c49b5a654b2d3285969922cb4ca155a64ca2d30c7d61853eb0c11f58614f2c30279618b3ab0c51d58638dac3166d618d34b0c8995864cc2c32461619130b0cb1758650bac32855618140acc02056624fab3107d59873eacc49e56638eab31a75598c3aacc79c56650cab32265599730acca9856650c2b32661598242a8c2a054630faa3167d518a3ea8c71e54634f2a32275518f3aa8c99c54648e2a32271519038a8ca1a54658caa32865519730a8c1a1526010a930a81498440a4c1a05260902931c7d498c3ea4c59f52634f293187949923aa4c89d5264ce2932471499138a4ca1b5264cda93246d499734a4ca1a5265cca932c65498344a0c1225060512830089418942a0c4215061d0a830c85418442a0c5a05062902831281418840a0c3a050640fa831e7d41923ca0c81e5063cf2832a7541943aa0c99d5065ce2832c71419538a0ca1c5065cda832c6d419536a0ca1b50660d283068d3982469cc0a34e6011a730e893986449cc2a24e60d127304893981449cc5a14e6290a731285398e409cc6a04e6310273148139933e9cca1e4e658ea732a753998389ccb9c4e660da7332693998349cc2a54c6112a63069531824a98c0a54c6112263049131894698c4234c6191a631889318b4498c5224c62512632085318e4298c6a14c6490263228131904098c7a04c65cfa632c7d31953e98ca1f4c65cf2632c7931953c98cc9d4c660ea63347131993898cd1b4c664da63129129884894c6234a6291a53128d298e4494c6a24a6311253248529904294c7a14a6510253268129924094c8a04a660fa533079299b3a94cc9d4a66ce2531a8d218c4690c5a3486291a431e89218e4490c6224864d0a43228521954090ca2048664fa43307d21993c90ce1d4866cea433475219b3890c9224664512332089198f448ccb21466550a3328851993428ccba04665902332a81199a3e8ccc9f4666cf233347919993c8cce1d4666cea332e8511964288caa1446510a23308111974088ce1f4466cfa23347d119c3c88cd9e4466902133281099d3e84ce9e42678fa0310d903b640cd902b6408d901b6404d900b6400d9083541ed5073541ad50635416d50535424d108b4420d107b441cd106b4418d105b442acd0a33426cd0933422cd083341ecd0bb242cc90ab2428c909b2432c50c3142ec50b3142ac50a31434c10cb0430c10bb042cc10ab043abd0e2f436bd0d2f432bd0fae43cb90eae43eb50f2d440b10fac43cb110ab440ad112a442a9102a444a510a9440a511a8444a112a74489d11a74449d12a6448991b28562c118b0362c098b0162c018b0760c19830560c11830360c09830f5ec397b0d5ec317b0b5ec4573105cc3d730e5cc35730c5cc496b115ac416b0f5ac51631358c49631656c555b1456c4d5b1754c59531554c51531952c614b1a50c6d3b1a4ec6d331a4cc752b1c4ac79231d48c71231f46c791b1d46c81131f44c79132042ccdd93b17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid63 : (records 436 input63).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered63 :
    accumulate 980547446 4194304 (records 436 input63) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage63 (q : ℕ) (lo : 980547446 ≤ q) (hi : q < 984741750) :
    Reach weight (range 132) 7 q :=
  certificate 980547446 4194304 436 input63 witnessValid63 witnessCovered63 q lo hi

private def input64 : ℕ := 0xa1e46b8449956b44aa152a84e9f4ca84da44aa046117e454fb924085a9184ed08f27624852b120635a98320ccc1106660483330e3d998a18ccc40c66600b3230c4d918922c8c3906462c7b23005d89842ac4c294626248b131a3d898b1ec4c31760620b3030c5981852cc0c21560620a303164d818c22c0c610606347b03046d798734bcc21a5e608d2f30269798832bcc2995e630baf3185579813eb8c01f5c60cf2e30479718a38b8c51b5c620dae31c69718e30b8c9975c648bae3285971922cb8c9955c610fad3107569873ab4c31d5a62ce2d31271699032b4ca965a64cb2d3285569932ab4c39f58618fac30a7d61833eb0c11f58604fac30879618c3ab0c71b58640d2c31e69619132b0c8195863ccac32661619130b0ca965860502b30c7d598b3cacc61d56644d2b32a65599432acc9995665cc2b30885518242a8c0a1546010aa30e81518640a8c1a05460902a3167d518e3ca8c69e54630f2a32475518f3aa8c99c54648e2a3286d519336a8cb9a54654d2a32869519432a8c2a1526110a930685498242a4c0a1526010a931281498740a4c320526110293187d498f3ca4c71e52634f293267549923aa4c89d52648e2932c6d499436a4cb1a5265cca932c65498444a0c1a25060912830289418942a0c3a1506190a830a85418442a0c5a05062902831281418840a0c91e50644f2832079418f3ca0cb1c50654e2832e6d419636a0ca9b50660d28330654180489cc1a34e6091a73028d3988449cc2a24e61112730689398c429cc5a14e6250a731c81398c409cc5a04e650fa73267d39923e9cc99e4e648f2732e7539953a9ccc1c4e664da73326939864a98c2a54c60d2a63049531814a98c3a44c61922630a9131844898c0a44c62d1a63148d31884698c3a34c6191a631889318b4498c5224c6390a631a8531934098c8a04c63d02632e7d31963e98ca9f4c660f2632e7931963c98cd1d4c664ea633075319b3898cc9c4c6252253109129874894c6234a62d1a531e89298e4494c6a24a6311253268529914294c7a14a6550253288129934094c9204a660fa53327929983c94cd9d4a66ce2531a8d218c4690c5a34864112431e89218e4490c6a24864d0a43248521964090caa0486510243327d21983e90cd1e48664f2433875219a3a90cd9c48649123322891990448cc7a2466590a3328851993428ccba0466510233347d19993e8ccd9e46668f2333279199c3a8ccba1446590a232a8511984088ce1f4466cfa233a79119c3c88cd9e4466902133281099d3e84ce9e42678fa0312d9043640ed9033640ad90236406d90136402d90036422d5083541ed5073541ad50635416d50535424d108b4420d107b441cd106b4418d10b3342acd0a33426cd0933422cd083341ecd0c3242ec90b3242ac90a32426c90cb1430c50bb142cc50ab1434c10cb0430c10bb043abd0e2f436bd0d2f43eb90f2e43eb50f2d440b10fac43cb110ab440ad112a442a9102a444a510a9446a1112844a9d12274469d112744a99122646ca01930562c118b0362c098b0162c018b0860c1d830660c15830460c0d83105ec3d7b0e5ec357b0c5ec2d7b115cc41730f5cc39730d5cc496b115ac416b1558c51631358c49631656c555b1456c5d531654c55531952c614b1b50c69431b4ec693b1b4cc752b1c4ac7d231e48c75231f46c791b1d46c81131f44c79132042ccdd93b17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid64 : (records 429 input64).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered64 :
    accumulate 984741750 4194304 (records 429 input64) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage64 (q : ℕ) (lo : 984741750 ≤ q) (hi : q < 988936054) :
    Reach weight (range 132) 7 q :=
  certificate 984741750 4194304 429 input64 witnessValid64 witnessCovered64 q lo hi

private def input65 : ℕ := 0x4b2c5c240ca95c21cf285c2451285625d0a55622d2a85425943323a91991b54bc838a6a6086b43004d998220ccc40e6662863330c4d918526c8c1936460cb3130e55898728c4c6126262493131245898a20c4c39660624ab030c55818728c0c61360600e2f3086d798734bcc4995e620caf30c65798b2ebcc5175e6449af3204d799124bcc8125e604fae3087971823cb8c09e5c630dae3166d718d32b8c9975c64caae3087d69833eb4c11f5a618f2d30679698d36b4c61b5a628dad31a65699130b4c7985a654bad32a5969883eb0c31f58614fac31279618c3ab0c69c58638dac32069619032b0c79958650c2c30881598040acc51f56620fab30e7d598c3cacc89c56640e2b3246d599036acc91a56654cab32e61599530acca185660d0aa30e81518440a8c69f54630faa3167d518e3ca8c99c54644e2a32a6d519236a8cb9a54654d2a32e65519632a8c022526190a930885498342a4c121526050a930085498840a4c3a052638fa931a7d498c3ea4c79e52638f2931a7949933aa4c91d52644ea932c6d499536a4cb9952658ca93008d418044a0c4a1506210a830e85418642a0c2a15063102831681418a40a0c4a0506210283247d41923ca0c89e50640f283287541933aa0cb9c50658e2832a71419736a0ca9b50660d28300913985469cc2234e60d1a73048d3981469cc4224e61d12730c893985449cc6214e6390273188139933e9cc91f4e654f2732e753998389ccc9a4e61d2a630c9531854a98c2254c6052a630c9131854898c2244c6291a63108d318c4498c5224c6450a632085318f4298c7214c6350a63268131924098c8a04c64102632c7d31983c98cb9e4c668ea633671318b4894c4a44a62122530e91298a4694c7a24a63912531a8929934294c9214a6450a532c8129954094ca204a64d0253327d29983e94cc9e4a660f2533875299b3a94cd1d4a66ce2531c8d218d4690c6234862d1a432089218f4490c722486351243288521934290c921486450a432e8121964090caa04865102432681219a3e90cc9f48660fa43347921993c90cc1e48670ea4336752193448cc8a24664112331e891997428ccb21466550a3328851997408ccb20466550233367d199a3e8ccc9f46670f2333679199a3c8ccba1446590a232a8511984088ce9f44670fa23367d119d3c88ce1e4466cf2233681099a4084cca042678fa133a7d099e3e80c337412d9043640ed9033640ad90236406d90136402d90036422d5083541ed5073541ad50635416d509b4424d108b4420d107b441cd106b4418d10bb342ccd0ab3428cd09b3424cd08b3420cd07b3430c90bb242cc90ab2428c909b2434c50cb1430c50bb142cc50ab1434c10cb0430c10bb043abd0e2f436bd0d2f43eb90f2e43eb50f2d440b10fac442ad102b444a910aa440a911a9444a510a9448a111a8444a112a74489d11a744a991b28164c01930662c158b0462c0d8b0262c058b0062c21830760c19830560c1183105ec3d7b0e5ec357b0c5ec4573105cc3d730e5cc3573135ac496b115ac55631458c4d631756c595b1556c515b1754c59531554c654b1852c6d431a50c6d3b1a4ec71331b4cc752b1c4ac7d231e48c75231f46c791b1d46c81131f44c79132042ccdd93b17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid65 : (records 414 input65).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered65 :
    accumulate 988936054 4194304 (records 414 input65) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage65 (q : ℕ) (lo : 988936054 ≤ q) (hi : q < 993130358) :
    Reach weight (range 132) 7 q :=
  certificate 988936054 4194304 414 input65 witnessValid65 witnessCovered65 q lo hi

private def input66 : ℕ := 0x4d0a45c2390a9582410295824d225582611a65426113823689b11f4ec4820d6a60c6b530435a9821ed0c38c6860c63431025a18712d0c1136662c63330a55918526c8c612626348b131645898d20c4c68e62600cb03046181852cc0c39560628a3031849818f20c0c68f60610e2f30471798834bcc31a5e60cd2f31265798832bcc5185e638aaf3204d79843eb8c19f5c600fae3067971813cb8c29d5c630e2e3146d718e34b8c6995c648c2e31e6171942eb8ca165c650aae30a7d69833eb4c11f5a618f2d31675698a38b4c61b5a63cd2d31e65699330b4c8985a640c2d31e6169952eb4ca155a620fac30c7d61853eb0c29e58628eac31a71618f36b0c91a58644d2c32069619530b0cb1758650bac30481598140acc02056630fab3167d59903aacc79d56634eab32071599236acc81b56650d2b32669599632acca9956654c2b32861598442a8c1a1546050aa31081518740a8c32054638faa31a7d518c3ea8c79e54638f2a32675518f3aa8ca1c5464ce2a32471519536a8c99b54654d2a32869519732a8cb195460112930e85498642a4c1a1526090a931081498740a4c32052634fa932079498f3ca4c71e52634f293267549923aa4c89d52658e2932a71499338a4cb9b52650da932c69499832a4c0a35061512830889418344a0c1225060512830089418b42a0c4a15061d0a831881418a40a0c4a050644fa83267941923ca0c81e5063cf2832c7541953aa0ca1d5065ce2832a71419836a0cb9b50664d2833069419832a0c0254e609227302913986469cc2a34e6111a73068d3982469cc0a34e625127310893987449cc3224e61512731a85398c429cc5a14e6290a731a8139953e9cca1f4e64cfa732c7939953c9cca1e4e64cf2732e753999389ccc1c4e668da73326d3998369ccc9a4e6212a630e9531864a98c2a54c6112a63069531894898c4244c61d22630c91318b4698c5234c6251a631c89318d4498c6224c62d1263248531914298c8214c63d0a631c8531934098c9204c6450263307d31983c98cb9e4c668ea633275319b3898cd1c4c62d2253129129884894c7234a6351a53188d298b4694c7a24a63912531a8929934294c9214a6450a532c8129954094ca204a64d0253347d29993e94cd1e4a664f2533079299c3a94cd9d4a66ce2531c8d218d4690c6234864512432089218f4490c722486510a43268521924290cba04865902432881219a3e90cc9f48660fa43347921993c90ce1d4866cea4326891992448cc8a24665d0a332c851995428cca214666102332e81199b3e8ccd1f46670f233347919984288cba14466502233081119d3e88ce1f4466cfa233a79119c3c88cd9e4467102133681099a4084cf1f42678fa030cdd0536412d9043640ed9033640ad90236406d90136402d90036424d508b5420d507b541cd506b5418d509b4424d108b4420d107b441cd106b442ecd0b3342acd0a33426cd0933422cd0833430c90bb242cc90ab2428c90d31432c50c3142ec50b31434c10cb0430c10eaf438bd0daf43eb90f2e43eb50f2d440b110ab440ad112a442a911a9444a510a944aa11228446a1112844c9d12a74489d11a744a991b28264c05930064c198b0562c118b0362c098b0162c21830760c19830560c1183115ec417b0f5ec397b0d5ec4573105cc3d730e5cc4d6b125ac59631558c51631358c5d5b1656c555b1754c59531554c654b1852c6d431a50c6d3b1a4ec71331b4cc752b1c4ac7d231e48c75231f46c791b2044c7d132042ccdd93b17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid66 : (records 442 input66).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered66 :
    accumulate 993130358 4194304 (records 442 input66) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage66 (q : ℕ) (lo : 993130358 ≤ q) (hi : q < 997324662) :
    Reach weight (range 132) 7 q :=
  certificate 993130358 4194304 442 input66 witnessValid66 witnessCovered66 q lo hi

private def input67 : ℕ := 0x59d46cc4a154ac8442148c44d1e48b450a34aa048927e45903922c99b11e4ac88da9624993ad20215b18108d8c0106a62053530e25a9811ed0c00f6861473430e35a18818d0c50b6861c5b431029a18026ccc2106662c7333025d91842cc8c01664614a3230e45918c1ac8c098626249b131a3d898530c0c19860608c303105d81862ec0c4966062c9b031849818438bcc11c5e614d2f3126179902cbcc8155e644a2f32051798f28bcc7935e610fae30c7971853cb8c19e5c604f2e31471718938b8c59b5c644cae3226171952eb8c9975c654b2e30a7d69843eb4c11f5a630ead31671698d36b4c61b5a644d2d32069699232b4c8995a64cc2d32c5d69952eb4ca165a61cfac30c7d61853eb0c51e58624f2c30c79618e3ab0c59d58628eac31e71618e38b0c61c58638dac32269619034b0c79a58658c2c32a61619330b0c0215661102b30681598240acc0a05660102b3167d598c3cacc81d5663ceab31c75598f38acc99b56654d2b32869599334accb9956650cab32a61598642a8c2215460d0aa30285518840a8c32054638faa31a7d51903ca8c79e54638f2a31a7951933aa8c89d54654e2a32871519536a8c99b54658d2a33065519732a8c1225260112930e85498642a4c221526090a931481498940a4c4205261d02930c8149903ea4c79f52638fa931a7d49913ca4c81e5263cf2931c79498d3ca4c99d52648ea932275499638a4ca9c5264ce2932e6d499636a4ca9b52660d2932e69499634a4c1a3506051a83008d418644a0c2225060912831285418842a0c3a15063502831881418a40a0c99f50648fa83247941913ca0cb9d50658ea832a7541943aa0cc1b5065cda83049539814a9cc2244e60d227304913981489cc0244e61d1a730c8d3985469cc2234e60d1a73048d3981469cc5224e625127310893987449cc3224e61512731c85398d429cc5a14e64102731c81398d409ccb1f4e654fa73287d39933e9ccb9e4e658f273287939933c9ccc1d4e65cea7332713998389ccd1b4e664da73326939894a98c4254c6192a630a9531844a98c4a44c62122630e9131854898c6234c62d1a63148d31894698c7224c6351263188931924298c8a14c6410a631e8531944098c9a04c6490263228131983e98cc1e4c66cea63347531993a98cd9c4c668e2631891298b4894c4a44a6391a531a8d29914494c8224a63d12531c89298d4494ca214a64d0a53248529974094caa04a6510253347d29993e94cc1f4a668f2533279299c3a94cd9d4a6351a43188d21924490c8a24864112431e8921934290c9214865d02432c8121954090ca2048668fa43327d219a3c90cc9e48670ea4336752193448cc8a24665d0a332c851995428cca214666102332e81199c3e8ccd9f46668fa333879199b3c8ccc214465d0a23348111994088cc2044674fa23387d119b3e88ce9e44670f2233881099b4084cd2042678fa133c7d01876e819ba056e811ba036e809ba016e801ba0b6c829b2096c821b2076c819b2056c811b2036c809b2016c801b2126a845aa106a83daa0e6a835aa0c6a84da21268845a2106883da20e68835a217668599a15668519a13668499a1166861921764859921564851921a628658a186285d8a1b60869821960861821d5e8717a1b5e87d721e5c8816a1f5a8796a21588816221568815a235488952215488d4a22528854a255089142235088942264e8953a244e88d3a3756ca09930164c01930662c158b0462c0d8b0262c058b0a60c25830860c1d830660c1583115ec417b0f5ec397b0d5ec4573105cc3d730e5cc516b135ac496b1658c55631458c4d631756c595b1556c5d531654c55531952c614b1b50c69431b4ec693b1c4cc6d331d4ac712b1f48c79231d48c811b1f46c791b2044ccdd93b17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid67 : (records 475 input67).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered67 :
    accumulate 997324662 4194304 (records 475 input67) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage67 (q : ℕ) (lo : 997324662 ≤ q) (hi : q < 1001518966) :
    Reach weight (range 132) 7 q :=
  certificate 997324662 4194304 475 input67 witnessValid67 witnessCovered67 q lo hi

private def input68 : ℕ := 0x61ead908c24a9888d38a1789c469d489f4a99388c3eec8b19744692b5242a9690008dcc1066c60823630045a98222d0c10f686047b430c39a18128ccc3126661093330845998520ccc30f6662c73331635998a1accc58c66600c323104d918626c8c2936462493231845918b22c8c491646306b230c5d89862cc4c3156263893131849898d1ec4c1186061cb3030e55818b28c0c713606309b030275798138bcc5995e628caf31265798a30bcc8955e63caaf31a55799228bcc8945e640a2f3204d79823cb8c59d5c628eae31275718c38b8c69b5c62cdae32069718f32b8c9985c640c2e32a5d71942eb8ca965c618fad3067d69823eb4c41e5a610f2d31875698b3ab4c71c5a634e2d3186d699134b4c79a5a634d2d32661699130b4cb175a654bad32a59698040b0c51f58624fac3107d61873eb0c31f5862cf2c30e79618c3ab0c59d5863ce2c32669619034b0c99958644cac32c61619430b0cb17586090ab30285598042acc3205660902b30281598040acc61f5662cfab31879598a3cacc89d56640eab32671599238acc81c56648dab32c69599732accb1956654cab32865599630acc0225461d0aa30a85518442a8c1a154638faa31a7d51913ca8c71e54634f2a3267551923aa8c89d54658e2a32a71519438a8c99c5465cdaa32c6d519734a8cb1a5460d12930489498144a4c022526210a930e85498642a4c2a1526110a931681498740a4c89f5263cfa931c7d49923ca4c89e52640f2931e7949953aa4ca1d5264cea932475499738a4cb1c52654e2932e6d499636a4ca9b52650da933069498446a0c1a3506091a83008d418744a0c3225061112831685418942a0c4215061d0a831a81418c40a0c5205064cfa83247d41913ea0ca1e5064cf283247941913ca0cb9d50654ea832e71419836a0cc1a5060d2a73049539804a9cc2244e60d227304913981489cc0244e6211a730e8d3985469cc2234e60d1a73048d398b449cc5224e62512731089398c429cc5a14e64102731e81398e409cc6a04e658fa732a7d39943e9cc99f4e65cf2732c7939953c9cca1e4e660ea7332713998389ccd1b4e6252a630e9531864a98c2a54c6112a63149131894898c4244c61d22630c91318c4698c5234c6251a631c89318d4498c6224c6490a63228531904298ca204c64d0263248131983e98cc9e4c660f2633675319a3a98cd9c4c63122531691298a4894c7a34a6391a531a8d298c4694c9224a64512532089298f4494c7224a6550a53288529934294c9214a65d02532c8129944094cd1f4a668f2533279299b3a94c8234863d1a431a8d21924490c8a24864112431e8921964290caa1486510a43268521974090cb204865502432881219a3e90cc9f4866cf2433479219c3a90ca224664d123324891991448ccba1466590a332a851998408cce1f4666cfa333879199b3c8ccc21446690223328111984088ce9f44670fa233a79119c3c88ce204266d02133c7d099e3e80c43740edd033740add0237406dd0137402dd0037416d90536412d9043640ed9033640ad90236406d90136402d909b5424d508b5420d507b541cd506b5418d50a34426d10934422d1083441ed1073441ad10bb342ccd0ab3428cd09b3424cd08b3432c90c3242ec90b3242ac90d31432c50c31436c10d30432c10c3043cbd0eaf438bd0daf43eb90f2e440b50fad442b1102c444ad10ab440ad11aa444a910aa446a5112944aa11228446a1112844c9d12a74489d11a746ead941b2604c980b2600c983b160cc582b1608c581b1604c58530612c1843060ec18330622bd882f61ebd872f61abd892e622b9882e61eb9872e628b589ad624b58b2c62ab18a2c626b18bab62cad8aab62ea98b2a632a58c29636a18d286389d8da7638998f2563a958e25640918fa463c91902363e8d8f236408999bb27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid68 : (records 481 input68).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered68 :
    accumulate 1001518966 4194304 (records 481 input68) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage68 (q : ℕ) (lo : 1001518966 ≤ q) (hi : q < 1005713270) :
    Reach weight (range 132) 7 q :=
  certificate 1001518966 4194304 481 input68 witnessValid68 witnessCovered68 q lo hi

private def input69 : ℕ := 0x23ca970923ca5609b3e9d588b4ea5509740a5509848dc8ea16e42d4b623e89a90b56d08ba86842963220619b1840ad8c50b6a60c83430041a1831ed0c40e6862463430c31a18226ccc50f666247b330c3d998b1cccc60d6662c6333085d91862cc8c5936463483231c3d918d1cc8c09862618b3130e55898b28c4c3946263893131e41898d1ec4c2186061cbb030c5d81892cc0c514606349b031c49818538bcc19c5e618daf3086d798136bcc41a5e61cd2f3126579902ebcc7165e640aaf31c55799128bcc29f5c60cfae30e7971853cb8c21e5c60cf2e3027971893ab8c61c5c638dae31a6d719134b8c7995c644c2e32c5d71952eb8ca155c618fad3127969863cb4c21e5a630ead31675698d38b4c79b5a638dad32269699034b4c79a5a64ccad31e65699430b4cb175a654bad32a59698040b0c51f58620fac30c7d618b3cb0c49e5861cf2c31c75618c3ab0c81c5863ce2c31e6d619334b0c89a58650cac32665619232b0cb1858654c2c32861618042acc3a05661902b30881598140acc59f56628fab31a79598c3cacc59e56648eab32275598f3aacc91c56644e2b32c69599534acca1a5660912a30289518642a8c1a15462d02a31481518740a8c81f5463cfaa31a7d51913ca8c81e54638f2a3267551923aa8cb9c54658e2a32a71519438a8cc1a5465cd2a33065518444a4c1a25260912930289498044a4c4a1526210a930c85498542a4c5a0526250293247d49913ea4c81f5263cfa931c7d49923ca4c89e52640f2931e7949963aa4ca1d5264cea932e71499638a4ca9c5265cda932c6d499834a4c024506111a83068d418146a0c0235061d12830c89418544a0c222506310a831685418a42a0c4a15063902831a81418c40a0ca1f5064cfa83227d41943ca0c99e50648f2832e7541963aa0cc1c5065ce283326d419836a0cc9a506112a73069539824a9cc0a54e615227308913982489cc0a44e6012273108d3987469cc2a34e6111a7314893989449cc4224e6390a7322813990409cc7a04e63902731a8139973e9cca9f4e650fa732e7939963c9cca9e4e650f273327539983a9ccd1c4e664e2733071399a369ccc9b4e6292a63129531884a98c3254c6152a63129131874898c3244c6311a63168d318f4498c7224c6351263188931934298c9214c6450a63208531954098ca204c6490263327d31983e98cc9e4c660f2633875319b3a98cd1d4c66ce2631a91298c4894c5a44a6292253208d298f4694c7234a6351a53248929914494c7a24a6590a532a8529944294c9a14a65d02532c8129954094ca204a668fa533679299a3c94cc9e4a670ea53367529904690c7a3486351a43268921924490c8a24864112431e8921974290cb21486550a43288521974090cb20486550243367d219a3e90cc9f4866cf2433479219c3a90caa246651123326891992448ccba1466590a333081199c3e8ccd9f46674f2333879199b3c8ccca1446610a233481119d3e88ce9e4467102133681099e3e84c4b7410dd03b740cdd02b7408dd01b7404dd00b7400dd0636416d90536412d9043640ed9033640ad90236406d90136426d50935422d5083541ed5073541ad50a34426d10934422d1083441ed1073442ecd0b3342acd0a33426cd0933434c90cb2430c90bb242cc90ab2436c50d31432c50c31438c10db0434c10cb0430c10faf43cbd0eaf438bd0daf440b90fae43cb9102d442b1102c444ad10ab440ad11aa444a910aa446a5112944aa11228446a1112844c9d12a74489d1ba8364c09930164c01930862c1d8b0662c158b0462c0d8b0b60c29830960c21830760c1983115ec417b0f5ec397b125cc4573105cc3d73145ac4d6b125ac5d631658c55631458c5d5b1656c555b1754c59531952c6d431a50c713b1b4ec75331c4cc7d2b1e4ac752b2048c7d231e48c811b1f46c791b2044cd1d9bb27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid69 : (records 485 input69).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered69 :
    accumulate 1005713270 4194304 (records 485 input69) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage69 (q : ℕ) (lo : 1005713270 ≤ q) (hi : q < 1009907574) :
    Reach weight (range 132) 7 q :=
  certificate 1005713270 4194304 485 input69 witnessValid69 witnessCovered69 q lo hi

private def input70 : ℕ := 0x61934e4452144cc401950c84c9e3ec4439954c0491f4cb849a252ac491b7840033730621b1850cd8c10d6a6147b430251998126ccc491666148b33143d998c1accc09864618bb23065d918528c8c5136463083231a3d918c1ec8c01a6260ccb13125d898a2cc4c395626289b131849898c22c4c11a60620c303046181892ec0c514606349b032045818f22c0c19d5e608eaf30871798238bcc51a5e61cd2f3166179902ebcc8955e640aaf32651799128bcc9135e6449af3107971863cb8c29e5c60cf2e31875718b3ab8c71c5c634e2e31671718e36b8c69b5c630dae32465719132b8c7995c650bae3107d69873eb4c31f5a614fad3127969863cb4c51d5a634e2d3206d698f36b4c71b5a63cd2d32665699232b4c8995a640cad32a6169952eb4c1a05860102c3167d61893eb0c61e58624f2c31c75619038b0c71c58650d2c32865619430b0c2215660d0ab30485598042acc4205661d02b30c81598540acc22056638fab31a7d598c3eacc59f56634f2b3187959923aacc81d56644e2b32a6d599734acca9a56650d2b30689518244a8c0a2546250aa30c85518b40a8c4a05462102a3227d518f3ea8c71f54640f2a31e7951953aa8c99d54648eaa32e71519438a8cb9b54654daa3008d498444a4c1a25260912930089498642a4c2a15263102931481498940a4c91f52640fa93267949923ca4c89e52640f2931e7949963aa4c99d5265ce2932c71499538a4cb9b52658da933069499832a4c0255060922830291418546a0c223506091a83028d418046a0c4a25061512830889418c42a0c5a1506290a831c8141933ea0c91f50654f283287941933ca0c91e5065cea832c75419838a0cc9b50660da83326941804c9cc2254e60d2a73049539814a9cc0254e615227308913983489cc1244e605227300913989469cc4234e61d1a730c8d3985469cc6224e62d127314893988449cc7a14e6390a73248139963e9cca1f4e65cf2732c7939953c9ccc1d4e668e2733271399a369ccc9b4e62d2a63149531894a98c4254c61d2a630c95318b4898c3a44c6391a631a8d318c4698c7a24c6391263268531924298c8a14c65902632a8131944098c9a04c664fa63307d319a3c98cc9e4c660f2633875319b3a98cd1d4c66ce2631c91298d4894c8234a63d1a531c8d29934494c9224a64512532089298f4494cb214a6550a53288529974094cb204a6550253367d299a3e94cd9e4a668f2533279299c3a94c8a3486411a431e8d218e4690c6a34864d1243248921914490c8224865d0a432c8521954290ca214866102432e8121964090cd9f48668fa433879219b3c90cd1e48670ea432c891995448cca224664d123330851997428ccb214666502333081199d3e8cce1f46674f2333879199b3c8ccca1446610a23348111994088ce9f44674f2233a81099c4084cda042678fa1312dd043740edd033740add0237406dd0137402dd0037418d905b6414d904b6410d903b640cd902b6408d909b5424d508b5420d507b541cd506b542ad10a34426d10934422d1083441ed10bb342ccd0ab3428cd09b3434c90cb2430c90bb242cc90db1434c50cb1430c50e30436c10d30432c10c3043ebd0f2f43abd0e2f440b90fae442b5102d442b1102c444ad10ab440ad11aa444a91229446a5112944aa11228446a1132744a9d122746ea11930364c09930164c01930862c1d8b0662c158b0462c2d830a60c25830860c1d83115ec417b0f5ec397b125cc4573105cc3d73145ac4d6b125ac5d631658c55631756c595b1854c5d531c50c6d431c4ec6d3b1d4cc71331f4ac792b1d4ac81231f48c79232046c7d1b1e46c85132044cd1d9bb27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid70 : (records 459 input70).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered70 :
    accumulate 1009907574 4194304 (records 459 input70) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage70 (q : ℕ) (lo : 1009907574 ≤ q) (hi : q < 1014101878) :
    Reach weight (range 132) 7 q :=
  certificate 1009907574 4194304 459 input70 witnessValid70 witnessCovered70 q lo hi

private def input71 : ℕ := 0x163cbbc114455311347922e114953ad118993ac13c9532812c95c11f40dc8c296645153220639a98818d4c38f686186b431631a18226ccc2926661c8b331835998a1accc19864614bb230859918928c8c3946462c9b231c45918132c4c31862614c3130861898c2ac4c5956263893132045898234c0c39860618c3031455818b28c0c51460614eaf30275798238bcc09c5e618daf31669798834bcc39a5e638c2f3225d798e2ebcc9165e640b2f32655799128bcc8145e614f2e31875718e38b8c71b5c634dae3186d719234b8c9995c650c2e3246171952eb8ca175c60102d3107d69873eb4c31f5a628f2d31079698b3ab4c69c5a640dad31e6d699134b4c81a5a63cd2d32265699630b4ca185a654bad30085618440b0c12058630fac3167d618b3cb0c51e58640eac32071618f38b0c99b58648dac3206d619434b0c99a58658cac32665619530b0c1a1566050ab31081598640acc22056638fab32475598f3aacc99c56648e2b32c6d599734accb1a56658cab30889518244a8c0a25460112a31285518542a8c6205462d02a31281518840a8c3a054644faa3207d518f3ea8c91e54640f2a31e7951953aa8ca1d5464ceaa32e71519638a8ca9c54658daa32a6d519834a8cc195461512930889498344a4c1225260512930089498a42a4c4a15263102931681498a40a4c91f52644fa93207d498f3ea4c91e52644f293207949963aa4ca1d5265ce2932c71499538a4cc1b5265cda930095418348a0c1245060522830091418646a0c2a3506111a83068d418246a0c0235062512831089418744a0c5a1506290a831a8141943ea0c99f50658f2832a7941943ca0c99e5065cea833271419838a0cd1b50660da83326941814c9cc0264e6152a73089539814a9cc0254e61d22730a913984489cc1a44e609227302913989469cc4234e61d1a730a8d398b449cc5224e62512732085398f429cc7214e6350a73228139973e9ccb1f4e654fa73287d39973c9ccb1e4e654f273347539993a9ccc1d4e668e2733271399a369ccc9b4e62d2a63149531894a98c4254c61d2a631891318b4898c5244c62522631c8d318d4698c6234c62d1a632089318f4498c7224c6351263248531914298cba04c65902632a8131944098c9a04c668fa63347931993c98cc1e4c670ea633675318e4894c6a44a62d2253228d29904694c7a34a6391a531a8d29934494c9224a63d12532e8529954294cb204a6550253367d299a3e94cc9f4a670f2533679299a3c94ce1d4a6491a43228d21904690c7a34864d1243228921974290cb21486550a43288521984090cba048670fa43367d219a3e90ce1e4866cf2432e891996448ccaa24664d123330851997428ccd204666502333081199d3e8cce1f46674f2333879199a4288cca1446610a23368111994088ce9f44674f2233a81099c4084cda042678fa1314dd04b7410dd03b740cdd02b7408dd01b7404dd00b7400dd0636416d90536412d9043640ed9033640ad90a35426d50935422d5083541ed5073542cd10ab4428d109b4424d108b4420d107b4430cd0bb342ccd0ab3428cd09b3434c90cb2430c90bb2438c50db1434c50cb1430c50e30436c10d30432c10faf43cbd0eaf438bd102e442b5102d442b1102c444ad10ab448a911aa444a912a9448a511a9444a5132844aa11228446a1132744a9d122746ea15930464c0d930264c05930064c218b0762c198b0562c118b0c60c2d830a60c25830860c1d83125ec457b105ec3d7b0e5ec4973115cc4173155ac516b135ac5d631658c55631756c595b1954c61531754c694b1c50c6d431c4ec75331c4cc7d2b1e4ac752b2048c7d231e48c811b1f46c85132044cd1d9bb27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid71 : (records 464 input71).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered71 :
    accumulate 1014101878 4194304 (records 464 input71) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage71 (q : ℕ) (lo : 1014101878 ≤ q) (hi : q < 1018296182) :
    Reach weight (range 132) 7 q :=
  certificate 1014101878 4194304 464 input71 witnessValid71 witnessCovered71 q lo hi

private def input72 : ℕ := 0x103c9188884895809a3a957894469d60a0448d588f4ea1509a48dc86ab6642d73120815b98208dcc1066c60093530445a98424d0c1116861083430e3da1822eccc19666614ab330651998724ccc3126661493331441998820ccc60f6662c6b33046191892cc8c5946461ca3231c49918e22c8c7106460cd3130465898530c4c19862624b3131255898b28c4c712626408b131e45898d22c4c19960608cb030e61818d2ac0c51560634a3031651818e26c0c6936063893031e4181853abcc19d5e60ce2f3126d798836bcc5995e644baf3205d79902cbcc8945e610fae3127971873cb8c31e5c634eae31475718e38b8c69c5c630e2e31e6d719232b8c8995c640cae32c5d718140b4c0205a618fad31a75698c3ab4c81c5a63ce2d31c71698d38b4c81b5a638dad32269699730b4cb185a654c2d32861698042b0c1a05860102c3187d618b3eb0c59e58640eac31c75619138b0c79c5864cdac3226d619534b0ca1a5864cd2c32e65619632b0ca995865cc2c32c61618044acc2215660d0ab30485598042acc4205661d02b31c7d598d3eacc61f56640f2b3267559923aacc89d56640eab32871599238accb1b56654dab3266d599634acca9a5661112a30689518144a8c4a1546210aa30c85518b40a8c91f5463cfaa3267951923ca8c81e54658eaa3287551933aa8cb1c54660daa33269518046a4c3225261512930889498344a4c1225260112931285498742a4c620526290293267d49923ea4c89f5264cf293247949913ca4cb9d52658ea932e71499638a4cc9a526092a830095418448a0c1a45061d1a830c8d418546a0c223506091a831489418944a0c4225061d12830a89418d42a0c6215062d0a831485419040a0c7a05063902832a7d41943ea0c99f5065cf2832c7941953ca0ca1e5064cf283307541973aa0cc9c50660e283346d419936a0cc1b5060d3273049939814c9cc0264e6192a730a9539844a9cc1254e6052a7310913987489cc3244e615227308913983489cc1244e62d1a73148d3989469cc4234e61d1a730c8d398c449cc5a24e62912731a853993409cc8a04e64102731e8139973e9cca9f4e65cf2732c79399a3a9ccc9d4e660ea733671399a389ccc9c4e668da731895318b4a98c5254c6252a631095318c4898c5a44c62922631291318e4698c6a34c6311a63228931904498c7a24c6391263288531934298c9214c65d02632c8131954098ca204c668fa63307d319a3c98cc9e4c670ea633675318e4894c6a44a6451a53208d298f4694c7234a64d1253248929914494cba14a6590a532a8529944294cc204a65d02532c81299c3e94cd9f4a668fa533879299b3c94c923486451a43208d218f4690ca224864d1243248921914490cba1486590a432a8521984090cba048670fa43367d219a3e90ce1e4866cf2432e891996448ccaa246651123334811999408ccc2046674fa33387d199d3c8cce1e466690a233085119b4088cd2044678fa233a7d119d4084ce2042678fa1316dd0537412dd043740edd033740add0237406dd0137402dd06b6418d905b6414d904b6410d903b640cd902b642ad50a35426d50935422d5083541ed50bb442cd10ab4428d109b4424d108b4420d107b4430cd0bb342ccd0ab3428cd0d32432c90c32438c50db1434c50cb1430c50eb0438c10db0434c10cb043ebd0f2f43abd10ae440b910ad440b510ac440b111ab444ad10ab448a911aa444a912a9448a511a9444a5132844aa11228446a1132744a9d122746ea15930464c0d930264c05930064c298b0962c218b0762c198b0562c31830b60c29830960c21830760c497b115ec417b0f5ec4d73125cc4573155ac516b135ac5d631658c55631856c5d5b1954c61531754c694b1c50c6d431d4ec713b1d4cc71331f4ac792b1d4ac81231f48c811b2144cd1d9bb27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid72 : (records 479 input72).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered72 :
    accumulate 1018296182 4194304 (records 479 input72) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage72 (q : ℕ) (lo : 1018296182 ≤ q) (hi : q < 1022490486) :
    Reach weight (range 132) 7 q :=
  certificate 1018296182 4194304 479 input72 witnessValid72 witnessCovered72 q lo hi

private def input73 : ℕ := 0x3479e7423caa8642310a4642451a65c2511245c25cd295a23d2a65a25912856270eb922aa9910216d8c48d6a6146b53004da18024d0c190686187b431631a1832accc3936660cc323046191892ec8c71264608d3130065898730c4c41762630b3132045898038c0c11b60604db030469818732c0c31960608cb030265818930c0c41860618c3031859818e2ac0c6956063c8b03007979823abcc49c5e620e2f30871798636bcc51a5e62ccaf3265579922abcc9145e60102e3127971883cb8c39e5c634eae31e71718d38b8c89b5c640dae31c6d718d36b8c99a5c644d2e32c61718340b4c0a05a60102d3127d69873eb4c31f5a638ead31a75698c3ab4c89c5a640e2d31e71698d38b4c91b5a64cd2d32269699232b4cb985a650c2d30685618340b0c02058630fac3167d618c3cb0c59e58644eac32075618f3ab0c99c58640e2c3266d619236b0c89b5864cd2c32e65619432b0cb9858658c2c32a61618642acc221566090ab30285598940acc4205661d02b30c81598540acc71f56634fab3207959933aacc91d56644eab32e6d599636acca9a5665ccab3048d518344a8c0a2546250aa3188151923ea8c81f5463cfaa3267951923ca8c81e54654eaa32875519738a8cb1c54654e2a3306d519736a8cc1a54660caa3068d498146a4c3a25261512930889498344a4c1225262d0a931485498942a4c4215263902931a81498c40a4c5a05264cfa93247d49943ca4c99e52648f293227949973aa4cb1d52650ea933071499738a4cc1b52664d293049541814aa0c0255061122830691418248a0c024506211a830e8d418646a0c2a3506111a831289418744a0c322506390a832081418f40a0c7205063502832e7d41963ea0ca1f50658f2832a7941943ca0cc1d50668da83326d41834c9cc1264e6053273009939864a9cc2a54e6112a73049539814a9cc4244e61d22730c913985489cc2244e62d1a73148d3989469cc4234e61d1a731a89398c449cc5a24e62912732285398f429cc9a04e649027322813990409ccc1f4e65cfa73307939973c9ccd1d4e664ea733671399a389ccc9c4e6312a631695318a4a98c4a54c63122631691318f4698c7234c6491263228931904498c7a24c6550a63268531974098caa04c6510263347d31993e98cd1e4c664f2633675318f4894c7244a6352253248d29904694c7a34a64d1253248929914494cba14a6550a53288529984094cba04a670fa53367d299a3e94ce1e4a66cf253268d21924690c8a3486411a431e8d21944490c9a24865d0a432c8521954290cc2048670fa43367d219d3c90ce1e4866cf2432e891996448ccaa246651123332851998428ccd204666502333a7d199c3e8cce9e466690a233285119b4088cd2044678fa233a81099c4084c338416dd0537412dd043740edd033740add0237406dd0137402dd073641ad90636416d90536412d9043640ed9033642cd50ab5428d509b5424d508b5420d507b542ed10b3442ad10a34426d10934422d10c3342ecd0b3342acd0a33436c90d32432c90c32438c50db1434c50cb143ac10e30436c10d30432c10faf43cbd0eaf442b9102e442b5102d444b110ac440b111ab444ad10ab44aa9122a446a9112a44aa51229446a5112944ca112a8448a111a844c9d12a746ea19930564c11930364c09930164c01930a62c258b0862c1d8b0662c35830c60c2d830a60c25830860c497b115ec417b135cc4973165ac556b145ac4d6b1758c59631558c655b1856c5d5b1954c61531a52c71431d4ec713b1e4cc75331c4cc7d2b1e4ac81231f48c811b2144cd1d9bb27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid73 : (records 452 input73).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered73 :
    accumulate 1022490486 4194304 (records 452 input73) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage73 (q : ℕ) (lo : 1022490486 ≤ q) (hi : q < 1026684790) :
    Reach weight (range 132) 7 q :=
  certificate 1022490486 4194304 452 input73 witnessValid73 witnessCovered73 q lo hi

private def input74 : ℕ := 0x51ead908734a190824895888e26b5788c38a970973e99708148a960a04a99409342e88da86645d5b120009c1800cdcc00b6c6085363081db18720d4c2106a6286b531035a98624d0c38f6862473431631a1842accc5116662c7b33143d998032c8c396646349b23164d918036c4c21962604cb130a61898430c4c61762628bb131859898b2cc4c595626408b13026d818634c0c29960620c3031c59818c2cc0c79260600f2f30e7579853abcc19d5e608eaf31271798838bcc49b5e620daf31869798a34bcc7985e634c2f3265d79912ebcc9965e64ca2f30c7d718b3cb8c51e5c638eae31a75719038b8c71c5c634e2e32269719432b8c9995c648cae32c5d718040b4c59f5a628fad3107d69893cb4c81d5a638ead32271698f38b4c91b5a650d2d32a65699332b4ca985a60d0ac30485618142b0c3205861102c30681618240b0c61f5862cfac3147d618c3cb0c59e58648eac32275618f3ab0c99c58644e2c3266d619534b0ca1a58658cac32865618842acc321566110ab31081598740acc3205663cfab31a7d59903cacc71e56650eab3267559923aacc89d56658e2b32e6d599636acca9b56650dab33069599734acc1a3546091aa3028d518544a8c0a2546250aa30e85518b40a8c91f54640faa3267951963aa8ca9d54650eaa3306d519736a8cc1a546012293088d498046a4c3a25261912930a89498444a4c1a25260912931885498b42a4c720526310293247d49913ea4ca1e5264cf293247949963aa4ca9d52660e293326d499836a4c2255060d2a83049541804aa0c2245060d22830491418148a0c024506251a83108d418646a0c2a3506111a831689418944a0c4225061d12831c85418d42a0c6215064502832081418e40a0cb9f50658fa832e7941963ca0ca9e50650f2833075419a38a0cc9c50668da83326d41844c9cc1a64e6093273029939804c9cc4254e6152a73089539834a9cc4a44e62122730e913986489cc2a44e6112273168d398a469cc4a34e6211a730e8d398e449cc6a24e631127316893992429cc8a14e6410a731e853993409cc9204e6450273307d39973e9ccc1e4e65cf273347539993a9ccd9c4e668e2731895318b4a98c5254c63922631a91318c4898c5a44c6411a631e8d318e4698c9224c64512632089318f4498cb214c6550a63288531934298cba04c65902632a8131944098cd1f4c664fa633679319a3c98cc9e4c670ea63367531904894c7a44a63922531a9129924694c8a34a6411a531e8d29944494c9a24a64912532e8529964294caa14a6610253387d299b3e94ce9e4a670f253367929934690c923486451a43208d21954490ca224864d1243308521974290cb214866502433081219d3e90ce1f4866cfa433a79219c3c90cd9e4865d12332c891995448cca22466650a333085199a408ccca046674fa333a79199a4288cca14467102233681119a4088cf1f4467502130ee1033840ae10238406e10138402e10038418dd05b7414dd04b7410dd03b740cdd02b7408dd01b741cd906b6418d905b6414d904b6410d903b642ed50b3542ad50a35426d50935422d5083541ed50bb442cd10ab4428d109b4424d108b4432cd0c3342ecd0b3342acd0a33436c90d32432c90c3243ac50e31436c50d31432c50eb0438c10db0434c10cb043ebd0f2f43abd10ae440b910ad440b5112c442b1102c446ad112b442ad12aa448a911aa444a912a9448a511a9444a5132844aa1122844c9d12a7470a019b0664c15930464c0d930264c05930b62c298b0962c218b0762c198b0d60c31830b60c29830960c4d7b125ec457b145cc4d73125cc596b155ac516b135ac5d631658c655b1856c5d5b1954c61531a52c75431c50c753b1c4ec79331d4cc812b1f4ac792b2048c811b2144cd1d9bb27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid74 : (records 475 input74).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered74 :
    accumulate 1026684790 4194304 (records 475 input74) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage74 (q : ℕ) (lo : 1026684790 ≤ q) (hi : q < 1030879094) :
    Reach weight (range 132) 7 q :=
  certificate 1026684790 4194304 475 input74 witnessValid74 witnessCovered74 q lo hi

private def input75 : ℕ := 0x240f3c120993ac13a793ac1268552b136814ab12a79d11a36e88e23704691b824089b11e56bc8001706102b730015b98024d4c20f6a6246b531631a98a18d4c1946861893430849a18820d0c50f6862c6b431631a1832eccc3166661cab331051998924ccc690666307b330c61918430c8c41764620b3230e59918b2ac8c51564630a3231651918e24c8c7116463c83231a41918136c4c01a62610cb130665898830c4c2986263c9b132249898436c0c39a60614d3030469818432c0c51860624c3031c5d818e2cc0c695606489b032049818f24c0c11f5e604faf3047979813cbcc01e5e620eaf30c7579853abcc51c5e624e2f30e71798a36bcc49b5e630d2f31c65799030bcc6985e64cb2f3245979942abcc1205c628fae3127d71883eb8c59e5c630eae31e71719236b8c81b5c63cdae32269719332b8c0215a61102d30281698040b4c61f5a62cfad32075698f3ab4c89c5a640e2d31e71699336b4c79b5a650d2d32a65699630b4ca985a650c2d30885618342b0c121586010ac30881618e3eb0c69f58630fac31c7961923ab0c89d5864ce2c32471619138b0ca9b58648dac32e65619532b0cb985860d12b30489598942acc421566190ab30885598a40acc4a05662102b30e8159913eacc81f5663cfab31a7d59903cacca9d56650eab32675599738accb1c56654e2b32e6d599834acc2235460d1aa3048d518146a8c0235461912a30a89518344a8c122546290aa31a81518c40a8c99f54648faa3227d51943ca8c99e54648f2a32e7551953aa8cc1c5465ce2a3306d519934a8cc1a546012a930091498546a4c123526051a93008d498944a4c4225261d12930c89498444a4c6215262d0a931285498e40a4c62052650fa93247d49953ca4ca1e5264cf2932c75499936a4cc1b52664d293009941854aa0c2255060d2a83049541804aa0c3245061522830891418348a0c1245060522830091418946a0c4235061d1a830c8d418546a0c5a25062512832085418f42a0c721506350a831885419140a0cb9f50658fa832a7d41973ca0cb1e50654f283327541983aa0cd1c50664e283346d419936a0c2264e6093273029939804c9cc4a54e6212a730a9539844a9cc4a44e62122730e913986489cc2a44e62d1a73148d3989469cc7224e63512731889398b449cc9214e6450a732085398f429cca204e64d027324813991409ccb9f4e660f273367539993a9ccd9c4e668e2731a95318c4a98c5a54c6292a631c91318d4898c6244c62d2263208d318f4698c7234c6351a63268931924498c8a24c64112632e8531964298caa14c6510a63268531974098cb204c6550263367d319a3e98cd9e4c668f263387531904894c7a44a63922531a9129934694c9234a6451a53208d29954494ca224a64d1253248929974294cb214a6550a53328129984094ce1f4a66cfa533a79299c3c94cd9e4a64d1a43248d21914690cb22486551243288921934490cc214865d0a43328121984090ce9f48670fa43367d219d3c90ce1e4865d12332c891995448ccd21466650a333085199b408ccd204666502333a7d199b4288cd214467102233681119e3e88cea042621c20770819c20570811c20370809c20170801c20c6e82dba0a6e825ba086e81dba066e815ba046e839b20d6c831b20b6c829b2096c821b2176a859aa156a851aa136a849aa116a841aa1768859a21568851a21368849a219668619a17668599a1566871921b64869921964861921d628718a1b628698a1962875821c6086d821a6087d7a1e5e88572205c8856a205a8896221588816223568895a25548915223548895225528914a235289942255089142264e8e1403360cc982b2608c981b2604c985b1614c584b1610c583b161ac18630616c18530612c189af624bd8a2e626b9892e62cb58aad628b58bac62cb18cab630ad8caa630a98da9634a58ea8638a18ea76389d8fa663c998ea6640958fa563c9590246428d9023642899a3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid75 : (records 493 input75).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered75 :
    accumulate 1030879094 4194304 (records 493 input75) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage75 (q : ℕ) (lo : 1030879094 ≤ q) (hi : q < 1035073398) :
    Reach weight (range 132) 7 q :=
  certificate 1030879094 4194304 493 input75 witnessValid75 witnessCovered75 q lo hi

private def input76 : ℕ := 0x103881b8963275b08c32a190963aa1789732a1709c409d609c469d508a270088227448923423ca191040edcc0076e60433730c29b18412d8c2866c61483530451a18526d0c50f686207b431631a18928ccc4146662c9b33144d998826ccc4916663483330665918232c8c0996461cc3230c61918c28c8c514646349b231a49918e22c8c29a62608d3131859898e2ac4c6956263c9b131e45898038c0c29b6060cdb031069818434c0c19a60624cb031061818e2ec0c61760638b3031e51818d28c0c89260608faf3047979893abcc39d5e618eaf31671798838bcc39c5e618e2f3126d798836bcc59a5e630caf31e6179932ebcc9965e650aaf32455799328bcc0a05c60102e3167d718a3eb8c49f5c630f2e31679718e3ab8c69d5c640e2e31e71718e38b8c79b5c64cd2e32861718142b4c2205a60902d30081698c3eb4c61e5a640ead32271699038b4ca1a5a64cd2d32e65699432b4cb985a60d0ac30285618e3eb0c69f5862cfac31a7961923ab0c89d58640eac32871619338b0c91c58644e2c3286d619336b0cb9a58658d2c32869619732b0ca99586011ab30689598244acc0a2566250ab31085598642acc4a05661d02b3227d59903eacc79f56648f2b32c7559953aacca1d5665ce2b32c71599438accb9b56658dab33069599832acc024546111aa3048d518844a8c3a25461912a30a89518444a8c6215462d0aa31485518c40a8ca1f5464cfaa3247d51953ca8ca1e5464cf2a3247951963aa8ca9d54660e2a3326d519836a8cc9a546012a930491498148a4c024526191a93008d498944a4c4225261d12930c89498544a4c6a1526310a931485498f40a4c720526310293287d49933ea4c91f52658f293267949983aa4cb9d52664da93306d49804ca0c2a5506112a83069541824aa0c0a5506012a830c91418548a0c2245060d22830491418148a0c523506251a83108d418746a0c4a2506410a831c85418d42a0c9205064502831e8141973ea0ca1f5065cf2832c7941953ca0cc9d50660ea833471419938a0cd1b506153273089939834c9cc1264e6053273129539884a9cc3a54e6192a7314913989489cc4244e61d22730c91398c469cc5a34e6291a73128d398e449cc6a24e631127326853992429cc8a14e6410a731e853994409cc9a04e660fa73327939983c9ccd9d4e668ea733275399b389cc7254c6352a631895318b4a98c5254c63922631a91318c4898c8a34c6411a631c8d31934498c9224c64512632e8531964298caa14c6510a63308131974098cb204c66cfa63347d319c3c98cd9e4c668f263387531914894c8244a63d22531c9129934694c9234a6451a532c8929954494ca224a64d1253308529974294cb214a66502533081299d3e94ce1f4a66cfa533a79299c3c94cd9e4a6511a43268d21924690c8a34865d12432c8921954490ca22486610a432e85219a4090cca04866102433a7d219c3e90ce9e48670f24330891997448ccb22466690a3332851998428ccda04666902333281199e3e8cce9f4666d0a23348511994288cea04467102233681119e3e88cf2042621c20770819c20570811c20370809c20170801c20c6e82dba0a6e825ba086e81dba066e815ba106c83db20e6c835b20c6c82db20a6c825b2176a859aa156a851aa136a849aa116a85da21668855a2146884da212688699a19668619a17668599a1566871921b64869921964861921d628718a1b628698a1962875821c6086d821a6087d7a1e5e88572205c8856a205a88962215888d5a225689552245488d5226528954a245288d4a26508954224508993a38502cd8033610c983b260cc982b2608c981b2618c585b1614c584b1610c583b161cc186b0618c185b0614c184b0628bd89af624bd8a2e626b9892e62eb58b2d62ab58a2d630b18bac632ad8c2b632a98c2a636a58d2963aa18e2863a9d8e2763e998f2663a99902563e958f256429190246428d9023642899a3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid76 : (records 492 input76).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered76 :
    accumulate 1035073398 4194304 (records 492 input76) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage76 (q : ℕ) (lo : 1035073398 ≤ q) (hi : q < 1039267702) :
    Reach weight (range 132) 7 q :=
  certificate 1035073398 4194304 492 input76 witnessValid76 witnessCovered76 q lo hi

private def input77 : ℕ := 0x2c711b212e713301125d6af11e8d4ad1148552c1388d22c11a3a090112dcc2086e6185b63064da98226d4c3126a6188b531241a98820d4c3906a608ab43084da18326d0c4126861893430e41a18330ccc21766614b3330c55998828ccc70f666347b33183d998234c8c09a64610cb230c61918a2ec8c497646349b231e41918336c4c29a62608d3131a5d898c2cc4c71562630ab13244d899124c4c792626408b130671818634c0c21a60630bb031e59818e2cc0c81560640a3031e51819226c0c8936063c9b03047d79843cbcc01e5e618eaf31671798938bcc41c5e630daf3166d798e32bcc8985e63cc2f3265d79942abcc9955e6010ae30281718040b8c51e5c624f2e31e75718e3ab8c69d5c648e2e3266d719236b8c81b5c63cdae32a69719334b8c91a5c65cc2e30485698042b4c2a05a61102d3187d698b3eb4c71e5a630f2d32275698f3ab4c71d5a64ce2d32071698f38b4c91b5a658d2d32e65699532b4c321586150ac30885618242b0c4a05861102c31c7d61903cb0c79e58638f2c31a7961923ab0c89d58640eac32a71619438b0c99c58658dac32a69619434b0cc19586011ab30689598144acc022566290ab31285598842acc3a15663102b31681598a40acc4a05662102b3247d59913eacc81f5663cfab3247959913cacc81e56658eab3287559933aaccb9c56658e2b32a71599438accc1a56660cab30095518148a8c2a3546111aa3048d518146a8c0235461d12a30c89518544a8c6215462d0aa31485518e40a8c62054650faa3267d51923ea8ca1e54660eaa32e7551963aa8cc1c54664daa3326951824aa4c0a5526012a930891498348a4c1245260522930e8d498546a4c2235260d1a93028d498a44a4c3a25261912930a89498e42a4c6a15262d0a932081498f40a4c7205263502932c7d49953ea4ca1f5265cf2932c7949953ca4ca1e5264cf293307549973aa4cc9c52660e293346d499936a4cc1b5260d3283049941814ca0c026506192a830a9541844aa0c1a5506092a831091418748a0c2a45061122830691418248a0c5a3506291a83128d418846a0c3a3506191a831489419042a0c7a1506390a831a85419340a0c9205064502832081418f40a0cb9f50658fa832a7d41983ca0cb9e50664ea833075419b38a0cd1c50664e283346d41874c9cc3264e6153273089939834c9cc1264e6252a73109539874a9cc3254e6152a731691398a489cc4a44e62122730e913986489cc6a34e6311a73168d398a469cc8224e63d12731c89398d449cc9a14e6490a7322853990429ccaa04e6510273268139993e9ccc1f4e660f2733875399a3a9ccd9c4e6392a631a95318c4a98c5a54c63d22631a9131924698c8a34c6411a63268931924498c8a24c65d0a632c8531954298ca214c66102632e81319c3e98cd9f4c668fa633879319b3c98c9244a64522532091298f4894ca234a64d1a53248d29914694cb224a6551253288929934494cc214a65d0a53348129994094cc204a674fa53387d299b3e94ce9e4a670f253288d21934690c9234865d12432c8921954490ca22486610a43348121994090cc2048674fa43387d219d3c90cc224665d123334851999428cce204666d02333481199e3e8cce214466d0a233485119d4088ce204466d02233c7d119f4084cf2042625c2087081dc20670815c2047080dc20270805c20070839ba0d6e831ba0b6e829ba096e821ba076e819ba056e841b20f6c839b20d6c831b20b6c829b2096c85daa166a855aa146a84daa126a845aa186885da21668855a2146884da21a668659a186685d9a1c6486d921a64865921d628718a1b628698a1d60871821b6087d7a1e5e88572205c8896a215a8816a225888562245688d5a22568995225548915223548994a25528914a235289942255089142264e8e14133602cd8033610c983b260cc982b2608c98631616c58531612c5843160ec587b061cc186b0618c185b0628bd89af624bd8a2e626b9892e62eb58b2d62ab58cac630b18bac632ad8c2b632a98c2a636a58d2963aa18e2863c9d8ea76389d8fa663c998ea6640958fa563c9590a46409190a3642899a3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid77 : (records 516 input77).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered77 :
    accumulate 1039267702 4194304 (records 516 input77) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage77 (q : ℕ) (lo : 1039267702 ≤ q) (hi : q < 1043462006) :
    Reach weight (range 132) 7 q :=
  certificate 1039267702 4194304 516 input77 witnessValid77 witnessCovered77 q lo hi

private def input78 : ℕ := 0x19349188834ea9589344a9589c46dc89ab684694b42449599175cbc8d2d5c40013830825b9840edcc1866e60c63630231b18512d8c1156a600ab530251a98724d4c3126a6108b531441a98a1ed4c38f6a6306b53045da1812ad0c015686189b43084da18b20d0c58f6863473431839a18c1ad0c01866624b333085999852accc3146662c9b331a49998c22ccc690666387b33183d998234c8c09a64614cb230465918132c8c4186462cbb231859918d28c8c19c62604db13006d898734c4c29a6262cc3131c5d899028c4c9136264493130275818438c0c31b6060cdb031269818534c0c6186063cbb032255818f2ac0c71460608faf3027d798a3abcc39d5e618eaf31871798b38bcc51c5e624e2f31e69798d34bcc61a5e640caf31e65798e32bcc6995e644c2f32a5d79942abcc9955e6050ae30681718040b8c49f5c62cf2e3147971913ab8c79d5c638eae31a75719038b8c99b5c648dae3226d719036b8cb1a5c65ccae32c65719532b8cb985c6110ad30685698740b4c3205a61102d30481698d3eb4c71e5a640ead32671699138b4c81c5a64cdad32c69699434b4cb995a650cad32e61698044b0c2215861902c31a7d61903cb0c79e58638f2c3267561923ab0c89d58658e2c32a71619438b0c99c58650dac32c69619534b0c2a25661112b31485598842acc3a1566190ab31881598b40acc4a05664cfab3247d59913eacc81f5663cfab3267959923cacc89e56640f2b31e7959973aacca9d56650eab32c71599538accc1b5665cdab33065598348a8c1245460522a30091518646a8c2a3546111aa3068d518246a8c0a35462512a31089518744a8c3225461512a31685519040a8c72054654faa3287d51933ea8cb1e54650f2a3267951983aa8cc9c54660e2a3346d519936a8cc1b54664d2a3069549824aa4c0a5526012a930891498348a4c0a4526012293108d498746a4c2a3526111a93068d498b44a4c5225262512931089498744a4c322526390a931a85498c42a4c8205263d02931c81498d40a4cb1f52650fa932a7949943ca4cc1d52664e2933071499a36a4cc9b5260d3283049941814ca0c0265061d2a830c9541854aa0c2255060d2a83049541814aa0c4245061d22830a91418448a0c1a45062d1a83148d418946a0c4235061d1a831889418b44a0c522506450a832085418f42a0c721506350a832681419240a0c8a05064102831e8141983ea0cb1f50660f2832e79419a3aa0cc9d5066ce283347141884c9cc3a64e61932730a9939844c9cc1264e60532731695398a4a9cc4a54e6212a730e9539864a9cc5a44e629227312913988489cc3a44e6391a731a8d398c469cc5a34e64112731e89398e449cc6a24e64d0a7324853991429ccb204e655027328813993409ccc9f4e660fa73347939993c9ccc1e4e670ea733675399b389cc7254c6352a63189531904898c7a44c63922631a9131924698c8a34c6411a631e8d31944498c9a24c6491263228931974298cb214c6550a63288531984098cba04c670fa63367d319c3c98cd9e4c6492253229129904894c7a44a6511a53268d29924694cba24a65912532a8929944494cc214a6690253328129984094ce9f4a670fa533a79299c3c94cb23486551a43288d21934690cba24865912432a8921944490cc214866902433281219d3e90ce9e4866112332e89199a428ccca14667102333681199a408ccf1f466710a233685119d4088ce204466d02233c7d119f4084cf2042629c20970821c20770819c20570811c20370809c20170801c20e6e835ba0c6e82dba0a6e825ba086e81dba066e845b2106c83db20e6c835b20c6c82db20a6c85daa166a855aa146a84daa126a861a21768859a21568851a213688699a19668619a1766875921c6486d921a64865921d628718a1b628698a1e60875821c6086d821f5e8797a215c88172225a8856a205a88d6222588856225568915a23568895a265489552245488d5226528954a245288d4a27508994225508993a38506cd8133602cd8033610c983b260cc982b2608c986b1618c585b1614c584b1620c187b061cc186b0618c185b0628bd89af624bd8aae628b989ae62eb58b2d62ab58cac630b18bac632ad8c2b632a98c2a636a58d2963aa18e2863e9d8f2763a9d8fa663c998ea6640958fa56429190a3642899a3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid78 : (records 538 input78).all (valid 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered78 :
    accumulate 1043462006 4194304 (records 538 input78) 0=mask 4194304 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage78 (q : ℕ) (lo : 1043462006 ≤ q) (hi : q < 1047656310) :
    Reach weight (range 132) 7 q :=
  certificate 1043462006 4194304 538 input78 witnessValid78 witnessCovered78 q lo hi


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 967964534≤q) (hi : q<1047656310) :
    Reach weight (range 132) 7 q := by
  by_cases h60 : q<972158838
  · exact coverage60 q (by omega) h60
  by_cases h61 : q<976353142
  · exact coverage61 q (by omega) h61
  by_cases h62 : q<980547446
  · exact coverage62 q (by omega) h62
  by_cases h63 : q<984741750
  · exact coverage63 q (by omega) h63
  by_cases h64 : q<988936054
  · exact coverage64 q (by omega) h64
  by_cases h65 : q<993130358
  · exact coverage65 q (by omega) h65
  by_cases h66 : q<997324662
  · exact coverage66 q (by omega) h66
  by_cases h67 : q<1001518966
  · exact coverage67 q (by omega) h67
  by_cases h68 : q<1005713270
  · exact coverage68 q (by omega) h68
  by_cases h69 : q<1009907574
  · exact coverage69 q (by omega) h69
  by_cases h70 : q<1014101878
  · exact coverage70 q (by omega) h70
  by_cases h71 : q<1018296182
  · exact coverage71 q (by omega) h71
  by_cases h72 : q<1022490486
  · exact coverage72 q (by omega) h72
  by_cases h73 : q<1026684790
  · exact coverage73 q (by omega) h73
  by_cases h74 : q<1030879094
  · exact coverage74 q (by omega) h74
  by_cases h75 : q<1035073398
  · exact coverage75 q (by omega) h75
  by_cases h76 : q<1039267702
  · exact coverage76 q (by omega) h76
  by_cases h77 : q<1043462006
  · exact coverage77 q (by omega) h77
  exact coverage78 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
