import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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

private def caps8 : List (List (Option ℕ)) := [[none,(some 153520371),none,none,none,none,none],[none,(some 153517485),(some 153520432),none,none,none,none],[none,(some 153513756),(some 153517604),(some 153520551),none,none,none],[none,(some 153506295),(some 153514104),(some 153517952),(some 153520899),none,none],[none,(some 153495064),(some 153506838),(some 153514647),(some 153518495),(some 153521442),none],[none,(some 153481985),(some 153496230),(some 153508004),(some 153515813),(some 153519661),(some 153522608)],[none,(some 153464600),(some 153484932),(some 153499177),(some 153510951),(some 153518760),(some 153522608)],[none,(some 153435571),(some 153468448),(some 153488780),(some 153503025),(some 153514799),(some 153522608)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 153392891),(some 153443380),(some 153476257),(some 153496589),(some 153510834),(some 153522608)],[none,(some 153346974),(some 153404665),(some 153455154),(some 153488031),(some 153508363),(some 153522608)],[none,(some 153277256),(some 153361219),(some 153418910),(some 153469399),(some 153502276),(some 153522608)],[none,(some 153191706),(some 153297588),(some 153381551),(some 153439242),(some 153489731),(some 153522608)],[none,(some 153106257),(some 153224583),(some 153330465),(some 153414428),(some 153472119),(some 153522608)],[none,(some 152994454),(some 153156746),(some 153275072),(some 153380954),(some 153464917),(some 153522608)],[none,(some 152854402),(some 153052145),(some 153214437),(some 153332763),(some 153438645),(some 153522608)],[none,(some 152676939),(some 152938365),(some 153136108),(some 153298400),(some 153416726),(some 153522608)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 152413949),(some 152782821),(some 153044247),(some 153241990),(some 153404282),(some 153522608)],[none,(some 152098690),(some 152532275),(some 152901147),(some 153162573),(some 153360316),(some 153522608)],[none,(some 151792020),(some 152260982),(some 152694567),(some 153063439),(some 153324865),(some 153522608)],[none,(some 151443598),(some 151989763),(some 152458725),(some 152892310),(some 153261182),(some 153522608)],[none,(some 151116865),(some 151705024),(some 152251189),(some 152720151),(some 153153736),(some 153522608)],[none,(some 150806373),(some 151485737),(some 152073896),(some 152620061),(some 153089023),(some 153522608)],[none,(some 150156022),(some 151239958),(some 151919322),(some 152507481),(some 153053646),(some 153522608)],[none,(some 149397901),(some 150624984),(some 151708920),(some 152388284),(some 152976443),(some 153522608)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 148476252),(some 149944066),(some 151171149),(some 152255085),(some 152934449),(some 153522608)],[none,(some 147508990),(some 149064411),(some 150532225),(some 151759308),(some 152843244),(some 153522608)],[none,(some 146134669),(some 148188354),(some 149743775),(some 151211589),(some 152438672),(some 153522608)],[none,(some 145052415),(some 147218605),(some 149272290),(some 150827711),(some 152295525),(some 153522608)],[none,(some 143747943),(some 146279498),(some 148445688),(some 150499373),(some 152054794),(some 153522608)],[none,(some 142274458),(some 145215757),(some 147747312),(some 149913502),(some 151967187),(some 153522608)],[none,(some 140589061),(some 143829879),(some 146771178),(some 149302733),(some 151468923),(some 153522608)],[none,(some 138910475),(some 142642746),(some 145883564),(some 148824863),(some 151356418),(some 153522608)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 136799058),(some 141076665),(some 144808936),(some 148049754),(some 150991053),(some 153522608)],[none,(some 134858600),(some 139330613),(some 143608220),(some 147340491),(some 150581309),(some 153522608)],[none,(some 132254635),(some 137799899),(some 142271912),(some 146549519),(some 150281790),(some 153522608)],[none,(some 129714253),(some 135495453),(some 141040717),(some 145512730),(some 149790337),(some 153522608)],[none,(some 127170947),(some 133446524),(some 139227724),(some 144772988),(some 149245001),(some 153522608)],[none,(some 124914224),(some 131448554),(some 137724131),(some 143505331),(some 149050595),(some 153522608)],[none,(some 121127406),(some 129386237),(some 135920567),(some 142196144),(some 147977344),(some 153522608)],[none,(some 116368614),(some 126672670),(some 134931501),(some 141465831),(some 147741408),(some 153522608)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 111086323),(some 122149814),(some 132453870),(some 140712701),(some 147247031),(some 153522608)],[none,(some 105903323),(some 117361900),(some 128425391),(some 138729447),(some 146988278),(some 153522608)],[none,(some 100157255),(some 112437653),(some 123896230),(some 134959721),(some 145263777),(some 153522608)],[none,(some 94821050),(some 108416086),(some 120696484),(some 132155061),(some 143218552),(some 153522608)],[none,(some 91069262),(some 105125106),(some 118720142),(some 131000540),(some 142459117),(some 153522608)],[none,(some 85594728),(some 102132753),(some 116188597),(some 129783633),(some 142064031),(some 153522608)],[none,(some 78876345),(some 97053305),(some 113591330),(some 127647174),(some 141242210),(some 153522608)],[none,(some 71221949),(some 91156743),(some 109333703),(some 125871728),(some 139927572),(some 153522608)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 62999842),(some 84816985),(some 104751779),(some 122928739),(some 139466764),(some 153522608)],[none,(some 54582434),(some 77055686),(some 98872829),(some 118807623),(some 136984583),(some 153522608)],[none,(some 46589878),(some 71120459),(some 93593711),(some 115410854),(some 135345648),(some 153522608)],[none,(some 38788340),(some 64766838),(some 89297419),(some 111770671),(some 133587814),(some 153522608)],[none,(some 31997101),(some 58723134),(some 84701632),(some 109232213),(some 131705465),(some 153522608)],[none,(some 23105699),(some 53814244),(some 80540277),(some 106518775),(some 131049356),(some 153522608)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 8566976),(some 45578951),(some 76287496),(some 103013529),(some 128992027),(some 153522608)],[none,none,(some 33097557),(some 70109532),(some 100818077),(some 127544110),(some 153522608)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 20097089),(some 59076055),(some 96088030),(some 126796575),(some 153522608)],[none,none,(some 6831768),(some 46823122),(some 85802088),(some 122814063),(some 153522608)],[none,none,none,(some 37540313),(some 77531667),(some 116510633),(some 153522608)],[none,none,none,(some 32477125),(some 74552288),(some 114543642),(some 153522608)],[none,none,none,(some 21441038),(some 71456091),(some 113531254),(some 153522608)],[none,none,none,(some 1661987),(some 61432392),(some 111447445),(some 153522608)],[none,none,none,none,(some 43737150),(some 103507555),(some 153522608)],[none,none,none,none,(some 31842079),(some 93752203),(some 153522608)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 54073389),(some 114483086)],[none,none,none,none,none,(some 52668571),(some 114483086)],[none,none,none,none,none,(some 49785574),(some 114483086)],[none,none,none,none,none,(some 45273452),(some 114483086)],[none,none,none,none,none,(some 41281864),(some 114483086)],[none,none,none,none,none,(some 41281864),(some 114483086)]]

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
private def input79 : ℕ := 0x102a65d09028a5a08e2aad888f3aa9788c38ad7099409570904ea5589d4a9950a04a9d408e54d889aa6a46553222ab5890010e0c0047060013830829b98410dcc2076e60873630235b18518d8c18c6c6204b630455a98526d4c3906a6207b531635a9832ed0c115686149b431645a18a22d0c60f6862c7b43105d99892cccc39566620a333184d998a26ccc692666348b33026d918234c8c31964614cb230665918232c8c6166462cb323204d919124c8c21c62608e3130e69898634c4c29a62620cb131861898a30c4c41862638bb131c59898f2ac4c71562634ab132051898f28c4c29c6060ce3030471818138c0c41b6061cdb03026d818b32c0c51960624cb030e6581902ec0c71660644ab031c55819128c0c8146060cfaf3047d79803ebcc29e5e610f2f30079798b3abcc49d5e620eaf31871798938bcc71b5e62cdaf32069799132bcc7995e644c2f31e6179962ebcca975e650baf3265d79942abcc1a15c61902e30a81718140b8c61f5c62cfae3147d718d3cb8c61e5c62cf2e3147971913ab8c81d5c63ceae32671719238b8c81c5c63ce2e3266d719136b8ca1a5c658cae32a65719730b8cb185c6110ad30085698840b4c3a05a61102d30481698e3eb4c69f5a62cfad31a79698c3cb4c89d5a640ead31e75699338b4c91c5a654dad3286d699734b4cb1a5a654d2d32869699632b4ca995a60912c30289618044b0c3a15860d0ac30485618940b0c32058640fac31e7d618e3eb0c69f5863cf2c31a7961943ab0c99d58648eac32275619538b0ca1c5864ce2c32e6d619636b0ca1b58660d2c32c69618346acc123566051ab3008d598644acc2a25661112b30689598244acc0a2566210ab30e85598c40acc5205664cfab3227d59903eacc99e56648f2b32c7559953aacca1d5665ce2b32c71599736accc9a56660d2b3049551814aa8c2245460d22a30491518148a8c0245461d1aa30c8d518546a8c2235460d1aa3048d518a44a8c4a25462112a30e89518644a8c2a2546390aa31685518f40a8c7205463502a32c7d51953ea8ca1f5465cf2a32c7951943ca8cc1d5465ceaa33271519838a8cd1b54664daa3326951844aa4c1a5526092a93029549804aa4c2245260d22930291498048a4c4235261d1a930c8d498446a4c5a25262512930e89498c42a4c8205263d02931c81498d40a4cb9f52658fa932a7d49943ea4cb9e52658f2932a7949943ca4cc1d52664e293346d499936a4c2265060d3283049941814ca0c026506212a830e9541864aa0c2255060d2a831291418848a0c3a4506152283188d418b46a0c523506251a83108d418d44a0c622506490a832285419042a0c7a15064d02832481419140a0cc1f5065cfa83307941973ca0cd1d50664ea833671419a38a0c4264e61d32730c9939854c9cc2264e60d3273169539894a9cc4254e61d2a731891398b489cc5244e62522731091398e469cc6a34e6311a73168d3991449cc8224e63d12731c89398d449cca214e64d0a7324853991429ccba04e65902732a813994409ccd1f4e664fa73307d399a3c9ccc1e4e670ea733675398f4a98c7254c6352a63189531904898c7244c6352263268d31924698c8234c63d1a632a8931944498c9a24c64912632e8531964298caa14c6610263387d319b3e98ce9e4c670f263367931934894c9244a64522532091298f4894caa34a6511a53268d29924694cba24a65912532a8929944494cca14a6610a53348129994094ce9f4a670fa533a7929964690caa3486511a43268d21974490cb22486551243328521984290cd204866502433a7d219d3c90cc224666d0a3334851999428cce204666d02333c7d199c4288cda14467502233881119f4084cf204262dc20a70825c2087081dc20670815c2047080dc20270805c20070839ba0d6e831ba0b6e829ba096e821ba076e845b2106c83db20e6c835b20c6c82db20a6c85daa166a855aa146a84daa186885da21668855a214688699a19668619a1d64871921b648699219648758a1c6286d8a1e60875821c6086d821f5e8797a225c88572205c8896a215a8816a23588896221588955a245688d5a22568995225548915223548994a25528914a27508994225508e141b3604cd80b3600cd84b2610c983b260cc982b261ac58631616c58531612c5883061ec1873061ac18630628bd89af624bd8aae628b989ae62eb58b2d62ab58cac630b18cab630ad8caa636a58d2963ca18ea8638a18fa763c9d8ea7640998fa663c9990256429191236428d9a3b37

private def chunk0_b79 : List Record := records 48 0xb3600cd84b2610c983b260cc982b261ac58631616c58531612c5883061ec1873061ac18630628bd89af624bd8aae628b989ae62eb58b2d62ab58cac630b18cab630ad8caa636a58d2963ca18ea8638a18fa763c9d8ea7640998fa663c9990256429191236428d9a3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b79 : chunk0_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk0_b79 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b79 : accumulate 1047656310 4194304 chunk0_b79 0 = state0_b79 := by
  decide +kernel

private def chunk1_b79 : List Record := records 48 0x61a21768859a21568851a21a668659a1866875921c6486d921a64865921d628718a1b62879821d60871821b6087d7a1e5e88972215c88172225a8856a205a88d6222588856225568915a23568895a265489552245488d5226528954a245289d4226508954238506cd81336

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b79 : chunk1_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk1_b79 state0_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b79 : accumulate 1047656310 4194304 chunk1_b79 state0_b79 = state1_b79 := by
  decide +kernel

private def chunk2_b79 : List Record := records 48 0x74fa433a792198448ccda1466690a333285199c408ccda046678fa333885119b4288cea04467102233e81099e4084c5b8414e104b8410e103b840ce102b8408e101b8404e100b8400e1073741add0637416dd0537412dd043740edd08b6420d907b641cd906b6418d905b6414d90bb542cd50ab5428d509b54

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b79 : chunk2_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk2_b79 state1_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b79 : accumulate 1047656310 4194304 chunk2_b79 state1_b79 = state2_b79 := by
  decide +kernel

private def chunk3_b79 : List Record := records 48 0x268d31924698c8234c63d1a632a8931944498c9a24c64912632e8531964298caa14c6610263387d319b3e98ce9e4c670f263367931934894c9244a64522532091298f4894caa34a6511a53268d29924694cba24a65912532a8929944494cca14a6610a53348129994094ce9f4a670fa533a7929964690caa3486511a43268d21974490cb22486551243328521984290cd20486650243

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b79 : chunk3_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk3_b79 state2_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b79 : accumulate 1047656310 4194304 chunk3_b79 state2_b79 = state3_b79 := by
  decide +kernel

private def chunk4_b79 : List Record := records 48 0x3671419a38a0c4264e61d32730c9939854c9cc2264e60d3273169539894a9cc4254e61d2a731891398b489cc5244e62522731091398e469cc6a34e6311a73168d3991449cc8224e63d12731c89398d449cca214e64d0a7324853991429ccba04e65902732a813994409ccd1f4e664fa73307d399a3c9ccc1e4e670ea733675398f4a98c7254c6352a63189531904898c7244c6352263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b79 : chunk4_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk4_b79 state3_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b79 : accumulate 1047656310 4194304 chunk4_b79 state3_b79 = state4_b79 := by
  decide +kernel

private def chunk5_b79 : List Record := records 48 0x1c81498d40a4cb9f52658fa932a7d49943ea4cb9e52658f2932a7949943ca4cc1d52664e293346d499936a4c2265060d3283049941814ca0c026506212a830e9541864aa0c2255060d2a831291418848a0c3a4506152283188d418b46a0c523506251a83108d418d44a0c622506490a832285419042a0c7a15064d02832481419140a0cc1f5065cfa83307941973ca0cd1d50664ea83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b79 : chunk5_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk5_b79 state4_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b79 : accumulate 1047656310 4194304 chunk5_b79 state4_b79 = state5_b79 := by
  decide +kernel

private def chunk6_b79 : List Record := records 48 0xc8d518546a8c2235460d1aa3048d518a44a8c4a25462112a30e89518644a8c2a2546390aa31685518f40a8c7205463502a32c7d51953ea8ca1f5465cf2a32c7951943ca8cc1d5465ceaa33271519838a8cd1b54664daa3326951844aa4c1a5526092a93029549804aa4c2245260d22930291498048a4c4235261d1a930c8d498446a4c5a25262512930e89498c42a4c8205263d0293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b79 : chunk6_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk6_b79 state5_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b79 : accumulate 1047656310 4194304 chunk6_b79 state5_b79 = state6_b79 := by
  decide +kernel

private def chunk7_b79 : List Record := records 48 0x1a7961943ab0c99d58648eac32275619538b0ca1c5864ce2c32e6d619636b0ca1b58660d2c32c69618346acc123566051ab3008d598644acc2a25661112b30689598244acc0a2566210ab30e85598c40acc5205664cfab3227d59903eacc99e56648f2b32c7559953aacca1d5665ce2b32c71599736accc9a56660d2b3049551814aa8c2245460d22a30491518148a8c0245461d1aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b79 : chunk7_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk7_b79 state6_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b79 : accumulate 1047656310 4194304 chunk7_b79 state6_b79 = state7_b79 := by
  decide +kernel

private def chunk8_b79 : List Record := records 48 0x2671719238b8c81c5c63ce2e3266d719136b8ca1a5c658cae32a65719730b8cb185c6110ad30085698840b4c3a05a61102d30481698e3eb4c69f5a62cfad31a79698c3cb4c89d5a640ead31e75699338b4c91c5a654dad3286d699734b4cb1a5a654d2d32869699632b4ca995a60912c30289618044b0c3a15860d0ac30485618940b0c32058640fac31e7d618e3eb0c69f5863cf2c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b79 : chunk8_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk8_b79 state7_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b79 : accumulate 1047656310 4194304 chunk8_b79 state7_b79 = state8_b79 := by
  decide +kernel

private def chunk9_b79 : List Record := records 48 0x26d818b32c0c51960624cb030e6581902ec0c71660644ab031c55819128c0c8146060cfaf3047d79803ebcc29e5e610f2f30079798b3abcc49d5e620eaf31871798938bcc71b5e62cdaf32069799132bcc7995e644c2f31e6179962ebcca975e650baf3265d79942abcc1a15c61902e30a81718140b8c61f5c62cfae3147d718d3cb8c61e5c62cf2e3147971913ab8c81d5c63ceae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b79 : chunk9_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk9_b79 state8_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b79 : accumulate 1047656310 4194304 chunk9_b79 state8_b79 = state9_b79 := by
  decide +kernel

private def chunk10_b79 : List Record := records 48 0x1635a9832ed0c115686149b431645a18a22d0c60f6862c7b43105d99892cccc39566620a333184d998a26ccc692666348b33026d918234c8c31964614cb230665918232c8c6166462cb323204d919124c8c21c62608e3130e69898634c4c29a62620cb131861898a30c4c41862638bb131c59898f2ac4c71562634ab132051898f28c4c29c6060ce3030471818138c0c41b6061cdb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b79 : chunk10_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk10_b79 state9_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b79 : accumulate 1047656310 4194304 chunk10_b79 state9_b79 = state10_b79 := by
  decide +kernel

private def chunk11_b79 : List Record := records 28 0x102a65d09028a5a08e2aad888f3aa9788c38ad7099409570904ea5589d4a9950a04a9d408e54d889aa6a46553222ab5890010e0c0047060013830829b98410dcc2076e60873630235b18518d8c18c6c6204b630455a98526d4c3906a6207b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b79 : chunk11_b79.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b79 : ℕ := eval% accumulate 1047656310 4194304 chunk11_b79 state10_b79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b79 : accumulate 1047656310 4194304 chunk11_b79 state10_b79 = state11_b79 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b79 :
    records 556 input79 = chunk0_b79 ++ (chunk1_b79 ++ (chunk2_b79 ++ (chunk3_b79 ++ (chunk4_b79 ++ (chunk5_b79 ++ (chunk6_b79 ++ (chunk7_b79 ++ (chunk8_b79 ++ (chunk9_b79 ++ (chunk10_b79 ++ (chunk11_b79))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid79 : (records 556 input79).all (valid 7) = true := by
  rw [partition_b79]
  simp only [List.all_append, valid0_b79, valid1_b79, valid2_b79, valid3_b79, valid4_b79, valid5_b79, valid6_b79, valid7_b79, valid8_b79, valid9_b79, valid10_b79, valid11_b79, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b79 : state11_b79 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered79 :
    accumulate 1047656310 4194304 (records 556 input79) 0 = mask 4194304 := by
  calc
    accumulate 1047656310 4194304 (records 556 input79) 0 = state11_b79 := by
      rw [partition_b79, accumulate_append, edge0_b79, accumulate_append, edge1_b79, accumulate_append, edge2_b79, accumulate_append, edge3_b79, accumulate_append, edge4_b79, accumulate_append, edge5_b79, accumulate_append, edge6_b79, accumulate_append, edge7_b79, accumulate_append, edge8_b79, accumulate_append, edge9_b79, accumulate_append, edge10_b79, edge11_b79]
    _ = mask 4194304 := lastMask_b79

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage79 (q : ℕ) (lo : 1047656310 ≤ q) (hi : q < 1051850614) :
    Reach weight (range 132) 7 q :=
  certificate 1047656310 4194304 556 input79 witnessValid79 witnessCovered79 q lo hi

private def input80 : ℕ := 0x591a55e2351a95c21d2a85c2392a958261028582812a650248c3e21c85e90f3cf489a27445143822cad992156bc93295c4102b83062db98212dcc2886e6143b730c2db18516d8c2156a604ab530451a98128d4c0146a60c9b531641a98820d4c40f6a62c6b53085da1802ed0c0166860cab430455a18628d0c2946860ca3430e4da18a24d0c3126862c7b431835a18330ccc39766618b3331845998f20ccc68f66604db230469918034c8c1996461cc3230c61918e2cc8c714646409b231a4d918138c4c39a62620cb131e5d89902cc4c894626409b13067581823ac0c09d60618e3030a71818138c0c39b60618db031669818834c0c39a6062cc3032059818f2cc0c71660648ab03205581853ebcc11f5e618f2f30679798b3abcc51d5e620eaf31c6d798d36bcc81a5e63cd2f32661799030bccb175e654baf3285d79942abcc2215c6090ae30285718340b8c1205c60502e31c7d718d3eb8c51f5c638f2e31a79718c3cb8c91d5c63ceae32671719436b8c99b5c648dae3226d719734b8cb1a5c654d2e32869719732b8cb195c65cc2e30a85698242b4c4205a61d02d30c81698440b4c69f5a63cf2d31c79698d3cb4c81d5a63cead32671699238b4c89c5a658dad32a6d699336b4cb9a5a658d2d32869699732b4c1a25860512c31085618742b0c2215860d0ac31081618740b0c79f58638fac31a7d61913cb0c81e58650eac3267561923ab0cb9c58658e2c32871619736b0cb1b58660d2c32e69619832b0c1a3566091ab30e89598644acc1a25660512b31685598a42acc4a1566210ab30e85598e40acc6205662d02b3267d59943cacc99e56648f2b3227959953aacca1d56660e2b32e71599836accc9a56660d2b3069551824aa8c0a5546012aa30891518348a8c1245460522a30091518846a8c3a3546191aa3088d518346a8c5a25462912a31289518844a8c322546390aa31885519140a8c7205463502a32c7d51953ea8ca1f5465cf2a32c7951943ca8cc1d54668e2a33271519838a8cd1b5460132930a9549844aa4c1a5526092a93029549804aa4c2a45260d22930491498048a4c4a35261d1a930c8d498546a4c6225262d12931489498944a4c422526410a931e85498e42a4c6215264502932081498f40a4cb9f52658fa932a7d49943ea4cb9e52658f293327549983aa4cc9c52668da93326d49844ca0c1a6506093283029941804ca0c4a5506212a830e9541864aa0c2a5506112a831491418948a0c4245061d22830c91418548a0c623506291a83128d418e44a0c6a25063112832485419142a0c8215063d0a832881419340a0c9205064502832e7d41983ca0cd9d50668ea83367141894c9cc4264e61932730a9939844c9cc6254e62d2a73149539894a9cc4254e63122731691398a489cc4a44e6391a731a8d398c469cc8a24e64112731e893994429cc9a14e6490a732e813996409ccaa04e6510273347d39993e9ccc1f4e668f2733279399c3a9ccd9d4e6412a631e95318e4a98c6a54c64522632091318f4898c7244c6352263268d31914698c8234c65912632a8931944498c9a24c6610a632e8531964298cca04c66102633a7d319c3e98cd9f4c674f2633879319b3c98c9a44a6492253229129904894cb234a6551a53288d29934694cba24a65912532a8929944494cca14a6610a53348129994094ce9f4a674f2532e8d21964690caa3486511a43268d21974490cb22486551243348521994290cc214866d0243348121994090ce9f4866512333089199b428ccd21466650a333a81199c408ccda046678fa333a85119c4288cda14467502233e81099e4084c5b8414e104b8410e103b840ce102b8408e101b8404e100b841cdd06b7418dd05b7414dd04b7410dd0936422d9083641ed9073641ad90636416d90c3542ed50b3542ad50a35426d50c3442ed10b3442ad10a34436cd0d33432cd0c3343ac90e32436c90d32432c90eb1438c50db143ec10f3043ac10e30440bd0faf43cbd112e442b9102e444b510ad446b1112c44aad122b446ad112b44ca912aa448a9132944aa5122944ea11328470a119b0366c099b0166c019b0a64c25930864c1d930664c358b0c62c2d8b0a62c258b1160c41830f60c39830d60c3183155ec517b135ec497b165cc5573145cc4d73175ac596b155ac65631858c655b1856c65531b52c694b1f50c79431d50c7d3b1e4ec753b204cc7d331e4cc812b2148c891b2146cd5da3b37

private def chunk0_b80 : List Record := records 48 0x864c1d930664c358b0c62c2d8b0a62c258b1160c41830f60c39830d60c3183155ec517b135ec497b165cc5573145cc4d73175ac596b155ac65631858c655b1856c65531b52c694b1f50c79431d50c7d3b1e4ec753b204cc7d331e4cc812b2148c891b2146cd5da3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b80 : chunk0_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk0_b80 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b80 : accumulate 1051850614 4194304 chunk0_b80 0 = state0_b80 := by
  decide +kernel

private def chunk1_b80 : List Record := records 48 0x55a2146886d9a1a668659a1866875921c6486d921a64865921d628718a1b6287d821e60875821c608817a1f5e8797a225c88572205c8896a215a88d6222588955a245688d5a22568995225548915226528954a245289d4226508e14233606cd8133602cd8033614c984b26

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b80 : chunk1_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk1_b80 state0_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b80 : accumulate 1051850614 4194304 chunk1_b80 state0_b80 = state1_b80 := by
  decide +kernel

private def chunk2_b80 : List Record := records 48 0x1b428ccd21466650a333a81199c408ccda046678fa333a85119c4288cda14467502233e81099e4084c5b8414e104b8410e103b840ce102b8408e101b8404e100b841cdd06b7418dd05b7414dd04b7410dd0936422d9083641ed9073641ad90636416d90c3542ed50b3542ad50a35426d50c3442ed10b344

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b80 : chunk2_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk2_b80 state1_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b80 : accumulate 1051850614 4194304 chunk2_b80 state1_b80 = state2_b80 := by
  decide +kernel

private def chunk3_b80 : List Record := records 48 0x288931934498cc214c65d0a632c8531994098cc204c674fa63387d319b3e98ce9e4c670f263367931934894c9244a6452253209129964694caa34a6511a53268d29974494cb224a6551253288929994294cc214a66902533281299d3e94ce9e4a65d1a432c8d21954690ca234864d1a432e8921964490caa2486690a43328521984290cda04866902433281219d3e90cca2466611233

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b80 : chunk3_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk3_b80 state2_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b80 : accumulate 1051850614 4194304 chunk3_b80 state2_b80 = state3_b80 := by
  decide +kernel

private def chunk4_b80 : List Record := records 48 0x129939884c9cc3264e61532730899398c4a9cc5a54e6292a73129539884a9cc6244e62d227314913989489cc7234e6351a73188d3991449cc8224e63d127328853993429cc9214e65d02732c813995409cca204e668fa73327d39983e9ccd1e4e664f2733875399b3a9cc8254c63d2a631c95318d4a98c8a44c64122631e91318e4898c6a44c64d1a63228d31904698cb224c6551263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b80 : chunk4_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk4_b80 state3_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b80 : accumulate 1051850614 4194304 chunk4_b80 state3_b80 = state4_b80 := by
  decide +kernel

private def chunk5_b80 : List Record := records 48 0x1e8149973ea4cb1f52654fa93287d49973ca4cb1e52664ea933075499938a4cd1b52664da93089941834ca0c126506053283009941894aa0c4255061d2a830c9541854aa0c2255062922831291418848a0c3a45061922830a91418c46a0c523506251a831c89418d44a0c622506490a832285419042a0c7a15065102832681419240a0c8a05065cfa833079419b3aa0cd1d5066ce283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b80 : chunk5_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk5_b80 state4_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b80 : accumulate 1051850614 4194304 chunk5_b80 state4_b80 = state5_b80 := by
  decide +kernel

private def chunk6_b80 : List Record := records 48 0x68d518b44a8c5225462512a31089518644a8c721546310aa32281518e40a8c6a054658faa32a7d51943ea8cb9e54658f2a3287951983aa8cd1c54664e2a33071519a36a8c026526152a93089549834aa4c125526052a930095498548a4c1a45260922930091498946a4c3a3526191a930a8d498c44a4c5a25262912931289498844a4c8215263d0a931c85498c42a4c8a0526410293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b80 : chunk6_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk6_b80 state5_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b80 : accumulate 1051850614 4194304 chunk6_b80 state5_b80 = state6_b80 := by
  decide +kernel

private def chunk7_b80 : List Record := records 48 0x2475619738b0cb1c58650e2c32e6d619636b0cc1a5865cd2c33065618346acc1235661d12b30c89598344acc0a25662d0ab31485598942acc4215661d0ab31c81598c40acc5a05664cfab3287959933cacc91e56644f2b32a7559943aaccc1c5665ce2b3306d599934accc1a5660d2aa3049551814aa8c0255461122a30691518248a8c0a45460122a3108d518746a8c323546111aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b80 : chunk7_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk7_b80 state6_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b80 : accumulate 1051850614 4194304 chunk7_b80 state6_b80 = state7_b80 := by
  decide +kernel

private def chunk8_b80 : List Record := records 48 0x286d719336b8c91b5c644dae32e69719634b8ca9a5c650d2e32e65719632b8cb985c6150ad30485698840b4c3a05a61902d30881698d3eb4c79e5a638f2d31a7969903ab4c79d5a64ce2d32471699138b4cb1b5a654dad3266d699734b4cb1a5a650d2d32e65698344b0c0a2586210ac30e85618442b0c1a15862102c30e81618f3eb0c71f58634fac3227961903cb0ca1d5864ceac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b80 : chunk8_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk8_b80 state7_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b80 : accumulate 1051850614 4194304 chunk8_b80 state7_b80 = state8_b80 := by
  decide +kernel

private def chunk9_b80 : List Record := records 48 0x47581813ac0c31c60614e3030271818736c0c31b6062cd3031069818734c0c59860640b3031e59818e2cc0c91560640ab030a7d79823ebcc31e5e60cf2f31675798a3abcc41d5e638daf31a6d799034bcc79a5e64cc2f3206179962ebcca975e650baf32855798442b8c1215c6050ae30681718240b8c0a05c638fae31a7d718a3eb8c71e5c634f2e3187971923ab8c79d5c64ce2e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b80 : chunk9_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk9_b80 state8_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b80 : accumulate 1051850614 4194304 chunk9_b80 state8_b80 = state9_b80 := by
  decide +kernel

private def chunk10_b80 : List Record := records 48 0xa2db1842ad4c0956a608a3530251a98028d4c1936a62c83531041a9881ed4c58d6a610bb43005da1802cd0c19568608ab430c51a18528d0c1946861c9b431449a18624d0c58f686306b43066199872eccc316666308b331e41998d1eccc09b64608d3230069918332c8c39864618c3231c59918e28c8c813646349b230271898734c4c4196263cbb132059899128c4c8136260ceb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b80 : chunk10_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk10_b80 state9_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b80 : accumulate 1051850614 4194304 chunk10_b80 state9_b80 = state10_b80 := by
  decide +kernel

private def chunk11_b80 : List Record := records 20 0xb234abc46a352b843a550b8472552b04c2050b050254ca049187c4390bd21e79e91344e88a28704595b3242ad792652b882057060c5b730425b98510dcc2876e6185b63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b80 : chunk11_b80.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b80 : ℕ := eval% accumulate 1051850614 4194304 chunk11_b80 state10_b80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b80 : accumulate 1051850614 4194304 chunk11_b80 state10_b80 = state11_b80 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b80 :
    records 548 input80 = chunk0_b80 ++ (chunk1_b80 ++ (chunk2_b80 ++ (chunk3_b80 ++ (chunk4_b80 ++ (chunk5_b80 ++ (chunk6_b80 ++ (chunk7_b80 ++ (chunk8_b80 ++ (chunk9_b80 ++ (chunk10_b80 ++ (chunk11_b80))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid80 : (records 548 input80).all (valid 7) = true := by
  rw [partition_b80]
  simp only [List.all_append, valid0_b80, valid1_b80, valid2_b80, valid3_b80, valid4_b80, valid5_b80, valid6_b80, valid7_b80, valid8_b80, valid9_b80, valid10_b80, valid11_b80, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b80 : state11_b80 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered80 :
    accumulate 1051850614 4194304 (records 548 input80) 0 = mask 4194304 := by
  calc
    accumulate 1051850614 4194304 (records 548 input80) 0 = state11_b80 := by
      rw [partition_b80, accumulate_append, edge0_b80, accumulate_append, edge1_b80, accumulate_append, edge2_b80, accumulate_append, edge3_b80, accumulate_append, edge4_b80, accumulate_append, edge5_b80, accumulate_append, edge6_b80, accumulate_append, edge7_b80, accumulate_append, edge8_b80, accumulate_append, edge9_b80, accumulate_append, edge10_b80, edge11_b80]
    _ = mask 4194304 := lastMask_b80

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage80 (q : ℕ) (lo : 1051850614 ≤ q) (hi : q < 1056044918) :
    Reach weight (range 132) 7 q :=
  certificate 1051850614 4194304 548 input80 witnessValid80 witnessCovered80 q lo hi

private def input81 : ℕ := 0x10fac5c25d1a65a274fa55a21d3a9582652a756230ebf2186df90e38f886a47645903b214a9c11f46dc8ba96c42d6b4234b5812056c08087706081b83082db9851ad8c08c6c61c5363045da9842ad4c2946a6209b530c4da98426d4c3916a6188b531041a98a1ed4c1976860cb3430a55a18628d0c293686347b43125d998b2cccc49566620ab331651998b26ccc11b64600db230869918334c8c11a64618cb231a59918c2ac8c89364600eb130671898138c4c51a62620d3130a69898a32c4c61862638bb132259898f2cc4c8156263cab131e51899226c4c8936260ceb03047581813ac0c01d60618e3030671818834c0c39a6062ccb031861818e2ec0c8166063cab032251819028c0c794606489b030a7d79833ebcc11f5e604faf3107979863cbcc29e5e62ceaf3147579883abcc69c5e630e2f31c6d799134bcc81a5e63cd2f32465799132bcc9985e644c2f32c5d79952ebcc2215c60d0ae30e81718640b8c2a05c61102e31a7d718b3eb8c71e5c63ceae32671719536b8ca1b5c64cdae3246d719734b8cb1a5c650d2e32e65718044b4c2215a6090ad30085698940b4c4205a61902d30881698f3eb4c71f5a630fad31c79698d3cb4c91d5a650e2d32c6d699534b4c1a25860912c30289618044b0c4a1586190ac30a85618442b0c5a05862502c30e8161903eb0c79f58638fac3247961913cb0c79e58658eac32a7561943ab0c99d58658e2c32a71619736b0cb1b58660d2c33065618048acc1a3566091ab3028d598046acc4225661d12b30c89598444acc1a2566310ab31285598e40acca1f5664cfab3247d59913eacc99e56648f2b32e7559963aacca9d56660e2b32e71599936accc1b566112aa3069551814aa8c0255461522a30891518348a8c1245460522a30091518946a8c423546191aa30a8d518b44a8c5225462112a30e89518e42a8c6a1546310aa32281518f40a8cb9f54658faa3287d51973ca8cb1e54654f2a3287951993aa8cc1d54668e2a33271519a36a8cc9b546053293009949864aa4c2a5526112a93069549824aa4c0a5526012a930e91498648a4c2a45261122930691498248a4c0a4526291a93128d498846a4c3235263112931689498944a4c821526390a931a85499240a4c8a05264102931e8149973ea4cb1f5265cf2932c7949953ca4cc9d52660ea933271499a36a4c326506153283069941824ca0c0a6506013283129541884aa0c3a5506192a830a95418b48a0c5245062522831091418748a0c6235062d1a83148d418946a0c7225063112832685419242a0c8a1506410a831e85419440a0c9a050660fa83327941983ca0cd9d50664ea83367141894c9cc4264e61d32730c9939854c9cc6254e62d2a73149539894a9cc6244e62d22731491398f469cc6a34e6311a7324893991449cc8224e63d12732c853995429cca214e64d0a732e813996409ccaa04e6510273347d39993e9ccd1e4e664f2733875399b3a9cc8254c63d2a631c95318d4a98c9244c64522631e91318e4898c9a34c6491a63228d31964498ca224c64d1263308531974298cca04c66102633a7d319c3e98cd9f4c674f263387931934894c9244a64522532c8d29954694ca234a64d1a532e8929964494caa24a6690a53328529984294cda04a66902533a7d29974690cb23486551a43288d21984490cba2486591243348521994290cc214866d02433481219e3e90cca24666112333885199b428ccd214667502333881199b408ccea1446710a233685119d4088cfa042679021316e10538412e1043840ee1033840ae10238406e10138402e1083741edd073741add0637416dd0537412dd0936422d9083641ed9073641ad90636430d50bb542cd50ab5428d50cb4430d10bb442cd10ab4428d10db3434cd0cb3430cd0eb2438c90db2434c90f3143ac50e31436c50fb043cc10eb0438c1102f43ebd0f2f444b910ae440b911ad444b510ad446b1112c44aad122b446ad112b44ca912aa448a9132944aa5122944ea11328470a159b0466c0d9b0266c059b0066c29930964c21930764c19930e62c358b0c62c2d8b0a62c258b1160c41830f60c39830d60c557b145ec4d7b165cc5573145cc4d73175ac596b1958c61631956c615b1b52c7d431e50c75431f4ec793b1d4ec81331f4cc7933204ac89232148c891b2146cd5da3b37

private def chunk0_b81 : List Record := records 48 0x66c29930964c21930764c19930e62c358b0c62c2d8b0a62c258b1160c41830f60c39830d60c557b145ec4d7b165cc5573145cc4d73175ac596b1958c61631956c615b1b52c7d431e50c75431f4ec793b1d4ec81331f4cc7933204ac89232148c891b2146cd5da3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b81 : chunk0_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk0_b81 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b81 : accumulate 1056044918 4194304 chunk0_b81 0 = state0_b81 := by
  decide +kernel

private def chunk1_b81 : List Record := records 48 0x59a21568851a21b668699a19668619a1d64871921b64869921e628758a1c6286d8a1f60879821d6087182205e87d7a1e5e88972215c88172235a8896a215a88d6222588955a245688d5a22568995225548915226528954a245289d4226508e142b3608cd81b3604cd80b36

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b81 : chunk1_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk1_b81 state0_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b81 : accumulate 1056044918 4194304 chunk1_b81 state0_b81 = state1_b81 := by
  decide +kernel

private def chunk2_b81 : List Record := records 48 0xca24666112333885199b428ccd214667502333881199b408ccea1446710a233685119d4088cfa042679021316e10538412e1043840ee1033840ae10238406e10138402e1083741edd073741add0637416dd0537412dd0936422d9083641ed9073641ad90636430d50bb542cd50ab5428d50cb4430d10bb44

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b81 : chunk2_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk2_b81 state1_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b81 : accumulate 1056044918 4194304 chunk2_b81 state1_b81 = state2_b81 := by
  decide +kernel

private def chunk3_b81 : List Record := records 48 0x249131914898c7a44c6392263268d31924698c8a34c6591263288931934498cc214c65d0a63328131984098ce9f4c670fa63367d319d3c98ce1e4c64d2253249129914894cb234a6551a53288d29934694cba24a65912532a89299a4294cca14a6610a533681299a4094ce9f4a65d1a432c8d21954690ca234866112432e8921964490cd21486650a433085219b4090cd2048678fa43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b81 : chunk3_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk3_b81 state2_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b81 : accumulate 1056044918 4194304 chunk3_b81 state2_b81 = state3_b81 := by
  decide +kernel

private def chunk4_b81 : List Record := records 48 0x2285419042a0c7a1506510283268141983ea0cc9e50660f283367541993aa0cd9c506253273109939874c9cc3264e61532731895398b4a9cc5254e6252a731891398b489cc5244e63d1a731a8d398c469cc9224e64512732089398f449ccb214e6550a7328853993429ccba04e65902732a813994409ccd1f4e664fa73347939993c9cce1d4e66cea732095318f4a98c7254c6352a63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b81 : chunk4_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk4_b81 state3_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b81 : accumulate 1056044918 4194304 chunk4_b81 state3_b81 = state4_b81 := by
  decide +kernel

private def chunk5_b81 : List Record := records 48 0x291498a46a4c4a3526211a930c8d498c44a4c5a25262512932085498e42a4c6a15264902932281499040a4c7a05265cfa932c7d49973ca4cb1e52654f293327549983aa4cc9c52668da930c9941854ca0c1a6506093283029941804ca0c4a5506212a830e9541864aa0c2a55062d22831491418948a0c4245061d2283188d418b46a0c523506251a831c89418c44a0c9a1506490a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b81 : chunk5_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk5_b81 state4_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b81 : accumulate 1056044918 4194304 chunk5_b81 state4_b81 = state5_b81 := by
  decide +kernel

private def chunk6_b81 : List Record := records 48 0x95518548a8c2245460d22a30491518148a8c024546251aa3108d518646a8c2a35462d12a31489518844a8c3a2546390aa31a85518c42a8c8a05463d02a32e7d51963ea8ca1f5465cf2a32c7951953ca8ca1e54664eaa33075519a38a8cc9c54668daa3326d51814ca4c026526192a930a9549844aa4c1a5526092a93029549804aa4c3a45261922930a91498448a4c1a4526092293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b81 : chunk6_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk6_b81 state5_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b81 : accumulate 1056044918 4194304 chunk6_b81 state5_b81 = state6_b81 := by
  decide +kernel

private def chunk7_b81 : List Record := records 48 0x1681618940b0c3a058640fac31e7d618e3eb0c91e58644f2c31e7961963ab0ca9d58650eac32675619638b0ca9c5865cdac32c6d619834b0cc195860122b3068d598246acc0a3566011ab31089598744acc3225661112b30689598c42acc4a15663902b3287d59933eacc91f56644fab3267959923caccb9d56658eab32a75599838accb9c56664dab3306d59844aa8c1a5546052aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b81 : chunk7_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk7_b81 state6_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b81 : accumulate 1056044918 4194304 chunk7_b81 state6_b81 = state7_b81 := by
  decide +kernel

private def chunk8_b81 : List Record := records 48 0x2661799130bccb175e654baf30885718342b8c3a05c61902e30a81718440b8c69f5c62cfae31c79718f3ab8c99c5c654dae3286d719336b8c91b5c65cd2e32c69719434b8cb995c60112d30885698242b4c0215a62502d31081698640b4c2205a63cfad31c7d698c3eb4c71e5a634f2d32475699438b4cb1b5a654d2d30689618244b0c0a25860112c31285618642b0c2a1586110ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b81 : chunk8_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk8_b81 state7_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b81 : accumulate 1056044918 4194304 chunk8_b81 state7_b81 = state8_b81 := by
  decide +kernel

private def chunk9_b81 : List Record := records 48 0x1469898834c4c29a62628cb131861898e2ec4c8966263cb3132055898f2ac4c794626489b13224d89833ac0c11d60604eb030075818638c0c19c60620d3030e69818b32c0c61860638bb032059818f2ac0c89460640a3031e51819226c0c29f5e60cfaf3047d79813ebcc41e5e618f2f30a79798b3abcc51d5e620eaf31a71798c38bcc71b5e644d2f32069798f34bcc9195e644caf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b81 : chunk9_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk9_b81 state8_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b81 : accumulate 1056044918 4194304 chunk9_b81 state8_b81 = state9_b81 := by
  decide +kernel

private def chunk10_b81 : List Record := records 48 0x1a91d91640ec852a7047d1b722ea5b10b5ad08d2d604815b02021dc18206e0c20b6e6146b630231b18714d8c1176a610ab530a51a98826d4c3136a6109b530e45a98622d4c4106a6287b53065da1832cd0c29568618a3430a4da18d1ed0c4976662cb333125599882accc5946662c9b33046d918036c8c21a6460cd3230469918632c8c69664630ab23224d91803ac4c19c62604e313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b81 : chunk10_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk10_b81 state9_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b81 : accumulate 1056044918 4194304 chunk10_b81 state9_b81 = state10_b81 := by
  decide +kernel

private def chunk11_b81 : List Record := records 8 0x43eb170974699689d3e9568874ea560994a9d588c3afc861b7e438e3e2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b81 : chunk11_b81.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b81 : ℕ := eval% accumulate 1056044918 4194304 chunk11_b81 state10_b81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b81 : accumulate 1056044918 4194304 chunk11_b81 state10_b81 = state11_b81 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b81 :
    records 536 input81 = chunk0_b81 ++ (chunk1_b81 ++ (chunk2_b81 ++ (chunk3_b81 ++ (chunk4_b81 ++ (chunk5_b81 ++ (chunk6_b81 ++ (chunk7_b81 ++ (chunk8_b81 ++ (chunk9_b81 ++ (chunk10_b81 ++ (chunk11_b81))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid81 : (records 536 input81).all (valid 7) = true := by
  rw [partition_b81]
  simp only [List.all_append, valid0_b81, valid1_b81, valid2_b81, valid3_b81, valid4_b81, valid5_b81, valid6_b81, valid7_b81, valid8_b81, valid9_b81, valid10_b81, valid11_b81, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b81 : state11_b81 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered81 :
    accumulate 1056044918 4194304 (records 536 input81) 0 = mask 4194304 := by
  calc
    accumulate 1056044918 4194304 (records 536 input81) 0 = state11_b81 := by
      rw [partition_b81, accumulate_append, edge0_b81, accumulate_append, edge1_b81, accumulate_append, edge2_b81, accumulate_append, edge3_b81, accumulate_append, edge4_b81, accumulate_append, edge5_b81, accumulate_append, edge6_b81, accumulate_append, edge7_b81, accumulate_append, edge8_b81, accumulate_append, edge9_b81, accumulate_append, edge10_b81, edge11_b81]
    _ = mask 4194304 := lastMask_b81

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage81 (q : ℕ) (lo : 1056044918 ≤ q) (hi : q < 1060239222) :
    Reach weight (range 132) 7 q :=
  certificate 1056044918 4194304 536 input81 witnessValid81 witnessCovered81 q lo hi

private def input82 : ℕ := 0x28baa642311a4622110aa60278fa35c240dbf216a5c91a4edc8fac5e41033830035b98316dcc2876e6146363122db18616d8c30a6c61453630a55a98628d4c2946a6209b530e4da98822d4c3916a63083530e59a18928d0c3136862c8b431641a18a20d0c21966624bb331655998b28ccc693666309b332045998036c8c31a64610d3230669918234c8c51864634b3231859918d2ac8c8936463c9b23204991833ac4c31c62618db13086d898a34c4c41a6261cd3131465898732c4c6986262cc313205d89922ac4c8956263cab132251898f28c4c11d6060ce303126d818834c0c51960634c303186181902ec0c99560648ab032055819128c0c39f5e60cfaf3127979883cbcc21e5e638e2f31671798e36bcc89a5e640d2f31e69799430bcc2215c6050ae31081718740b8c3205c61102e31a7d718f3cb8c71e5c634f2e3247571913ab8c79d5c650e2e32671719636b8ca1b5c64cdae32e69719632b8ca995c60112d30e85698442b4c1a15a6090ad31281698640b4c2a05a63cfad31a7d69903cb4c79e5a644ead32c71699438b4c99c5a65cdad32c6d699536b4cb1a5a654d2d33065699732b4c0235861112c30689618144b0c022586250ac31085618742b0c6205862d02c3108161923eb0c89f58640fac3247961913cb0c79e58658eac32a7561943ab0c99d5865cdac3306561804aacc0a45660122b30a8d598446acc1a3566091ab3028d598046acc4a25662112b30e89598644acc2a2566310ab31285598d40acc62056650fab3267d59923eacca9e5665ceab32c75599936accc1b5660132a30a9551844aa8c1a5546092aa3029551804aa8c2a45461122a30691518248a8c0a4546251aa3108d518746a8c323546151aa31889518b44a8c5225462112a31e85518f40a8cb9f54658faa32a7d51973ca8cb1e54654f2a3327551983aa8cd1c54664e2a3346d519936a8c1a6526093293029949804ca4c325526152a93069549824aa4c0a5526012a931091498748a4c3245261522930891498348a4c5a3526291a93128d498846a4c3235263112931689498a44a4c821526390a931a85499340a4c9205264502932081498f40a4cb9f52658fa932a7d49983ca4cb9e52658f293347549993aa4cd9c52664e293346d49874ca0c326506153283089941834ca0c126506053283149541894aa0c4255061d2a830c9541854aa0c5a45062522831091418748a0c6a3506311a83168d418a46a0c8225063d12831c89419342a0c921506450a832085419640a0caa0506510283268141993ea0cc1f50664f2833079419c3aa0cd9d50668ea833671418a4c9cc4a64e61d32730c99398c4a9cc5a54e63922731a91398c489cc5a44e6292273208d398f469cc7234e6351a7324893991449cc8224e63d12732c853995429cca214e64d0a732e813996409cca204e668fa73327d399b3c9ccd1e4e664f273387539914a98c8254c63d2a631c95318d4a98c9244c64522632091318f4898ca234c64d1a63248d31974498cb224c65112633085319a4098cca04c66102633a7d319c3e98ce9e4c670f263289129934894c9244a64522532e8d29964694caa34a6511a532e8929964494cd214a6610a533681299a4094cca04a678fa533a7d29974690cb23486551a43288d21984490cba2486690a433285219b4090cd2048678fa4334891999448ccc22466710a333685199a428ccea04667102333681199e3e8ccea1446710a233a81119f4084cf2042631c20b70829c20970821c20770819c20570811c20370841ba0f6e839ba0d6e831ba0b6e829ba096e84db2126c845b2106c83db20e6c835b20c6c861aa176a859aa156a851aa1968861a21768859a215688719a1b668699a19668619a1d64871921b64869921f628798a1d628718a1f60879821d608817a1f5e88972215c88d6a225a8856a245888d6222588955a245688d5a26548955224548994a25528914a2750899420566c119b0366c099b0166c019b0b64c29930964c21930764c19930f62c398b0d62c318b0b62c45831060c3d830e60c3583165ec557b145ec4d7b165cc5573145cc5d6b165ac65631858c655b1a54c714b1b52c7d431e50c75431f4ec793b204cc7d331e4cc852b204ac89232148c891b2146cd5da3b37

private def chunk0_b82 : List Record := records 48 0xb64c29930964c21930764c19930f62c398b0d62c318b0b62c45831060c3d830e60c3583165ec557b145ec4d7b165cc5573145cc5d6b165ac65631858c655b1a54c714b1b52c7d431e50c75431f4ec793b204cc7d331e4cc852b204ac89232148c891b2146cd5da3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b82 : chunk0_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk0_b82 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b82 : accumulate 1060239222 4194304 chunk0_b82 0 = state0_b82 := by
  decide +kernel

private def chunk1_b82 : List Record := records 48 0x32d10c3442ed10b3442ad10e33436cd0d33432cd0c3343ac90e32436c90d3243ec50f3143ac50e3143ec10f3043ac1102f43ebd112e442b911ad444b510ad448b111ac444b112ab448ad11ab44ca912aa448a9132944aa5122944ea1132840acd8233606cd8133602cd80336

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b82 : chunk1_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk1_b82 state0_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b82 : accumulate 1060239222 4194304 chunk1_b82 state0_b82 = state1_b82 := by
  decide +kernel

private def chunk2_b82 : List Record := records 48 0x1a4090cf1f48669123332891998448cce214666d0a333485199d408cce204666d02333c7d199d4288ce214467502233e81099e4084c638416e10538412e1043840ee1033840ae10238406e1083741edd073741add0637416dd0537412dd09b6424d908b6420d907b641cd906b6418d90c3542ed50b3542ad50a354

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b82 : chunk2_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk2_b82 state1_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b82 : accumulate 1060239222 4194304 chunk2_b82 state1_b82 = state2_b82 := by
  decide +kernel

private def chunk3_b82 : List Record := records 48 0x2095318f4a98c7254c6352a63249131914898c8244c63d2263288d31934698c9234c65d12632c8931944498cc214c6690263328131984098ce9f4c670fa633a79319c3c98ca244a64d2253249129914894cba34a6591a532a8d29944694cba24a6591253348529984294cda04a66902533281299e3e94ce9f4a65d1a432c8d21954690ca234866112432e89219a4290cca14866d0243

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b82 : chunk3_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk3_b82 state2_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b82 : accumulate 1060239222 4194304 chunk3_b82 state2_b82 = state3_b82 := by
  decide +kernel

private def chunk4_b82 : List Record := records 48 0x2485419142a0c8215065902832a81419440a0c9a050664fa83307d41993ca0cc1e50670ea833675419a3aa0cd9c506293273129939874c9cc3264e6312a731695398e489cc6a44e63122731691398a489cc8234e63d1a731c8d398d469cc9224e64512732089398f449ccb214e6550a7328853993429ccba04e65902732881399a3e9ccc9f4e66cf273347939993c9cce1d4e6452a63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b82 : chunk4_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk4_b82 state3_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b82 : accumulate 1060239222 4194304 chunk4_b82 state3_b82 = state4_b82 := by
  decide +kernel

private def chunk5_b82 : List Record := records 48 0xc8d498c44a4c5a25262912932085498e42a4c6a15264d02932481499140a4c8205263d02932e7d49963ea4ca9f52660f2932e7949963ca4cd1d52664ea933671499938a4cd1b5261d32830c9941854ca0c2265060d3283049941814ca0c525506252a83109541874aa0c325506152a831691418948a0c4245061d22831a8d418c46a0c5a3506291a832089418f44a0c7225064d0a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b82 : chunk5_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk5_b82 state4_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b82 : accumulate 1060239222 4194304 chunk5_b82 state4_b82 = state5_b82 := by
  decide +kernel

private def chunk6_b82 : List Record := records 48 0xa91518448a8c1a45460922a30291518946a8c4235461d1aa30c8d518546a8c6225462d12a31489518844a8c7a15463d02a32e7d51963ea8ca9f5465cf2a32c7951953ca8cc9d54660eaa33471519938a8cd1b54664daa3069949824ca4c0a65260132930c9549854aa4c1a5526092a93029549804aa4c4245261d22930c91498548a4c2245260d2293168d498a46a4c4a3526211a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b82 : chunk6_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk6_b82 state5_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b82 : accumulate 1060239222 4194304 chunk6_b82 state5_b82 = state6_b82 := by
  decide +kernel

private def chunk7_b82 : List Record := records 48 0x1881618b40b0c42058648fac3227d61903eb0c91e58644f2c31e7961963ab0ca9d58650eac32675619736b0cc19586012ab30291598048acc2a3566111ab3068d598246acc0a3566011ab31289598844acc3a25661912b30a89598c42acc4a15663502b3188159943eacc99f56648fab32a7959973aaccb1d56664dab3306d59804ca8c2a5546112aa3069551824aa8c0a5546012aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b82 : chunk7_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk7_b82 state6_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b82 : accumulate 1060239222 4194304 chunk7_b82 state6_b82 = state7_b82 := by
  decide +kernel

private def chunk8_b82 : List Record := records 48 0xc81718440b8c69f5c63cf2e31c79718d3cb8c91d5c644eae31e75719438b8c99c5c658dae3286d719336b8cb9a5c658cae32a65718044b4c3a15a6110ad30685698242b4c4a05a61902d30a81698f3eb4c69f5a640f2d31e7969913ab4cb1c5a650e2d32671699736b4cb1b5a654dad32c69699534b4cc195a65ccad3008d618444b0c1a25860512c30089618942b0c4215861d0ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b82 : chunk8_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk8_b82 state7_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b82 : accumulate 1060239222 4194304 chunk8_b82 state7_b82 = state8_b82 := by
  decide +kernel

private def chunk9_b82 : List Record := records 48 0x224d918f26c8c8126460ceb130c71898636c4c21b62628d3131069898734c4c5196261ccb131a61898b30c4c81762648ab132255898f2ac4c8946263ca3130475818338c0c49b60620d3031465818d30c0c61860640bb03265581922ac0c81560644a3030e7d79833ebcc49e5e620f2f30879798e38bcc59c5e638daf32269799034bcc79a5e650c2f30885718142b8c4205c61d02e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b82 : chunk9_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk9_b82 state8_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b82 : accumulate 1060239222 4194304 chunk9_b82 state8_b82 = state9_b82 := by
  decide +kernel

private def chunk10_b82 : List Record := records 47 0xa2ea9908c4691888442a9809e3e8d709036fc85a9724693b723eb179040ce0c00d6e60c5b730a1db98518d8c48b6c6185b630c29b18514d8c2956a618a3530a51a98826d4c3936a6208b530e45a98c20d4c39668624a3430c4da18b22d0c590686288343086599892eccc5956662ca3331a4d998c26ccc81166600db230c69918434c8c19a64608d3231461918d2cc8c61664634ab23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b82 : chunk10_b82.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b82 : ℕ := eval% accumulate 1060239222 4194304 chunk10_b82 state9_b82

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b82 : accumulate 1060239222 4194304 chunk10_b82 state9_b82 = state10_b82 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b82 :
    records 527 input82 = chunk0_b82 ++ (chunk1_b82 ++ (chunk2_b82 ++ (chunk3_b82 ++ (chunk4_b82 ++ (chunk5_b82 ++ (chunk6_b82 ++ (chunk7_b82 ++ (chunk8_b82 ++ (chunk9_b82 ++ (chunk10_b82)))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid82 : (records 527 input82).all (valid 7) = true := by
  rw [partition_b82]
  simp only [List.all_append, valid0_b82, valid1_b82, valid2_b82, valid3_b82, valid4_b82, valid5_b82, valid6_b82, valid7_b82, valid8_b82, valid9_b82, valid10_b82, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b82 : state10_b82 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered82 :
    accumulate 1060239222 4194304 (records 527 input82) 0 = mask 4194304 := by
  calc
    accumulate 1060239222 4194304 (records 527 input82) 0 = state10_b82 := by
      rw [partition_b82, accumulate_append, edge0_b82, accumulate_append, edge1_b82, accumulate_append, edge2_b82, accumulate_append, edge3_b82, accumulate_append, edge4_b82, accumulate_append, edge5_b82, accumulate_append, edge6_b82, accumulate_append, edge7_b82, accumulate_append, edge8_b82, accumulate_append, edge9_b82, edge10_b82]
    _ = mask 4194304 := lastMask_b82

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage82 (q : ℕ) (lo : 1060239222 ≤ q) (hi : q < 1064433526) :
    Reach weight (range 132) 7 q :=
  certificate 1060239222 4194304 527 input82 witnessValid82 witnessCovered82 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1047656310≤q) (hi : q<1064433526) :
    Reach weight (range 132) 7 q := by
  by_cases t79 : q<1051850614
  · exact coverage79 q (by omega) t79
  by_cases t80 : q<1056044918
  · exact coverage80 q (by omega) t80
  by_cases t81 : q<1060239222
  · exact coverage81 q (by omega) t81
  exact coverage82 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
