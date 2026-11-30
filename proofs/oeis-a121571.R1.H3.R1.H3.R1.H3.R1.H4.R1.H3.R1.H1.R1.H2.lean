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

private def caps8 : List (List (Option ℕ)) := [[none,(some 131258065),none,none,none,none,none],[none,(some 131255179),(some 131258126),none,none,none,none],[none,(some 131251450),(some 131255298),(some 131258245),none,none,none],[none,(some 131243989),(some 131251798),(some 131255646),(some 131258593),none,none],[none,(some 131232758),(some 131244532),(some 131252341),(some 131256189),(some 131259136),none],[none,(some 131219679),(some 131233924),(some 131245698),(some 131253507),(some 131257355),(some 131260302)],[none,(some 131202294),(some 131222626),(some 131236871),(some 131248645),(some 131256454),(some 131260302)],[none,(some 131173265),(some 131206142),(some 131226474),(some 131240719),(some 131252493),(some 131260302)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 131130585),(some 131181074),(some 131213951),(some 131234283),(some 131248528),(some 131260302)],[none,(some 131084668),(some 131142359),(some 131192848),(some 131225725),(some 131246057),(some 131260302)],[none,(some 131014950),(some 131098913),(some 131156604),(some 131207093),(some 131239970),(some 131260302)],[none,(some 130929400),(some 131035282),(some 131119245),(some 131176936),(some 131227425),(some 131260302)],[none,(some 130843951),(some 130962277),(some 131068159),(some 131152122),(some 131209813),(some 131260302)],[none,(some 130732148),(some 130894440),(some 131012766),(some 131118648),(some 131202611),(some 131260302)],[none,(some 130592096),(some 130789839),(some 130952131),(some 131070457),(some 131176339),(some 131260302)],[none,(some 130414633),(some 130676059),(some 130873802),(some 131036094),(some 131154420),(some 131260302)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 130151643),(some 130520515),(some 130781941),(some 130979684),(some 131141976),(some 131260302)],[none,(some 129836384),(some 130269969),(some 130638841),(some 130900267),(some 131098010),(some 131260302)],[none,(some 129529714),(some 129998676),(some 130432261),(some 130801133),(some 131062559),(some 131260302)],[none,(some 129181292),(some 129727457),(some 130196419),(some 130630004),(some 130998876),(some 131260302)],[none,(some 128854559),(some 129442718),(some 129988883),(some 130457845),(some 130891430),(some 131260302)],[none,(some 128544067),(some 129223431),(some 129811590),(some 130357755),(some 130826717),(some 131260302)],[none,(some 127893716),(some 128977652),(some 129657016),(some 130245175),(some 130791340),(some 131260302)],[none,(some 127135595),(some 128362678),(some 129446614),(some 130125978),(some 130714137),(some 131260302)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 126213946),(some 127681760),(some 128908843),(some 129992779),(some 130672143),(some 131260302)],[none,(some 125246684),(some 126802105),(some 128269919),(some 129497002),(some 130580938),(some 131260302)],[none,(some 123872363),(some 125926048),(some 127481469),(some 128949283),(some 130176366),(some 131260302)],[none,(some 122790109),(some 124956299),(some 127009984),(some 128565405),(some 130033219),(some 131260302)],[none,(some 121485637),(some 124017192),(some 126183382),(some 128237067),(some 129792488),(some 131260302)],[none,(some 120012152),(some 122953451),(some 125485006),(some 127651196),(some 129704881),(some 131260302)],[none,(some 118326755),(some 121567573),(some 124508872),(some 127040427),(some 129206617),(some 131260302)],[none,(some 116648169),(some 120380440),(some 123621258),(some 126562557),(some 129094112),(some 131260302)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 114536752),(some 118814359),(some 122546630),(some 125787448),(some 128728747),(some 131260302)],[none,(some 112596294),(some 117068307),(some 121345914),(some 125078185),(some 128319003),(some 131260302)],[none,(some 109992329),(some 115537593),(some 120009606),(some 124287213),(some 128019484),(some 131260302)],[none,(some 107451947),(some 113233147),(some 118778411),(some 123250424),(some 127528031),(some 131260302)],[none,(some 104908641),(some 111184218),(some 116965418),(some 122510682),(some 126982695),(some 131260302)],[none,(some 102651918),(some 109186248),(some 115461825),(some 121243025),(some 126788289),(some 131260302)],[none,(some 98865100),(some 107123931),(some 113658261),(some 119933838),(some 125715038),(some 131260302)],[none,(some 94106308),(some 104410364),(some 112669195),(some 119203525),(some 125479102),(some 131260302)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 88824017),(some 99887508),(some 110191564),(some 118450395),(some 124984725),(some 131260302)],[none,(some 83641017),(some 95099594),(some 106163085),(some 116467141),(some 124725972),(some 131260302)],[none,(some 77894949),(some 90175347),(some 101633924),(some 112697415),(some 123001471),(some 131260302)],[none,(some 72558744),(some 86153780),(some 98434178),(some 109892755),(some 120956246),(some 131260302)],[none,(some 68806956),(some 82862800),(some 96457836),(some 108738234),(some 120196811),(some 131260302)],[none,(some 63332422),(some 79870447),(some 93926291),(some 107521327),(some 119801725),(some 131260302)],[none,(some 56614039),(some 74790999),(some 91329024),(some 105384868),(some 118979904),(some 131260302)],[none,(some 48959643),(some 68894437),(some 87071397),(some 103609422),(some 117665266),(some 131260302)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 40737536),(some 62554679),(some 82489473),(some 100666433),(some 117204458),(some 131260302)],[none,(some 32320128),(some 54793380),(some 76610523),(some 96545317),(some 114722277),(some 131260302)],[none,(some 24327572),(some 48858153),(some 71331405),(some 93148548),(some 113083342),(some 131260302)],[none,(some 16526034),(some 42504532),(some 67035113),(some 89508365),(some 111325508),(some 131260302)],[none,(some 9734795),(some 36460828),(some 62439326),(some 86969907),(some 109443159),(some 131260302)],[none,(some 843393),(some 31551938),(some 58277971),(some 84256469),(some 108787050),(some 131260302)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 23316645),(some 54025190),(some 80751223),(some 106729721),(some 131260302)],[none,none,(some 10835251),(some 47847226),(some 78555771),(some 105281804),(some 131260302)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,none,(some 36813749),(some 73825724),(some 104534269),(some 131260302)],[none,none,none,(some 25764566),(some 63539782),(some 100551757),(some 131260302)],[none,none,none,(some 17494145),(some 56473111),(some 94248327),(some 131260302)],[none,none,none,(some 14514766),(some 54506120),(some 93485086),(some 131260302)],[none,none,none,(some 11418569),(some 53493732),(some 93485086),(some 131260302)],[none,none,none,(some 1394870),(some 51409923),(some 93485086),(some 131260302)],[none,none,none,none,(some 43470033),(some 93485086),(some 131260302)],[none,none,none,none,(some 31651891),(some 93485086),(some 131260302)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 4841786),(some 66656301),(some 127065998)],[none,none,none,none,(some 553971),(some 65251483),(some 127065998)],[none,none,none,none,none,(some 62368486),(some 127065998)],[none,none,none,none,none,(some 57856364),(some 127065998)],[none,none,none,none,none,(some 51477970),(some 127065998)],[none,none,none,none,none,(some 41270011),(some 127065998)]]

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
private def input83 : ℕ := 0xf34a1988724b5908b1cb5888530ad88862cb5808e3cad708946f091a66641853730a31b18614d8c1156a604ab531641a98a1ed4c31768614b3430859a1852ad0c414686289b431641a18d1ed0c11a66610cb330665998232ccc5176662cb3331459998c2accc7136663493331e45998f20ccc01d64604e323026d918834c8c29a6463ca3230675898138c4c29b62628d3130e69898c32c4c51962638c3131861898b30c4c91662644ab131e55899328c4c31d60614eb03067581823ac0c41c6061ce3030e6d818934c0c69860648bb031e5d81922cc0c81660644ab032651819128c0c39f5e624f2f31675798e38bcc89a5e640d2f32265799032bcc7995e650c2f32461798642b8c2a15c6110ae30285718042b8c4a05c61902e30a81718440b8c69f5c640f2e31e79718e3cb8c69e5c64ceae32475719538b8c99c5c648e2e3286d719336b8cb9a5c60912d30289698642b4c2215a60d0ad30485698142b4c5205a634fad31c79698d3cb4cb1c5a64ce2d32e6d699636b4ca9b5a65cd2d32c69699832b4c0a3586011ac30889618344b0c1225860512c31485618942b0c5a05862502c3247d61913eb0c81f5863cfac3267961913cb0c79e5865ceac32c7561953ab0ca1d58654e2c33269619834b0c0255660d22b30491598148acc024566151ab3068d598146acc4a25661d12b30a89598d42acc6215663902b3188159953eacca1f56648fab32c7959953cacc99e56660eab33071599a36accc1b5660932a3029951864aa8c2a5546112aa3069551824aa8c0a55461922a30a91518448a8c1a45460922a30291518a46a8c4235461d1aa30c8d518546a8c6225462912a32085518f42a8c7215464902a31e8151963ea8ca9f5465cf2a32c7951953ca8cd1d54664eaa33075519a38a8cc9c54668daa3089949834ca4c126526053293009949864aa4c2a55260d2a93049549814aa4c3a45261522930891498b46a4c523526251a93108d498d44a4c6225262d12931489499142a4c7a1526390a932681499240a4c8a05264102932c7d49973ca4cd1d52664ea933671499a38a4cc9c526013a83109941874ca0c326506153283089941834ca0c1265060532831695418a4aa0c4a5506212a830e9541864aa0c5a45062922831291418848a0c3a4506391a831a8d418c46a0c5a3506291a831e89418e44a0c9a1506490a832285419640a0caa0506510283268141993ea0cc1f50668f2833279419b3aa0cd9c5062d3273149939894c9cc4264e61d32731a95398c4a9cc5a54e63922731a91398c489cc5a44e6451a73208d398f469cc7234e6351a7326893992449cc8a24e64112731e893997429ccb214e6550a7328853997409ccb204e6550273367d399a3e9ccc9f4e670f2733679399a3c9cce1d4e6492a63229531904a98c7a54c6492263229131904898c7a44c6511a63268d31924698cba24c65912632a8931944498cc214c6690263328131984098ce9f4c670fa633a7931954894ca244a64d2253249129974694cb234a6551a53288d29984494cba24a6690a533285299c4094cda04a66902533c7d29974690cb23486551a43288d21984490cda1486690a433285219c4090cda048678fa4334891999448ccc22466710a333685199d408cce20466750a233c81119d4088cfa042619ca0c7082dc20a70825c2087081dc20670815c20470845ba106e83dba0e6e835ba0c6e82dba0a6e84db2126c845b2106c83db20e6c835b2196a861aa176a859aa156a851aa1a68865a2186885da216688719a1b668699a19668619a1d64871921b6487d8a1e628758a1c6287d821e6087582205e88d72225c88572235a8896a215a89562245888d6222588995a25568915a23568995225548915227528994a255289d4226508199b0566c119b0366c099b0166c019b0c64c2d930a64c25930864c1d931062c3d8b0e62c358b0c62c2d8b1160c41830f60c3983165ec557b145ec4d7b175cc5973155cc5173185ac5d6b1958c61631a54c714b1b52c7d431e50c7543204ec7d3b1e4ec81331f4cc852b204ac89232148c891b2146cd5da3b37

private def chunk0_b83 : List Record := records 48 0xc64c2d930a64c25930864c1d931062c3d8b0e62c358b0c62c2d8b1160c41830f60c3983165ec557b145ec4d7b175cc5973155cc5173185ac5d6b1958c61631a54c714b1b52c7d431e50c7543204ec7d3b1e4ec81331f4cc852b204ac89232148c891b2146cd5da3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b83 : chunk0_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk0_b83 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b83 : accumulate 1064433526 4194304 chunk0_b83 0 = state0_b83 := by
  decide +kernel

private def chunk1_b83 : List Record := records 48 0x30d10bb442cd10e33436cd0d33432cd0c3343ac90e32436c90fb143cc50eb1438c50fb043cc10eb0440bd11ae444b910ae446b5112d442b512ac448b111ac444b1132b44aad122b446ad132a44aa9122a44ea5132944aa513a844ca1033360acd8233606cd8133602cd80336

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b83 : chunk1_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk1_b83 state0_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b83 : accumulate 1064433526 4194304 chunk1_b83 state0_b83 = state1_b83 := by
  decide +kernel

private def chunk2_b83 : List Record := records 48 0x650a433881219b4090cf1f48669123332891998448cce214666d0a333a81199c408ccea14467902233a81119f4084c339418e105b8414e104b8410e103b840ce102b8408e108b7420dd07b741cdd06b7418dd05b7414dd09b6424d908b6420d907b641cd906b6432d50c3542ed50b3542ad50a35434d10cb44

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b83 : chunk2_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk2_b83 state1_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b83 : accumulate 1064433526 4194304 chunk2_b83 state1_b83 = state2_b83 := by
  decide +kernel

private def chunk3_b83 : List Record := records 48 0x3679399a3c9cce1d4e6492a63229531904a98c7a54c6492263229131904898c7a44c6511a63268d31924698cba24c65912632a8931944498cc214c6690263328131984098ce9f4c670fa633a7931954894ca244a64d2253249129974694cb234a6551a53288d29984494cba24a6690a533285299c4094cda04a66902533c7d29974690cb23486551a43288d21984490cda1486690a43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b83 : chunk3_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk3_b83 state2_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b83 : accumulate 1064433526 4194304 chunk3_b83 state2_b83 = state3_b83 := by
  decide +kernel

private def chunk4_b83 : List Record := records 48 0x1e89418e44a0c9a1506490a832285419640a0caa0506510283268141993ea0cc1f50668f2833279419b3aa0cd9c5062d3273149939894c9cc4264e61d32731a95398c4a9cc5a54e63922731a91398c489cc5a44e6451a73208d398f469cc7234e6351a7326893992449cc8a24e64112731e893997429ccb214e6550a7328853997409ccb204e6550273367d399a3e9ccc9f4e670f273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b83 : chunk4_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk4_b83 state3_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b83 : accumulate 1064433526 4194304 chunk4_b83 state3_b83 = state4_b83 := by
  decide +kernel

private def chunk5_b83 : List Record := records 48 0x891498b46a4c523526251a93108d498d44a4c6225262d12931489499142a4c7a1526390a932681499240a4c8a05264102932c7d49973ca4cd1d52664ea933671499a38a4cc9c526013a83109941874ca0c326506153283089941834ca0c1265060532831695418a4aa0c4a5506212a830e9541864aa0c5a45062922831291418848a0c3a4506391a831a8d418c46a0c5a3506291a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b83 : chunk5_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk5_b83 state4_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b83 : accumulate 1064433526 4194304 chunk5_b83 state4_b83 = state5_b83 := by
  decide +kernel

private def chunk6_b83 : List Record := records 48 0x29951864aa8c2a5546112aa3069551824aa8c0a55461922a30a91518448a8c1a45460922a30291518a46a8c4235461d1aa30c8d518546a8c6225462912a32085518f42a8c7215464902a31e8151963ea8ca9f5465cf2a32c7951953ca8cd1d54664eaa33075519a38a8cc9c54668daa3089949834ca4c126526053293009949864aa4c2a55260d2a93049549814aa4c3a4526152293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b83 : chunk6_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk6_b83 state5_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b83 : accumulate 1064433526 4194304 chunk6_b83 state5_b83 = state6_b83 := by
  decide +kernel

private def chunk7_b83 : List Record := records 48 0x889618344b0c1225860512c31485618942b0c5a05862502c3247d61913eb0c81f5863cfac3267961913cb0c79e5865ceac32c7561953ab0ca1d58654e2c33269619834b0c0255660d22b30491598148acc024566151ab3068d598146acc4a25661d12b30a89598d42acc6215663902b3188159953eacca1f56648fab32c7959953cacc99e56660eab33071599a36accc1b5660932a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b83 : chunk7_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk7_b83 state6_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b83 : accumulate 1064433526 4194304 chunk7_b83 state6_b83 = state7_b83 := by
  decide +kernel

private def chunk8_b83 : List Record := records 48 0x2265799032bcc7995e650c2f32461798642b8c2a15c6110ae30285718042b8c4a05c61902e30a81718440b8c69f5c640f2e31e79718e3cb8c69e5c64ceae32475719538b8c99c5c648e2e3286d719336b8cb9a5c60912d30289698642b4c2215a60d0ad30485698142b4c5205a634fad31c79698d3cb4cb1c5a64ce2d32e6d699636b4ca9b5a65cd2d32c69699832b4c0a3586011ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b83 : chunk8_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk8_b83 state7_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b83 : accumulate 1064433526 4194304 chunk8_b83 state7_b83 = state8_b83 := by
  decide +kernel

private def chunk9_b83 : List Record := records 48 0x1459998c2accc7136663493331e45998f20ccc01d64604e323026d918834c8c29a6463ca3230675898138c4c29b62628d3130e69898c32c4c51962638c3131861898b30c4c91662644ab131e55899328c4c31d60614eb03067581823ac0c41c6061ce3030e6d818934c0c69860648bb031e5d81922cc0c81660644ab032651819128c0c39f5e624f2f31675798e38bcc89a5e640d2f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b83 : chunk9_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk9_b83 state8_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b83 : accumulate 1064433526 4194304 chunk9_b83 state8_b83 = state9_b83 := by
  decide +kernel

private def chunk10_b83 : List Record := records 29 0xf34a1988724b5908b1cb5888530ad88862cb5808e3cad708946f091a66641853730a31b18614d8c1156a604ab531641a98a1ed4c31768614b3430859a1852ad0c414686289b431641a18d1ed0c11a66610cb330665998232ccc5176662cb333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b83 : chunk10_b83.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b83 : ℕ := eval% accumulate 1064433526 4194304 chunk10_b83 state9_b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b83 : accumulate 1064433526 4194304 chunk10_b83 state9_b83 = state10_b83 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b83 :
    records 509 input83 = chunk0_b83 ++ (chunk1_b83 ++ (chunk2_b83 ++ (chunk3_b83 ++ (chunk4_b83 ++ (chunk5_b83 ++ (chunk6_b83 ++ (chunk7_b83 ++ (chunk8_b83 ++ (chunk9_b83 ++ (chunk10_b83)))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid83 : (records 509 input83).all (valid 7) = true := by
  rw [partition_b83]
  simp only [List.all_append, valid0_b83, valid1_b83, valid2_b83, valid3_b83, valid4_b83, valid5_b83, valid6_b83, valid7_b83, valid8_b83, valid9_b83, valid10_b83, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b83 : state10_b83 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered83 :
    accumulate 1064433526 4194304 (records 509 input83) 0 = mask 4194304 := by
  calc
    accumulate 1064433526 4194304 (records 509 input83) 0 = state10_b83 := by
      rw [partition_b83, accumulate_append, edge0_b83, accumulate_append, edge1_b83, accumulate_append, edge2_b83, accumulate_append, edge3_b83, accumulate_append, edge4_b83, accumulate_append, edge5_b83, accumulate_append, edge6_b83, accumulate_append, edge7_b83, accumulate_append, edge8_b83, accumulate_append, edge9_b83, edge10_b83]
    _ = mask 4194304 := lastMask_b83

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage83 (q : ℕ) (lo : 1064433526 ≤ q) (hi : q < 1068627830) :
    Reach weight (range 132) 7 q :=
  certificate 1064433526 4194304 509 input83 witnessValid83 witnessCovered83 q lo hi

private def input84 : ℕ := 0x50ba768230f2b5e238faa5e244bad5c24caad5c22d1ab5823533b23085d11356d48ea86a42d7b320035b98320d8c1106c600c353085da9812ed4c1956a620a3530e4da98a24d4c5906a6287b530661a18230d0c3156862c9b431a41a18c20d0c68e68600d3330a65998332ccc39866618c3331455998d26ccc613666408b331c45998338c8c29b64610db230c69918632c8c59864628c3231c59918d2cc8c8156463cab232251919126c8c19d62620e313106d898934c4c41a62638c313205d89912cc4c99562640ab131e5589873ac0c19d60608eb030c71818a36c0c49b60620db031c65818c32c0c81860640bb03265981922ac0c99460620faf30c7d79883cbcc71d5e634eaf31875798c38bcc91a5e644d2f32069798f34bcc9995e648caf32265799430bccb175e654baf30c85718442b8c1215c6050ae31281718540b8c79f5c634fae32079718f3cb8c69e5c648eae32a71719438b8c99c5c65cdae32c6d719536b8cb9a5c60d12d30489698044b4c4a15a6210ad30885698740b4c89f5a640fad31e7d698e3eb4c69f5a640f2d32a7569943ab4c99d5a648ead32e71699638b4ca1c5a65cdad32c6d699834b4cc195a60d1ac3048d618146b0c3225861512c30889618344b0c1225860512c31285618742b0c6205862d02c3247d618f3eb0c91e58640f2c32e7561953ab0ca1d58658e2c3306d619934b0cc1a586092ab30295598348acc1245660522b30091598746acc2a35660d1ab3028d598a44acc4225661d12b30c89598544acc721566350ab31885598a42acc8205663d02b31c81598d40accb1f56654fab3287d59933eaccb1e56654f2b3287959933caccc1d5665ceab33271599a36acc1a65460932a3029951854aa8c2255460d2aa3049551814aa8c4245461d22a30c91518548a8c1a4546291aa3128d518846a8c3a35463112a31689518a44a8c7a1546390aa31a85519340a8c8a05464102a32e7d51963ea8ca9f54660f2a32c79519a3aa8cc9d54660eaa33671519a38a8cc9c54668daa3089949834ca4c126526053293009949884aa4c325526152a93089549834aa4c4a45262122930c91498548a4c623526291a93128d498846a4c7225263512931889498b44a4c921526450a932085499340a4c920526450293307d49983ca4cb9e52668ea933275499b38a4c0a7506013a83109941874ca0c326506153283089941834ca0c5a5506292a83129541884aa0c3a55062d22831491418948a0c424506391a831a8d418c46a0c8a25064112831e89418e44a0c6a2506510a832685419242a0c8a15065d02832c81419540a0ca205064d0283347d41993ea0cc1f50668f2833875419b3aa0c5a64e62532730e99398e4a9cc6a54e6312a731695398e489cc6a44e6312273228d3990469cc7a34e6391a731a8d3993449cc9224e64512732e853996429ccaa14e6510a7330813997409ccb204e66cfa73347d399c3c9ccd9e4e668f273249531914a98c8254c63d2a63269131924898c8a44c64122631e9131964698caa34c6511a63268d31974498cb224c6551263288931994298cc214c66902633281319d3e98ce9e4c65922532a9129944894c9a44a65d1a532c8d29954694ca234a66112532e89299a4294cca14a67102533681299a4094cf1f4a65d1a432c8d21954690cc224866d0a43348521994290ce204866d02433c7d219a448ccca2466750a333885199b428ccea04667102333a85119f4088cf2044619ca0d70831c20b70829c20970821c20770819c20570845ba106e83dba0e6e835ba0c6e82dba136c849b2116c841b20f6c839b20d6c865aa186a85daa166a855aa1a68865a2186885da21c6686d9a1a668659a1d64871921b6487d8a1e628758a1f60879821d608857a205e88d72225c88572235a8896a25588916223588896226568955a245688d5a265489552245489d4a26528954a27508199b0566c119b0366c099b0166c31930b64c29930964c21930764c418b0f62c398b0d62c318b1160c41830f60c3983165ec557b145ec5d73165cc5573195ac616b175ac65631858c695b1a54c714b1b52c7d431e50c813b1f4ec793b204cc852b2248c85232246cd5da3b37

private def chunk0_b84 : List Record := records 48 0x566c119b0366c099b0166c31930b64c29930964c21930764c418b0f62c398b0d62c318b1160c41830f60c3983165ec557b145ec5d73165cc5573195ac616b175ac65631858c695b1a54c714b1b52c7d431e50c813b1f4ec793b204cc852b2248c85232246cd5da3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b84 : chunk0_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk0_b84 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b84 : accumulate 1068627830 4194304 chunk0_b84 0 = state0_b84 := by
  decide +kernel

private def chunk1_b84 : List Record := records 48 0x1ed9073641ad90cb5430d50bb542cd50ab5434d10cb4430d10bb4438cd0db3434cd0cb343ac90e32436c90fb143cc50eb143ec10f3043ac110af440bd11ae444b910ae446b5112d44ab1122c446b1112c44cad12ab448ad11ab44ca912aa448a913a944ca512a944ea103336

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b84 : chunk1_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk1_b84 state0_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b84 : accumulate 1068627830 4194304 chunk1_b84 state0_b84 = state1_b84 := by
  decide +kernel

private def chunk2_b84 : List Record := records 48 0x5d1253348529994294ce204a66d02533481299e3e94cba3486591a432a8d21984490cda1486690a433285219c4090cda048678fa4334891999448ccea1466710a333685199d408cce20466750a233e81119e4088c33941ae10638416e10538412e1043840ee1033840ae108b7420dd07b741cdd06b7418dd05b7426d90936422d908364

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b84 : chunk2_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk2_b84 state1_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b84 : accumulate 1068627830 4194304 chunk2_b84 state1_b84 = state2_b84 := by
  decide +kernel

private def chunk3_b84 : List Record := records 48 0x1a8d3993449cc9224e64512732e853996429ccaa14e6510a7330813997409ccb204e66cfa73347d399c3c9ccd9e4e668f273249531914a98c8254c63d2a63269131924898c8a44c64122631e9131964698caa34c6511a63268d31974498cb224c6551263288931994298cc214c66902633281319d3e98ce9e4c65922532a9129944894c9a44a65d1a532c8d29954694ca234a6611253

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b84 : chunk3_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk3_b84 state2_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b84 : accumulate 1068627830 4194304 chunk3_b84 state2_b84 = state3_b84 := by
  decide +kernel

private def chunk4_b84 : List Record := records 48 0x89941834ca0c5a5506292a83129541884aa0c3a55062d22831491418948a0c424506391a831a8d418c46a0c8a25064112831e89418e44a0c6a2506510a832685419242a0c8a15065d02832c81419540a0ca205064d0283347d41993ea0cc1f50668f2833875419b3aa0c5a64e62532730e99398e4a9cc6a54e6312a731695398e489cc6a44e6312273228d3990469cc7a34e6391a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b84 : chunk4_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk4_b84 state3_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b84 : accumulate 1068627830 4194304 chunk4_b84 state3_b84 = state4_b84 := by
  decide +kernel

private def chunk5_b84 : List Record := records 48 0x2c79519a3aa8cc9d54660eaa33671519a38a8cc9c54668daa3089949834ca4c126526053293009949884aa4c325526152a93089549834aa4c4a45262122930c91498548a4c623526291a93128d498846a4c7225263512931889498b44a4c921526450a932085499340a4c920526450293307d49983ca4cb9e52668ea933275499b38a4c0a7506013a83109941874ca0c326506153283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b84 : chunk5_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk5_b84 state4_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b84 : accumulate 1068627830 4194304 chunk5_b84 state4_b84 = state5_b84 := by
  decide +kernel

private def chunk6_b84 : List Record := records 48 0x1885598a42acc8205663d02b31c81598d40accb1f56654fab3287d59933eaccb1e56654f2b3287959933caccc1d5665ceab33271599a36acc1a65460932a3029951854aa8c2255460d2aa3049551814aa8c4245461d22a30c91518548a8c1a4546291aa3128d518846a8c3a35463112a31689518a44a8c7a1546390aa31a85519340a8c8a05464102a32e7d51963ea8ca9f54660f2a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b84 : chunk6_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk6_b84 state5_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b84 : accumulate 1068627830 4194304 chunk6_b84 state5_b84 = state6_b84 := by
  decide +kernel

private def chunk7_b84 : List Record := records 48 0x2e71699638b4ca1c5a65cdad32c6d699834b4cc195a60d1ac3048d618146b0c3225861512c30889618344b0c1225860512c31285618742b0c6205862d02c3247d618f3eb0c91e58640f2c32e7561953ab0ca1d58658e2c3306d619934b0cc1a586092ab30295598348acc1245660522b30091598746acc2a35660d1ab3028d598a44acc4225661d12b30c89598544acc721566350ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b84 : chunk7_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk7_b84 state6_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b84 : accumulate 1068627830 4194304 chunk7_b84 state6_b84 = state7_b84 := by
  decide +kernel

private def chunk8_b84 : List Record := records 48 0x1875798c38bcc91a5e644d2f32069798f34bcc9995e648caf32265799430bccb175e654baf30c85718442b8c1215c6050ae31281718540b8c79f5c634fae32079718f3cb8c69e5c648eae32a71719438b8c99c5c65cdae32c6d719536b8cb9a5c60d12d30489698044b4c4a15a6210ad30885698740b4c89f5a640fad31e7d698e3eb4c69f5a640f2d32a7569943ab4c99d5a648ead3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b84 : chunk8_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk8_b84 state7_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b84 : accumulate 1068627830 4194304 chunk8_b84 state7_b84 = state8_b84 := by
  decide +kernel

private def chunk9_b84 : List Record := records 48 0x1455998d26ccc613666408b331c45998338c8c29b64610db230c69918632c8c59864628c3231c59918d2cc8c8156463cab232251919126c8c19d62620e313106d898934c4c41a62638c313205d89912cc4c99562640ab131e5589873ac0c19d60608eb030c71818a36c0c49b60620db031c65818c32c0c81860640bb03265981922ac0c99460620faf30c7d79883cbcc71d5e634eaf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b84 : chunk9_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk9_b84 state8_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b84 : accumulate 1068627830 4194304 chunk9_b84 state8_b84 = state9_b84 := by
  decide +kernel

private def chunk10_b84 : List Record := records 35 0x50ba768230f2b5e238faa5e244bad5c24caad5c22d1ab5823533b23085d11356d48ea86a42d7b320035b98320d8c1106c600c353085da9812ed4c1956a620a3530e4da98a24d4c5906a6287b530661a18230d0c3156862c9b431a41a18c20d0c68e68600d3330a65998332ccc39866618c333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b84 : chunk10_b84.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b84 : ℕ := eval% accumulate 1068627830 4194304 chunk10_b84 state9_b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b84 : accumulate 1068627830 4194304 chunk10_b84 state9_b84 = state10_b84 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b84 :
    records 515 input84 = chunk0_b84 ++ (chunk1_b84 ++ (chunk2_b84 ++ (chunk3_b84 ++ (chunk4_b84 ++ (chunk5_b84 ++ (chunk6_b84 ++ (chunk7_b84 ++ (chunk8_b84 ++ (chunk9_b84 ++ (chunk10_b84)))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid84 : (records 515 input84).all (valid 7) = true := by
  rw [partition_b84]
  simp only [List.all_append, valid0_b84, valid1_b84, valid2_b84, valid3_b84, valid4_b84, valid5_b84, valid6_b84, valid7_b84, valid8_b84, valid9_b84, valid10_b84, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b84 : state10_b84 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered84 :
    accumulate 1068627830 4194304 (records 515 input84) 0 = mask 4194304 := by
  calc
    accumulate 1068627830 4194304 (records 515 input84) 0 = state10_b84 := by
      rw [partition_b84, accumulate_append, edge0_b84, accumulate_append, edge1_b84, accumulate_append, edge2_b84, accumulate_append, edge3_b84, accumulate_append, edge4_b84, accumulate_append, edge5_b84, accumulate_append, edge6_b84, accumulate_append, edge7_b84, accumulate_append, edge8_b84, accumulate_append, edge9_b84, edge10_b84]
    _ = mask 4194304 := lastMask_b84

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage84 (q : ℕ) (lo : 1068627830 ≤ q) (hi : q < 1072822134) :
    Reach weight (range 132) 7 q :=
  certificate 1068627830 4194304 515 input84 witnessValid84 witnessCovered84 q lo hi

private def input85 : ℕ := 0x1a714b313681330132852b010a7562f10e9d42f1348932e118895ad112815ad12a914ac136814ac1328552b142912aa11a3e110c1f08891b7e4756ae2040dc98116e0c18e6e6186373082db98612dcc10f6c6047b631431b18518d8c0976a600bb530a59a9842cd4c1156a620a353164da98924d4c6106a608c3430c5da1862cd0c49568614ab431251a18728d0c3146863483430665998132ccc41866618c3330a61998a2cccc69566630ab331455998d28ccc793666349b331c4999833ac8c11b64614d3231665918e2cc8c89564634ab23245191803cc4c31d62614eb130475898938c4c21c6262cd3131665898f30c4c61862648ab132255899328c4c09f6061ceb030e71818a36c0c41b60630d3031469819030c0c79860634c303245d81912ec0c99660650ab03265581922ac0c0205e620faf30e7d798a3cbcc49e5e620f2f31a75798b3abcc81c5e634e2f32669799134bcca985e650c2f32c5d79952ebcc1225c60112e30885718a40b8c3a05c640fae31c7d71903cb8c79e5c638f2e31a7971943ab8c91d5c650e2e32e6d719636b8ca1b5c660d2e30689698244b4c4a15a6210ad30885698a40b4c4a05a62102d30e8169913eb4c81f5a63cfad3207969953ab4ca1d5a64cead32e71699638b4ca9c5a65cdad32c6d699536b4cc1a5a6091ac30e89618644b0c2a25860d12c30489618144b0c5a1586250ac31085618742b0c7205863102c3148161933eb0c91f58644fac3267961923cb0c89e58658eac32a7561943ab0cc1c58660d2c3049559814aacc0255661122b30691598248acc0a4566211ab30e8d598546acc1a35662d12b31489598844acc3a25661912b31a85598c42acc5a15664102b31c81598d40accb1f56654fab3287d59973caccb1e56654f2b33075599a38accc9c56660e2b3326d59844ca8c1a65460132a30e9551864aa8c2a5546112aa3069551824aa8c0a55462522a31091518748a8c3245461522a30891518b46a8c523546251aa3108d518746a8c7225463512a31489519142a8c8215463d0aa31c85519340a8c92054658faa32e7951993aa8cd9c54668e2a30a9949844ca4c1a6526093293029949804ca4c4a5526212a930e9549864aa4c2a5526112a931291498848a4c3a45261922930a91498c46a4c523526251a931c89498d44a4c622526490a932285499042a4c7a15265102932681499240a4c8a052660fa933079499b3aa4cd1d52664ea93367149824ea0c0a7506013a83129941884ca0c3a65061932830a9941844ca0c6255062d2a83149541894aa0c4255063122831691418a48a0c4a4506391a831a8d418c46a0c9225064512832089418f44a0c722506510a832685419242a0cba05065902832a81419440a0cd1f50664fa83307d419a3ca0cc9e5066cea831899398b4c9cc5264e62532731099398e4a9cc6a54e6312a731695398f489cc6a44e6312273248d3991469cc8234e63d1a7326893992449cc8a24e65d0a732c853995429cca214e66102732e81399c3e9ccd9f4e668fa733879399b3c9cc9a54c6492a63229531904a98c7a54c64d2263249131914898cb234c6551a63288d31934698cba24c65912632a8931994298cc214c66902633281319d3e98ce9e4c65922532a9129944894c9a44a65d1a532c8d29954694cc224a66d0a53348529994294ce204a66d02533c7d29984690cba3486591a43328921984490ce214866d0a433485219d4090ce204866d02433c7d219a448ccca2466750a333885199b428ccea0466750a233e81119e4088c43940ee5033940ae50239406e50139402e5003941ce106b8418e105b8414e104b8410e103b840ce10937422dd083741edd073741add0637428d909b6424d908b6420d907b641cd90d35432d50c3542ed50b3542ad50d34432d10c3442ed10eb3438cd0db3434cd0cb343cc90eb2438c90db243ec50f3143ac50fb043cc110af440bd11ae444b910ae446b5112d44ab1122c446b1112c44cad12ab448ad11ab44ea9132a44aa913a944ca513a8472a199b0566c119b0366c099b0166c35930c64c2d930a64c25930864c458b1062c3d8b0e62c358b0c62c49831160c41830f60c3983175ec597b155ec517b175cc5973155cc656b185ac5d6b1958c61631a56c6d531a54c714b2050c7d431e50c813b1f4ec793b204cc852b2248c85232246cd5da3b37

private def chunk0_b85 : List Record := records 48 0x166c35930c64c2d930a64c25930864c458b1062c3d8b0e62c358b0c62c49831160c41830f60c3983175ec597b155ec517b175cc5973155cc656b185ac5d6b1958c61631a56c6d531a54c714b2050c7d431e50c813b1f4ec793b204cc852b2248c85232246cd5da3b37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b85 : chunk0_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk0_b85 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b85 : accumulate 1072822134 4194304 chunk0_b85 0 = state0_b85 := by
  decide +kernel

private def chunk1_b85 : List Record := records 48 0x5daa166a855aa1a68865a2186885da21d668719a1b668699a1966879921d64871921b6487d8a1e628758a1f6087982215e8817a235c88972215c88d6a225a89562245888d6222588995a25568915a235689d5226548955227528994a27508e5433360acd8233606cd81336

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b85 : chunk1_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk1_b85 state0_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b85 : accumulate 1072822134 4194304 chunk1_b85 state0_b85 = state1_b85 := by
  decide +kernel

private def chunk2_b85 : List Record := records 48 0x1d4090ce204866d02433c7d219a448ccca2466750a333885199b428ccea0466750a233e81119e4088c43940ee5033940ae50239406e50139402e5003941ce106b8418e105b8414e104b8410e103b840ce10937422dd083741edd073741add0637428d909b6424d908b6420d907b641cd90d35432d50c354

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b85 : chunk2_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk2_b85 state1_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b85 : accumulate 1072822134 4194304 chunk2_b85 state1_b85 = state2_b85 := by
  decide +kernel

private def chunk3_b85 : List Record := records 48 0x387d399b3e9ccd1f4e670f273367939934a98c9254c6452a632095318f4a98c9a44c6492263229131964698caa34c6511a63268d31974498cb224c6551263328531984298cd204c66502633a7d319d3c98cb244a6552253289129934894cba34a6591a532a8d29984494cda14a6690a533285299c4094cda04a678fa53308d21974690cb234866512433089219c4290cda1486690a43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b85 : chunk3_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk3_b85 state2_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b85 : accumulate 1072822134 4194304 chunk3_b85 state2_b85 = state3_b85 := by
  decide +kernel

private def chunk4_b85 : List Record := records 48 0x1491418948a0c723506351a83188d419244a0c8a25064112831e89418e44a0ca215064d0a832485419740a0cb205065502832881419a3ea0cc9f50660fa83347941993ca0cd9d5063132731699398a4c9cc4a64e62132731c95398d4a9cc6254e62d2a731e91398d489cc6244e6491a73228d3990469cc7a34e64d127324893991449ccba14e6590a732a853994429ccc204e65d0273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b85 : chunk4_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk4_b85 state3_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b85 : accumulate 1072822134 4194304 chunk4_b85 state3_b85 = state4_b85 := by
  decide +kernel

private def chunk5_b85 : List Record := records 48 0x9949894aa4c4255261d2a930c9549854aa4c2255262522931091498748a4c324526152293188d498a46a4c4a35263912931a89498c44a4c921526450a932085498f42a4ca205264d02932481499140a4cc1f52660f2933675499a3aa4cc9d5266ce293049d41814ea0c027506253283109941874ca0c3265061532830899418c4aa0c5a5506292a83129541884aa0c6245062d2283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b85 : chunk5_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk5_b85 state4_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b85 : accumulate 1072822134 4194304 chunk5_b85 state4_b85 = state5_b85 := by
  decide +kernel

private def chunk6_b85 : List Record := records 48 0x2e7959963cacca9e56660eab33471599938accc1c56664dab3089951834ca8c0265461d2aa30c9551854aa8c2255460d2aa3049551814aa8c4a45462122a30e91518648a8c2a45461122a3168d518a46a8c4a3546211aa30e8d518e44a8c6a25462912a32285519042a8c7a1546390aa32681519240a8cb1f5465cf2a33275519b38a8cd1c546153293089949834ca4c126526053293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b85 : chunk6_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk6_b85 state5_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b85 : accumulate 1072822134 4194304 chunk6_b85 state5_b85 = state6_b85 := by
  decide +kernel

private def chunk7_b85 : List Record := records 48 0xc89618544b0c1a25860912c30289618b42b0c4a1586210ac30e85618e40b0c6205862902c3267d61923eb0c89f5864cf2c3247961913cb0cb1d58654eac32875619838b0cc1a586092ab3029559804aacc2245660d22b30491598148acc4235661d1ab30a8d598346acc5a25662912b31089598744acc322566350ab31885598b42acc8205663902b31a8159963eacca9f56650fab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b85 : chunk7_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk7_b85 state6_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b85 : accumulate 1072822134 4194304 chunk7_b85 state6_b85 = state7_b85 := by
  decide +kernel

private def chunk8_b85 : List Record := records 48 0x2269799530bcca185e658baf32a5d798244b8c0225c6110ae31481718740b8c81f5c638fae32079718f3cb8c71e5c634f2e3287571923ab8ca1c5c65cdae32c6d719436b8cc1a5c60d12d30489698942b4c4215a6110ad31481698940b4c4205a61d02d3227d69903eb4c79f5a640f2d32a7569943ab4c99d5a65ce2d32c71699538b4cb9b5a658dad32a6d699834b4c1235861d12c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b85 : chunk8_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk8_b85 state7_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b85 : accumulate 1072822134 4194304 chunk8_b85 state7_b85 = state8_b85 := by
  decide +kernel

private def chunk9_b85 : List Record := records 48 0x675918236c8c29a6462ccb231c5991912ac8c69564648a323007989863ac4c29d62608eb131271898438c4c59a6262ccb131e61898c30c4c91562644ab13265189813ec0c39d6061ce303146d818836c0c61a60628d3032061818f30c0c69860648bb03225d81932cc0ca156064cab032455818040bcc41f5e61cfaf3147979893cbcc41e5e634eaf31675799038bcc69c5e64cd2f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b85 : chunk9_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk9_b85 state8_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b85 : accumulate 1072822134 4194304 chunk9_b85 state8_b85 = state9_b85 := by
  decide +kernel

private def chunk10_b85 : List Record := records 48 0x6d029582650aa56285225542347c22183e111236fc8ead5c4081b93022dc1831cdcc30c6e6105b730c25b9821ed8c08f6c62863630a31b1812ed4c0176a614b3530859a9822ad4c4146a62c9b531249a98c20d4c11868618bb430c59a1892ad0c29568624a3430e51a18628d0c6906860ccb330265998830ccc31866614c3331459998d2accc61566628ab331a51998f26ccc693666389333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b85 : chunk10_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk10_b85 state9_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b85 : accumulate 1072822134 4194304 chunk10_b85 state9_b85 = state10_b85 := by
  decide +kernel

private def chunk11_b85 : List Record := records 9 0x1a714b313681330132852b010a7562f10e9d42f1348932e118895ad112815ad12a914ac1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b85 : chunk11_b85.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b85 : ℕ := eval% accumulate 1072822134 4194304 chunk11_b85 state10_b85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b85 : accumulate 1072822134 4194304 chunk11_b85 state10_b85 = state11_b85 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b85 :
    records 537 input85 = chunk0_b85 ++ (chunk1_b85 ++ (chunk2_b85 ++ (chunk3_b85 ++ (chunk4_b85 ++ (chunk5_b85 ++ (chunk6_b85 ++ (chunk7_b85 ++ (chunk8_b85 ++ (chunk9_b85 ++ (chunk10_b85 ++ (chunk11_b85))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid85 : (records 537 input85).all (valid 7) = true := by
  rw [partition_b85]
  simp only [List.all_append, valid0_b85, valid1_b85, valid2_b85, valid3_b85, valid4_b85, valid5_b85, valid6_b85, valid7_b85, valid8_b85, valid9_b85, valid10_b85, valid11_b85, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b85 : state11_b85 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered85 :
    accumulate 1072822134 4194304 (records 537 input85) 0 = mask 4194304 := by
  calc
    accumulate 1072822134 4194304 (records 537 input85) 0 = state11_b85 := by
      rw [partition_b85, accumulate_append, edge0_b85, accumulate_append, edge1_b85, accumulate_append, edge2_b85, accumulate_append, edge3_b85, accumulate_append, edge4_b85, accumulate_append, edge5_b85, accumulate_append, edge6_b85, accumulate_append, edge7_b85, accumulate_append, edge8_b85, accumulate_append, edge9_b85, accumulate_append, edge10_b85, edge11_b85]
    _ = mask 4194304 := lastMask_b85

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage85 (q : ℕ) (lo : 1072822134 ≤ q) (hi : q < 1077016438) :
    Reach weight (range 132) 7 q :=
  certificate 1072822134 4194304 537 input85 witnessValid85 witnessCovered85 q lo hi

private def input86 : ℕ := 0x2858eb912e653331183d7311226d5301246162f12a7152e11a9d4ad11c9942d10aa552b11e85e91736f487a4784551ba242a1a10206e4c0027260063830c21c1850ee0c2067060463731029b98324d8c28f6c61473631035b18a16d8c2166a620a353104da98032d0c2976861cab431651a18828d0c6136862c93431c45a18d1ed0c29a6660cd3330469998532ccc1996662cbb33145d99892eccc69666630ab33204d998f26ccc693666408b331e4599843ac8c19d64600eb230271918536c8c21b6460cdb230e69918e30c8c61864640bb23225991912ac8c79564644a3232051918f28c8c29d62608eb130a71898a32c4c79862634c313205d89932cc4c19f60608fb03027d81833cc0c41d60614eb031271818c36c0c59b60628db031c69818d34c0c61a60630cb03226181932ec0c91760648b303285581922ac0c0205e628faf3107d79873ebcc71d5e634eaf32071798f38bcc81b5e64cd2f32269799332bccb985e658baf30489718044b8c3215c6110ae31681718740b8c89f5c648f2e3227971933ab8c91d5c65ce2e32c71719538b8ca1c5c65cdae32c6d719734b8c0235a61112d30689698244b4c0a25a6290ad31085698742b4c3215a6150ad31881698b40b4c5205a62502d3108169923eb4c89f5a640fad31e7d69933cb4c81e5a658ead32a75699738b4cb1c5a658dad33069699832b4c1a3586091ac3008d618844b0c3a25861912c30a89618444b0c1a25860512c31885618942b0c4215863902c3188161933eb0c91f58644fac3287961963ab0ca1d5865ce2c3306d619934b0c225566052ab30095598548acc2245660d22b30491598148acc024566251ab3108d598746acc323566151ab3088d598b44acc4225661d12b31c85598c42acc8a05664102b31e81598e40accb9f56658fab32c7959953caccc9d56660eab33471599938accc1c56668dab3326d59824ca8c0a65460132a30e9551864aa8c2a5546112aa30695518948a8c4245461d22a30c91518548a8c6235462d1aa3148d518846a8c7225463112a31689519242a8c8a1546410aa32681519240a8c8a054660faa32e7d51983ca8cd1d54664eaa33671519a38a8c326526153293069949814ca4c026526252a930c9549854aa4c5a45262922931291498748a4c324526311a93168d498e44a4c6a25263112932685499242a4c8a1526410a931e85499440a4c9a0526490293307d49993ca4cc1e5266cea93347549993aa4cd9c526113a83069d41824ea0c0a7506013a83149941894ca0c4265061d32830c9941854ca0c6255062d2a83149541894aa0c6a45062d22831491419046a0c7a3506391a831a8d418c46a0c9225064512831e89419642a0caa1506510a832685419740a0cb205065502832881419b3ca0cd1e50664f2833675418c4c9cc5a64e62932731299398e4a9cc6a54e6312a732091398f489cc7244e6352273248d3991469cc8234e63d1a7328893993449cc9224e64512732e853996429ccaa14e6610273387d399b3e9cce1e4e66cf273269531924a98c8a54c6412a63289131924898c8a44c65d1a632c8d31954698ca234c65d12632c8931954498cd214c6650a633085319b4098cd204c66502633c7d319d3e98cba44a65922532a9129944894cba34a6591a532a8d29994494cc224a66d0a533485299d4094ce204a66d02533c7d29984690cba3486691243328921984490ce214866d0a433485219d4090ce204866d02433c7d219b448ccd224666512333a85199c428ccda14667502333a85119f4088cf2044621ca0772819ca0572811ca0372809ca0172801ca0e70835c20c7082dc20a70825c2087081dc2126e845ba106e83dba0e6e835ba0c6e855b2146c84db2126c845b2106c83db21a6a865aa186a85daa1a68865a218688759a1c6686d9a1a668659a1f64879921d64871921b6487d8a1e628758a1f6087982215e8817a235c88972245a88d6a225a89562245888d6222588995a25568915a27548995227528994a27508e5443360ecd833360acd8233606cd86b2618c985b2614c984b2622c5883161ec5873161ac58930622c1883061ec18baf62cbd8aaf62eb98b2e62ab98cad630b58cac634ad8daa634a98ea9638a5902863ea18f286409d8fa763c9d90266449590a56469191246448d9abb47

private def chunk0_b86 : List Record := records 48 0x43360ecd833360acd8233606cd86b2618c985b2614c984b2622c5883161ec5873161ac58930622c1883061ec18baf62cbd8aaf62eb98b2e62ab98cad630b58cac634ad8daa634a98ea9638a5902863ea18f286409d8fa763c9d90266449590a56469191246448d9abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b86 : chunk0_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk0_b86 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b86 : accumulate 1077016438 4194304 chunk0_b86 0 = state0_b86 := by
  decide +kernel

private def chunk1_b86 : List Record := records 48 0x51b2136c849b2116c841b20f6c869aa196a861aa176a869a21968861a21d668719a1b668699a196687d921e64875921c6486d921f628798a1d6287d821e608857a205e88d72225c8916a235a8896a25588916223588896226568955a245689d52265489d4a265289d42395

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b86 : chunk1_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk1_b86 state0_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b86 : accumulate 1077016438 4194304 chunk1_b86 state0_b86 = state1_b86 := by
  decide +kernel

private def chunk2_b86 : List Record := records 48 0x78fa53308d21974690cd224866512433089219c4290cda1486690a433a81219c4090cda048678fa433689199a448ccca2466750a333885199b428ccea0466750a233e81119e4088c43940ee5033940ae50239406e50139402e5003941ce106b8418e105b8414e104b8410e103b8424dd08b7420dd07b741cdd06b7418dd0ab64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b86 : chunk2_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk2_b86 state1_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b86 : accumulate 1077016438 4194304 chunk2_b86 state1_b86 = state2_b86 := by
  decide +kernel

private def chunk3_b86 : List Record := records 48 0x28893993449cc9224e64512732e853996429ccaa14e6610273387d399b3e9cce1e4e66cf273269531924a98c8a54c6412a63289131924898c8a44c65d1a632c8d31954698ca234c65d12632c8931954498cd214c6650a633085319b4098cd204c66502633c7d319d3e98cba44a65922532a9129944894cba34a6591a532a8d29994494cc224a66d0a533485299d4094ce204a66d0253

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b86 : chunk3_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk3_b86 state2_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b86 : accumulate 1077016438 4194304 chunk3_b86 state2_b86 = state3_b86 := by
  decide +kernel

private def chunk4_b86 : List Record := records 48 0x149941894ca0c4265061d32830c9941854ca0c6255062d2a83149541894aa0c6a45062d22831491419046a0c7a3506391a831a8d418c46a0c9225064512831e89419642a0caa1506510a832685419740a0cb205065502832881419b3ca0cd1e50664f2833675418c4c9cc5a64e62932731299398e4a9cc6a54e6312a732091398f489cc7244e6352273248d3991469cc8234e63d1a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b86 : chunk4_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk4_b86 state3_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b86 : accumulate 1077016438 4194304 chunk4_b86 state3_b86 = state4_b86 := by
  decide +kernel

private def chunk5_b86 : List Record := records 48 0x2681519240a8c8a054660faa32e7d51983ca8cd1d54664eaa33671519a38a8c326526153293069949814ca4c026526252a930c9549854aa4c5a45262922931291498748a4c324526311a93168d498e44a4c6a25263112932685499242a4c8a1526410a931e85499440a4c9a0526490293307d49993ca4cc1e5266cea93347549993aa4cd9c526113a83069d41824ea0c0a7506013a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b86 : chunk5_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk5_b86 state4_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b86 : accumulate 1077016438 4194304 chunk5_b86 state4_b86 = state5_b86 := by
  decide +kernel

private def chunk6_b86 : List Record := records 48 0x108d598746acc323566151ab3088d598b44acc4225661d12b31c85598c42acc8a05664102b31e81598e40accb9f56658fab32c7959953caccc9d56660eab33471599938accc1c56668dab3326d59824ca8c0a65460132a30e9551864aa8c2a5546112aa30695518948a8c4245461d22a30c91518548a8c6235462d1aa3148d518846a8c7225463112a31689519242a8c8a1546410aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b86 : chunk6_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk6_b86 state5_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b86 : accumulate 1077016438 4194304 chunk6_b86 state5_b86 = state6_b86 := by
  decide +kernel

private def chunk7_b86 : List Record := records 48 0x108169923eb4c89f5a640fad31e7d69933cb4c81e5a658ead32a75699738b4cb1c5a658dad33069699832b4c1a3586091ac3008d618844b0c3a25861912c30a89618444b0c1a25860512c31885618942b0c4215863902c3188161933eb0c91f58644fac3287961963ab0ca1d5865ce2c3306d619934b0c225566052ab30095598548acc2245660d22b30491598148acc024566251ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b86 : chunk7_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk7_b86 state6_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b86 : accumulate 1077016438 4194304 chunk7_b86 state6_b86 = state7_b86 := by
  decide +kernel

private def chunk8_b86 : List Record := records 48 0x285581922ac0c0205e628faf3107d79873ebcc71d5e634eaf32071798f38bcc81b5e64cd2f32269799332bccb985e658baf30489718044b8c3215c6110ae31681718740b8c89f5c648f2e3227971933ab8c91d5c65ce2e32c71719538b8ca1c5c65cdae32c6d719734b8c0235a61112d30689698244b4c0a25a6290ad31085698742b4c3215a6150ad31881698b40b4c5205a62502d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b86 : chunk8_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk8_b86 state7_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b86 : accumulate 1077016438 4194304 chunk8_b86 state7_b86 = state8_b86 := by
  decide +kernel

private def chunk9_b86 : List Record := records 48 0x204d998f26ccc693666408b331e4599843ac8c19d64600eb230271918536c8c21b6460cdb230e69918e30c8c61864640bb23225991912ac8c79564644a3232051918f28c8c29d62608eb130a71898a32c4c79862634c313205d89932cc4c19f60608fb03027d81833cc0c41d60614eb031271818c36c0c59b60628db031c69818d34c0c61a60630cb03226181932ec0c91760648b303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b86 : chunk9_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk9_b86 state8_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b86 : accumulate 1077016438 4194304 chunk9_b86 state8_b86 = state9_b86 := by
  decide +kernel

private def chunk10_b86 : List Record := records 48 0x2e653331183d7311226d5301246162f12a7152e11a9d4ad11c9942d10aa552b11e85e91736f487a4784551ba242a1a10206e4c0027260063830c21c1850ee0c2067060463731029b98324d8c28f6c61473631035b18a16d8c2166a620a353104da98032d0c2976861cab431651a18828d0c6136862c93431c45a18d1ed0c29a6660cd3330469998532ccc1996662cbb33145d99892eccc69666630ab33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b86 : chunk10_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk10_b86 state9_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b86 : accumulate 1077016438 4194304 chunk10_b86 state9_b86 = state10_b86 := by
  decide +kernel

private def chunk11_b86 : List Record := records 1 0x2858eb91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b86 : chunk11_b86.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b86 : ℕ := eval% accumulate 1077016438 4194304 chunk11_b86 state10_b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b86 : accumulate 1077016438 4194304 chunk11_b86 state10_b86 = state11_b86 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b86 :
    records 529 input86 = chunk0_b86 ++ (chunk1_b86 ++ (chunk2_b86 ++ (chunk3_b86 ++ (chunk4_b86 ++ (chunk5_b86 ++ (chunk6_b86 ++ (chunk7_b86 ++ (chunk8_b86 ++ (chunk9_b86 ++ (chunk10_b86 ++ (chunk11_b86))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid86 : (records 529 input86).all (valid 7) = true := by
  rw [partition_b86]
  simp only [List.all_append, valid0_b86, valid1_b86, valid2_b86, valid3_b86, valid4_b86, valid5_b86, valid6_b86, valid7_b86, valid8_b86, valid9_b86, valid10_b86, valid11_b86, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b86 : state11_b86 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered86 :
    accumulate 1077016438 4194304 (records 529 input86) 0 = mask 4194304 := by
  calc
    accumulate 1077016438 4194304 (records 529 input86) 0 = state11_b86 := by
      rw [partition_b86, accumulate_append, edge0_b86, accumulate_append, edge1_b86, accumulate_append, edge2_b86, accumulate_append, edge3_b86, accumulate_append, edge4_b86, accumulate_append, edge5_b86, accumulate_append, edge6_b86, accumulate_append, edge7_b86, accumulate_append, edge8_b86, accumulate_append, edge9_b86, accumulate_append, edge10_b86, edge11_b86]
    _ = mask 4194304 := lastMask_b86

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage86 (q : ℕ) (lo : 1077016438 ≤ q) (hi : q < 1081210742) :
    Reach weight (range 132) 7 q :=
  certificate 1077016438 4194304 529 input86 witnessValid86 witnessCovered86 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1064433526≤q) (hi : q<1081210742) :
    Reach weight (range 132) 7 q := by
  by_cases t83 : q<1068627830
  · exact coverage83 q (by omega) t83
  by_cases t84 : q<1072822134
  · exact coverage84 q (by omega) t84
  by_cases t85 : q<1077016438
  · exact coverage85 q (by omega) t85
  exact coverage86 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
