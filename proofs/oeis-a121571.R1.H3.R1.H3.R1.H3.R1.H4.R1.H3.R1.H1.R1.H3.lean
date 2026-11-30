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

private def caps8 : List (List (Option ℕ)) := [[none,(some 148035281),none,none,none,none,none],[none,(some 148032395),(some 148035342),none,none,none,none],[none,(some 148028666),(some 148032514),(some 148035461),none,none,none],[none,(some 148021205),(some 148029014),(some 148032862),(some 148035809),none,none],[none,(some 148009974),(some 148021748),(some 148029557),(some 148033405),(some 148036352),none],[none,(some 147996895),(some 148011140),(some 148022914),(some 148030723),(some 148034571),(some 148037518)],[none,(some 147979510),(some 147999842),(some 148014087),(some 148025861),(some 148033670),(some 148037518)],[none,(some 147950481),(some 147983358),(some 148003690),(some 148017935),(some 148029709),(some 148037518)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 147907801),(some 147958290),(some 147991167),(some 148011499),(some 148025744),(some 148037518)],[none,(some 147861884),(some 147919575),(some 147970064),(some 148002941),(some 148023273),(some 148037518)],[none,(some 147792166),(some 147876129),(some 147933820),(some 147984309),(some 148017186),(some 148037518)],[none,(some 147706616),(some 147812498),(some 147896461),(some 147954152),(some 148004641),(some 148037518)],[none,(some 147621167),(some 147739493),(some 147845375),(some 147929338),(some 147987029),(some 148037518)],[none,(some 147509364),(some 147671656),(some 147789982),(some 147895864),(some 147979827),(some 148037518)],[none,(some 147369312),(some 147567055),(some 147729347),(some 147847673),(some 147953555),(some 148037518)],[none,(some 147191849),(some 147453275),(some 147651018),(some 147813310),(some 147931636),(some 148037518)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 146928859),(some 147297731),(some 147559157),(some 147756900),(some 147919192),(some 148037518)],[none,(some 146613600),(some 147047185),(some 147416057),(some 147677483),(some 147875226),(some 148037518)],[none,(some 146306930),(some 146775892),(some 147209477),(some 147578349),(some 147839775),(some 148037518)],[none,(some 145958508),(some 146504673),(some 146973635),(some 147407220),(some 147776092),(some 148037518)],[none,(some 145631775),(some 146219934),(some 146766099),(some 147235061),(some 147668646),(some 148037518)],[none,(some 145321283),(some 146000647),(some 146588806),(some 147134971),(some 147603933),(some 148037518)],[none,(some 144670932),(some 145754868),(some 146434232),(some 147022391),(some 147568556),(some 148037518)],[none,(some 143912811),(some 145139894),(some 146223830),(some 146903194),(some 147491353),(some 148037518)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 142991162),(some 144458976),(some 145686059),(some 146769995),(some 147449359),(some 148037518)],[none,(some 142023900),(some 143579321),(some 145047135),(some 146274218),(some 147358154),(some 148037518)],[none,(some 140649579),(some 142703264),(some 144258685),(some 145726499),(some 146953582),(some 148037518)],[none,(some 139567325),(some 141733515),(some 143787200),(some 145342621),(some 146810435),(some 148037518)],[none,(some 138262853),(some 140794408),(some 142960598),(some 145014283),(some 146569704),(some 148037518)],[none,(some 136789368),(some 139730667),(some 142262222),(some 144428412),(some 146482097),(some 148037518)],[none,(some 135103971),(some 138344789),(some 141286088),(some 143817643),(some 145983833),(some 148037518)],[none,(some 133425385),(some 137157656),(some 140398474),(some 143339773),(some 145871328),(some 148037518)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 131313968),(some 135591575),(some 139323846),(some 142564664),(some 145505963),(some 148037518)],[none,(some 129373510),(some 133845523),(some 138123130),(some 141855401),(some 145096219),(some 148037518)],[none,(some 126769545),(some 132314809),(some 136786822),(some 141064429),(some 144796700),(some 148037518)],[none,(some 124229163),(some 130010363),(some 135555627),(some 140027640),(some 144305247),(some 148037518)],[none,(some 121685857),(some 127961434),(some 133742634),(some 139287898),(some 143759911),(some 148037518)],[none,(some 119429134),(some 125963464),(some 132239041),(some 138020241),(some 143565505),(some 148037518)],[none,(some 115642316),(some 123901147),(some 130435477),(some 136711054),(some 142492254),(some 148037518)],[none,(some 110883524),(some 121187580),(some 129446411),(some 135980741),(some 142256318),(some 148037518)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 105601233),(some 116664724),(some 126968780),(some 135227611),(some 141761941),(some 148037518)],[none,(some 100418233),(some 111876810),(some 122940301),(some 133244357),(some 141503188),(some 148037518)],[none,(some 94672165),(some 106952563),(some 118411140),(some 129474631),(some 139778687),(some 148037518)],[none,(some 89335960),(some 102930996),(some 115211394),(some 126669971),(some 137733462),(some 148037518)],[none,(some 85584172),(some 99640016),(some 113235052),(some 125515450),(some 136974027),(some 148037518)],[none,(some 80109638),(some 96647663),(some 110703507),(some 124298543),(some 136578941),(some 148037518)],[none,(some 73391255),(some 91568215),(some 108106240),(some 122162084),(some 135757120),(some 148037518)],[none,(some 65736859),(some 85671653),(some 103848613),(some 120386638),(some 134442482),(some 148037518)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 57514752),(some 79331895),(some 99266689),(some 117443649),(some 133981674),(some 148037518)],[none,(some 49097344),(some 71570596),(some 93387739),(some 113322533),(some 131499493),(some 148037518)],[none,(some 41104788),(some 65635369),(some 88108621),(some 109925764),(some 129860558),(some 148037518)],[none,(some 33303250),(some 59281748),(some 83812329),(some 106285581),(some 128102724),(some 148037518)],[none,(some 26512011),(some 53238044),(some 79216542),(some 103747123),(some 126220375),(some 148037518)],[none,(some 17620609),(some 48329154),(some 75055187),(some 101033685),(some 125564266),(some 148037518)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 3081886),(some 40093861),(some 70802406),(some 97528439),(some 123506937),(some 148037518)],[none,none,(some 27612467),(some 64624442),(some 95332987),(some 122059020),(some 148037518)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 14611999),(some 53590965),(some 90602940),(some 121311485),(some 148037518)],[none,none,(some 1346678),(some 41338032),(some 80316998),(some 117328973),(some 148037518)],[none,none,none,(some 32055223),(some 72046577),(some 111025543),(some 148037518)],[none,none,none,(some 26992035),(some 69067198),(some 109058552),(some 148037518)],[none,none,none,(some 15955948),(some 65971001),(some 108046164),(some 148037518)],[none,none,none,(some 1446474),(some 55947302),(some 105962355),(some 148037518)],[none,none,none,none,(some 43521637),(some 98022465),(some 148037518)],[none,none,none,none,(some 31867612),(some 93536690),(some 148037518)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 41237232),(some 91842362)],[none,none,none,none,none,(some 41237232),(some 91842362)],[none,none,none,none,none,(some 41237232),(some 91842362)],[none,none,none,none,none,(some 41237232),(some 91842362)],[none,none,none,none,none,(some 41237232),(some 91842362)],[none,none,none,none,none,(some 41237232),(some 91842362)]]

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
private def input87 : ℕ := 0x124cc3e114496b212c854301266162f13e891ae11c8d52d13a953ab1165e010c46f48b22764690bb22495d11448e88fa17244d5b5226bd910116e0c28e6e61073730039b9801adcc30a6e61093631235b1871ad8c58c6c6285b630a5da9892cd4c3956a618ab530e51a98c26d4c5916a604cb431655a18138ccc01c66604db330869998632ccc31866638b3331a55998f28ccc714666449b331e4d999022ccc79166610eb230871918338c8c49b64618db231669918934c8c39a64630cb231665918a32c8c49964620cb231c61918e2ec8c69764648b3231e55919328c8c91464600fb13027989803cc4c41d62618eb130675898836c4c59a62634cb132061898f30c4c69862640bb13265989922cc4c99562644ab13265189833ec0c11f60600fb03087981803cc0c41d60618eb030a75818a36c0c69a6063ccb032461819130c0c8186063cc303285d81932ec0c9166060502f30081798b3ebcc41f5e628f2f31079798f3abcc61d5e640daf31e6d799334bcca995e650caf32e61799430bcc0235c61112e30289718044b8c4215c6190ae31881718840b8c3a05c648fae31e7d71923cb8c81e5c63cf2e32a7571933ab8cb9c5c658e2e32c6d718046b4c2a25a60912d30289698044b4c4a15a6210ad30e85698642b4c6205a648fad3227d69903eb4cb1d5a650ead32e71699538b4cc1b5a664d2d33069699832b4c0245860d1ac3028d618046b0c4225861d12c30c89618544b0c6215862d0ac31485618942b0c7205863102c3287d61923eb0c89f58654f2c3287961933cb0cb9d58658eac32a75619838b0cc9b58660dac3326961804cacc225566092ab30295598648acc2a45661122b30491598148acc024566251ab3108d598746acc323566151ab31489598844acc8215663d0ab31c85598d42acc6215664902b32281599040acc7a05665cfab32c7d59953eacca1f5665cf2b32a7959993aaccc1d56664e2b3326d59854ca8c2265460d32a3049951814ca8c026546252aa3109551864aa8c2a55462922a31291518848a8c3a45461922a30a91518c46a8c5a3546291aa3128d518e44a8c6a25463112a32485519042a8c7a15464d02a32481519140a8cc1f54660f2a3367551993aa8cd9c546013a930e9949864ca4c2a6526113293069949824ca4c0a6526292a93129549884aa4c3a5526192a930a95498b48a4c5245262522931091498748a4c6a3526311a93168d498a46a4c8225263d12931c89498d44a4c9a1526490a932285499042a4cb205265502932881499340a4cc9f52660fa93327949983ca4ce1d5266cea933475499b38a4c2275060d3a83049d41814ea0c0275062d3283149941894ca0c4265061d32830c99418c4aa0c5a5506292a831295418e48a0c6a45063122831691418a48a0c8235063d1a831c8d418d46a0c9225064512831e89419642a0caa1506510a832685419740a0cb20506550283347d419b3ca0cd1e50664f2833875418d4c9cc6264e62d3273149939904a9cc7a54e6392a731a953990489cc7a44e63922731a913993469cc9234e6451a73208d398f469ccaa24e651127326893997429ccb214e6550a733081399c3e9ccd9f4e674f2733879399b3c9cc9a54c6492a63229531944898c9244c65d1a632c8d31954698ca234c66112632e8931964498cd214c6650a633085319b4098cd204c678fa632e9129964894caa44a6512253308d29974694cca24a66112533885299b4294cd214a67502533881299b4094cf1f4a6611a43348921994490cc22486710a433685219d4090ce2048678fa433689199a448ccca2466750a333885199e408ccea0466790a233a85119f4088cf2044625ca087281dca0672815ca047280dca0272805ca0072839c20d70831c20b70829c20970821c2077084dba126e845ba106e83dba0e6e835ba0c6e859b2156c851b2136c849b2116c841b20f6c869aa196a861aa176a86da21a68865a218688759a1c6686d9a1a668659a1f64879921d64871921f628798a1d6287d821e608857a205e88d72225c8956a245a88d6a225a89562245888d6226568955a245689d52265489d4a265289d4239510cd83b360ccd82b3608cd81b361ac98632616c98532612c988b1620c587b161cc586b1624c188b0620c18baf62cbd8aaf62eb98b2e62ab98cad630b58dab634ad8daa634a98ea9638a5902863ea18f286409d8fa76429990266449590a56469191246448d9abb47

private def chunk0_b87 : List Record := records 48 0x39510cd83b360ccd82b3608cd81b361ac98632616c98532612c988b1620c587b161cc586b1624c188b0620c18baf62cbd8aaf62eb98b2e62ab98cad630b58dab634ad8daa634a98ea9638a5902863ea18f286409d8fa76429990266449590a56469191246448d9abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b87 : chunk0_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk0_b87 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b87 : accumulate 1081210742 4194304 chunk0_b87 0 = state0_b87 := by
  decide +kernel

private def chunk1_b87 : List Record := records 48 0x2ad90a36426d90936422d9083641ed90d35432d50c3542ed50db4434d10cb4430d10eb3438cd0db3434cd0cb343ec90f3243ac90e3243ec50f3143ac50fb043cc110af440bd11ae444b912ad448b511ad444b512ac448b111ac44cad12ab448ad13aa44ca913a944ca513a84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b87 : chunk1_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk1_b87 state0_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b87 : accumulate 1081210742 4194304 chunk1_b87 state0_b87 = state1_b87 := by
  decide +kernel

private def chunk2_b87 : List Record := records 48 0x1e3e94cc23486691243328921984490ce214866d0a433a81219c4090cf1f4866d123334891999448ccea1466710a333c81199d408ccf21446750a233e81119e4088c4b9410e503b940ce502b9408e501b9404e500b9400e5073841ae10638416e10538412e1043840ee109b7424dd08b7420dd07b741cdd06b7418dd0b364

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b87 : chunk2_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk2_b87 state1_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b87 : accumulate 1081210742 4194304 chunk2_b87 state1_b87 = state2_b87 := by
  decide +kernel

private def chunk3_b87 : List Record := records 48 0x248d3991469cc8234e63d1a732a893994449cc9a24e65d0a732c853995429ccc204e670fa73367d399d3c9cce1e4e66cf273269531924a98c8a54c6512263249131974698cb234c6551a63288d31984498cba24c6591263348531994298cc214c66d02633481319e3e98cba44a65922532a9129944894cc234a65d1a53328929984494ce214a66d0a533485299d4094ce204a66d0253

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b87 : chunk3_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk3_b87 state2_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b87 : accumulate 1081210742 4194304 chunk3_b87 state2_b87 = state3_b87 := by
  decide +kernel

private def chunk4_b87 : List Record := records 48 0x9d418b4ca0c526506253283109941874ca0c326506312a831695418a4aa0c4a55063922831a91418c48a0c5a4506292283208d418f46a0c723506351a832489419144a0c7a2506590a832a85419442a0c9a15065d02832c81419540a0cd1f5066cf283347941993ca0ce1d5063532731899398b4c9cc5264e6412a731e95398e4a9cc6a54e64122731e91398e489cc6a44e64d1a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b87 : chunk4_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk4_b87 state3_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b87 : accumulate 1081210742 4194304 chunk4_b87 state3_b87 = state4_b87 := by
  decide +kernel

private def chunk5_b87 : List Record := records 48 0x367151804ea4c3a65261932930a9949844ca4c1a65260932930299498a4aa4c4a5526212a930e9549864aa4c2a55262d22931491498948a4c4245261d22931a8d498c46a4c5a3526291a932089498f44a4c7225263512932685499242a4c8a1526410a932c81499540a4ca205264d0293327d49983ea4cc9e52660f2933875499b3aa4cd1d5266ce293089d41834ea0c127506053a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b87 : chunk5_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk5_b87 state4_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b87 : accumulate 1081210742 4194304 chunk5_b87 state4_b87 = state5_b87 := by
  decide +kernel

private def chunk6_b87 : List Record := records 48 0x1885599240acc8a05664102b31e8159973eaccb1f56654fab3287d59973cacca9e56664eab33075599938accc9b5661532a3089951834ca8c1265460532a3009951894aa8c425546192aa30a95518a48a8c4a45462122a30e91518648a8c2a4546311aa3168d518a46a8c4a35463912a31a89518c44a8c921546410aa31e85519340a8c9205464502a3307d51983ca8cd9d54664eaa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b87 : chunk6_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk6_b87 state5_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b87 : accumulate 1081210742 4194304 chunk6_b87 state5_b87 = state6_b87 := by
  decide +kernel

private def chunk7_b87 : List Record := records 48 0x91618346b0c0a3586011ac31089618744b0c3225861512c31885618b42b0c521586250ac31c81618c40b0ca1f58648fac3227d61953cb0ca1e5864cf2c32e7561963ab0ca9d58660e2c3326d619836b0cc9a5860132b3089559824aacc0a55661922b30a91598448acc1245660522b30091598946acc4235661d1ab30c8d598546acc5225662112b32085598f42acc721566350ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b87 : chunk7_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk7_b87 state6_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b87 : accumulate 1081210742 4194304 chunk7_b87 state6_b87 = state7_b87 := by
  decide +kernel

private def chunk8_b87 : List Record := records 48 0x1875799036bcc79b5e64cd2f32a65799432bccb985e650c2f3008d718444b8c0a25c60112e31085718642b8c6205c62102e30e8171923eb8c79f5c648f2e32079718f3cb8ca9d5c64ceae32e71719638b8cb1b5c6011ad30a89698244b4c0a25a60112d31285698842b4c3a15a6190ad3188169923eb4c89f5a640fad32c7569943ab4cb9c5a654e2d3306d699934b4cc1a5a660cad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b87 : chunk8_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk8_b87 state7_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b87 : accumulate 1081210742 4194304 chunk8_b87 state7_b87 = state8_b87 := by
  decide +kernel

private def chunk9_b87 : List Record := records 48 0x1a5d91922cc8c7956464ca323245191803ec4c09e62600f313107589863ac4c19d62620db131669898d32c4c8186263cc3131a6189902ec4c99662648b313265589912ac4c9946260cfb03047d81803ec0c21e60600f303107581863ac0c29d60628db031a69818f32c0c91860644c3032061818f30c0ca176064cbb032459818140bcc0205e62cfaf3107d798a3cbcc41e5e63ceaf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b87 : chunk9_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk9_b87 state8_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b87 : accumulate 1081210742 4194304 chunk9_b87 state8_b87 = state9_b87 := by
  decide +kernel

private def chunk10_b87 : List Record := records 48 0xa39b9841cdcc00e6e6006b730c29b98424d8c48d6c61c6b631631b18a16d8c2976a624b3530e55a9862ad4c3946a6309b531645a98132d0c59568604e3330071998136ccc21a66618cb330c61998e2cccc6956663ca3331c51999126ccc793666408b331e4599843ac8c21c6460ce323126d918636c8c59a64624d3230e69918c32c8c59964628cb231265918832c8c71864638bb23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b87 : chunk10_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk10_b87 state9_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b87 : accumulate 1081210742 4194304 chunk10_b87 state9_b87 = state10_b87 := by
  decide +kernel

private def chunk11_b87 : List Record := records 17 0x49330f845125ac84b2150c0499858bc4fa246b8472354b44ea54eac4597804311bd22c89d91a42ec89257445123a23e85c91356d489af644045b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b87 : chunk11_b87.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b87 : ℕ := eval% accumulate 1081210742 4194304 chunk11_b87 state10_b87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b87 : accumulate 1081210742 4194304 chunk11_b87 state10_b87 = state11_b87 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b87 :
    records 545 input87 = chunk0_b87 ++ (chunk1_b87 ++ (chunk2_b87 ++ (chunk3_b87 ++ (chunk4_b87 ++ (chunk5_b87 ++ (chunk6_b87 ++ (chunk7_b87 ++ (chunk8_b87 ++ (chunk9_b87 ++ (chunk10_b87 ++ (chunk11_b87))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid87 : (records 545 input87).all (valid 7) = true := by
  rw [partition_b87]
  simp only [List.all_append, valid0_b87, valid1_b87, valid2_b87, valid3_b87, valid4_b87, valid5_b87, valid6_b87, valid7_b87, valid8_b87, valid9_b87, valid10_b87, valid11_b87, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b87 : state11_b87 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered87 :
    accumulate 1081210742 4194304 (records 545 input87) 0 = mask 4194304 := by
  calc
    accumulate 1081210742 4194304 (records 545 input87) 0 = state11_b87 := by
      rw [partition_b87, accumulate_append, edge0_b87, accumulate_append, edge1_b87, accumulate_append, edge2_b87, accumulate_append, edge3_b87, accumulate_append, edge4_b87, accumulate_append, edge5_b87, accumulate_append, edge6_b87, accumulate_append, edge7_b87, accumulate_append, edge8_b87, accumulate_append, edge9_b87, accumulate_append, edge10_b87, edge11_b87]
    _ = mask 4194304 := lastMask_b87

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage87 (q : ℕ) (lo : 1081210742 ≤ q) (hi : q < 1085405046) :
    Reach weight (range 132) 7 q :=
  certificate 1081210742 4194304 545 input87 witnessValid87 witnessCovered87 q lo hi

private def input88 : ℕ := 0xb3e91a88d1cb9908d24b5889640a580944a99789a3ca568974ca158a44a9d40902504891d7e46cfbb21cadc11254dc8d286e45d5b420415c9810ae4c0837260c5b830629c18112e0c307706106b731031b98716dcc2916c60c83630e5da9862cd4c5156a620a3531a45a98c22d4c11968600cb430c61a18530d0c3976861cb3431255a18c24d0c7916863c83430271998434ccc11a66620c3330e61998e2cccc8146663ca333244d999026ccc7936663c93330275918838c8c29c64618db231669918934c8c41a6462ccb231265918d30c8c61864644bb23245991912cc8c91564640ab232451919226c8c01e6261ceb130a75898b38c4c49c62630db13166d898a36c4c71a62634d3131869898d32c4c61962644c3131c6189922ec4c99662648b313285589843ec0c19f60614f303047981813cc0c01e6061ceb030c75818b38c0c49c60640cb031a65819130c0c81860650bb03265d81922ec0c99660650ab032655818042bcc2205e60902f30281798b3ebcc51f5e624faf31879798b3cbcc49e5e63ceaf31a75799038bcc99b5e648daf3226d799434bcc99a5e658caf32a65799432bcc9995e65cc2f32a61799430bcc0235c61112e30489718144b8c4a15c6210ae30e85718642b8c6205c62902e3247d71913eb8c79f5c64cf2e32279718f3cb8cb1d5c654eae32c71719636b8ca9b5c660d2e3048d698146b4c0235a61512d30889698344b4c0a25a60112d31485698942b4c4215a61d0ad31681698a40b4c89f5a640fad31e7d69963ab4ca9d5a650ead32e71699538b4cb9b5a660d2d30095618248b0c0a4586151ac3048d618146b0c4a25862112c30e89618644b0c2a25863902c31a81618c40b0ca9f58650fac3267d61923eb0cb1e58654f2c3267961963ab0cc9c58660e2c3346d619936b0cc9a5860932b3029959804cacc325566152ab3089559834aacc125566052ab30095598748acc3245661522b30691598248acc523566251ab30e8d598646acc2a35663112b31689599042acc7a1566390ab32481599140acc8205663d02b32e7d59963eacca9f56650fab32e7959963cacca9e56668eab3327559983aaccd1c56668dab30c9951854ca8c2265460d32a3029951804ca8c4a5546212aa30e9551864aa8c2a55462d22a31491518948a8c4245461d22a3188d518b46a8c5235463d12a31c89518d44a8c6225464d0aa32485519142a8c7a15465502a32881519340a8cc1f54664f2a33675519a3aa8cd9c546013a93109949874ca4c326526153293089949834ca4c1265262d2a93149549894aa4c4255261d2a930c95498a48a4c4a45262122931c8d498d46a4c6235264112931e89498e44a4c6a25264d0a932485499142a4cb205265502932881499340a4cc9f52660fa93347949993ca4cc1e52670ea933675499b38a4c2a7506113a83069d41824ea0c0a7506013a831699418a4ca0c4a65062132830e9941864ca0c725506352a831895418b4aa0c5255063922831a91418c48a0c5a4506411a831e8d418e46a0c6a35064d12832289419044a0c7a25065d0a832c85419542a0ca215065d02832c81419540a0cd9f50668fa83327d419c3ca0cd9e50668f2833875418e4c9cc6a64e63132731699398a4c9cc8254e63d2a731c95398d4a9cc8a44e64122731e91398e489cc6a44e64d1a73248d3991469cc8234e65912732a893994449cc9a24e6610a732e853996429ccca04e66102733a7d399c3e9ccd9f4e674f2733879399b3c9cca254c64d2a63249531914a98caa44c6512263269131924898cba34c6591a632a8d31984498cba24c6690a633285319c4098cda04c66902633c7d31974894cb244a6552253289129984694cba34a6691253328929984494ce214a66d0a533485299d4094ce204a678fa53308d219a4490cca2486750a433885219b4290cea04867102433889199b448ccd22466750a333885199f408ccf204667d0a233c85119f4088cf2044625ca087281dca0672815ca047280dca0272805ca007283dc20e70835c20c7082dc20a70825c2087084dba126e845ba106e83dba0e6e835ba166c855b2146c84db2126c845b2106c83db21a6a865aa186a86da21a68865a218688759a1c6686d9a1a6687d921e64875921c6487d8a1e6287d821e608857a205e89172235c88972255a8916a235a8896a265889562245888d6226568955a245689d5226548a14a27528994a27508e54034610cd83b360ccd82b3608cd873261ac98632616c98532612c988b1620c587b161cc589b0624c188b062ebd8b2f62abd8bae62cb98cad630b58d2c636ad8d2b636a98d2a63aa58e29640a18fa863ca190276429990266449590a56469191246448d9abb47

private def chunk0_b88 : List Record := records 48 0x27508e54034610cd83b360ccd82b3608cd873261ac98632616c98532612c988b1620c587b161cc589b0624c188b062ebd8b2f62abd8bae62cb98cad630b58d2c636ad8d2b636a98d2a63aa58e29640a18fa863ca190276429990266449590a56469191246448d9abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b88 : chunk0_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk0_b88 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b88 : accumulate 1085405046 4194304 chunk0_b88 0 = state0_b88 := by
  decide +kernel

private def chunk1_b88 : List Record := records 48 0x2cd90ab6428d909b6424d908b6420d907b6434d50cb5430d50db4434d10cb4430d10eb3438cd0db3434cd0fb243cc90eb2438c90fb143cc50fb043cc110af440bd122e446b9112e44ab5122d446b5112d44cb112ac448b111ac44cad12ab448ad13aa44ca9142944ea513294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b88 : chunk1_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk1_b88 state0_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b88 : accumulate 1085405046 4194304 chunk1_b88 state0_b88 = state1_b88 := by
  decide +kernel

private def chunk2_b88 : List Record := records 48 0x690a533a81299c4094cf1f4a6611a43348921994490cea1486710a433685219d4090ce204867112333689199a448ccea1466710a333e81199e408ccfa1446790a233e81119e4088c4b9410e503b940ce502b9408e501b9404e500b9400e507b841ce106b8418e105b8414e104b8410e109b7424dd08b7420dd07b741cdd06b74

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b88 : chunk2_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk2_b88 state1_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b88 : accumulate 1085405046 4194304 chunk2_b88 state1_b88 = state2_b88 := by
  decide +kernel

private def chunk3_b88 : List Record := records 48 0x248d3991469cc8234e65912732a893994449cc9a24e6610a732e853996429ccca04e66102733a7d399c3e9ccd9f4e674f2733879399b3c9cca254c64d2a63249531914a98caa44c6512263269131924898cba34c6591a632a8d31984498cba24c6690a633285319c4098cda04c66902633c7d31974894cb244a6552253289129984694cba34a6691253328929984494ce214a66d0a53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b88 : chunk3_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk3_b88 state2_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b88 : accumulate 1085405046 4194304 chunk3_b88 state2_b88 = state3_b88 := by
  decide +kernel

private def chunk4_b88 : List Record := records 48 0xe9941864ca0c725506352a831895418b4aa0c5255063922831a91418c48a0c5a4506411a831e8d418e46a0c6a35064d12832289419044a0c7a25065d0a832c85419542a0ca215065d02832c81419540a0cd9f50668fa83327d419c3ca0cd9e50668f2833875418e4c9cc6a64e63132731699398a4c9cc8254e63d2a731c95398d4a9cc8a44e64122731e91398e489cc6a44e64d1a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b88 : chunk4_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk4_b88 state3_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b88 : accumulate 1085405046 4194304 chunk4_b88 state3_b88 = state4_b88 := by
  decide +kernel

private def chunk5_b88 : List Record := records 48 0x109949874ca4c326526153293089949834ca4c1265262d2a93149549894aa4c4255261d2a930c95498a48a4c4a45262122931c8d498d46a4c6235264112931e89498e44a4c6a25264d0a932485499142a4cb205265502932881499340a4cc9f52660fa93347949993ca4cc1e52670ea933675499b38a4c2a7506113a83069d41824ea0c0a7506013a831699418a4ca0c4a6506213283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b88 : chunk5_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk5_b88 state4_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b88 : accumulate 1085405046 4194304 chunk5_b88 state4_b88 = state5_b88 := by
  decide +kernel

private def chunk6_b88 : List Record := records 48 0x2e7d59963eacca9f56650fab32e7959963cacca9e56668eab3327559983aaccd1c56668dab30c9951854ca8c2265460d32a3029951804ca8c4a5546212aa30e9551864aa8c2a55462d22a31491518948a8c4245461d22a3188d518b46a8c5235463d12a31c89518d44a8c6225464d0aa32485519142a8c7a15465502a32881519340a8cc1f54664f2a33675519a3aa8cd9c546013a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b88 : chunk6_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk6_b88 state5_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b88 : accumulate 1085405046 4194304 chunk6_b88 state5_b88 = state6_b88 := by
  decide +kernel

private def chunk7_b88 : List Record := records 48 0xe89618644b0c2a25863902c31a81618c40b0ca9f58650fac3267d61923eb0cb1e58654f2c3267961963ab0cc9c58660e2c3346d619936b0cc9a5860932b3029959804cacc325566152ab3089559834aacc125566052ab30095598748acc3245661522b30691598248acc523566251ab30e8d598646acc2a35663112b31689599042acc7a1566390ab32481599140acc8205663d02b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b88 : chunk7_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk7_b88 state6_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b88 : accumulate 1085405046 4194304 chunk7_b88 state6_b88 = state7_b88 := by
  decide +kernel

private def chunk8_b88 : List Record := records 48 0xe85718642b8c6205c62902e3247d71913eb8c79f5c64cf2e32279718f3cb8cb1d5c654eae32c71719636b8ca9b5c660d2e3048d698146b4c0235a61512d30889698344b4c0a25a60112d31485698942b4c4215a61d0ad31681698a40b4c89f5a640fad31e7d69963ab4ca9d5a650ead32e71699538b4cb9b5a660d2d30095618248b0c0a4586151ac3048d618146b0c4a25862112c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b88 : chunk8_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk8_b88 state7_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b88 : accumulate 1085405046 4194304 chunk8_b88 state7_b88 = state8_b88 := by
  decide +kernel

private def chunk9_b88 : List Record := records 48 0x47981813cc0c01e6061ceb030c75818b38c0c49c60640cb031a65819130c0c81860650bb03265d81922ec0c99660650ab032655818042bcc2205e60902f30281798b3ebcc51f5e624faf31879798b3cbcc49e5e63ceaf31a75799038bcc99b5e648daf3226d799434bcc99a5e658caf32a65799432bcc9995e65cc2f32a61799430bcc0235c61112e30489718144b8c4a15c6210ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b88 : chunk9_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk9_b88 state8_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b88 : accumulate 1085405046 4194304 chunk9_b88 state8_b88 = state9_b88 := by
  decide +kernel

private def chunk10_b88 : List Record := records 48 0xe61998e2cccc8146663ca333244d999026ccc7936663c93330275918838c8c29c64618db231669918934c8c41a6462ccb231265918d30c8c61864644bb23245991912cc8c91564640ab232451919226c8c01e6261ceb130a75898b38c4c49c62630db13166d898a36c4c71a62634d3131869898d32c4c61962644c3131c6189922ec4c99662648b313285589843ec0c19f60614f303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b88 : chunk10_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk10_b88 state9_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b88 : accumulate 1085405046 4194304 chunk10_b88 state9_b88 = state10_b88 := by
  decide +kernel

private def chunk11_b88 : List Record := records 47 0xb3e91a88d1cb9908d24b5889640a580944a99789a3ca568974ca158a44a9d40902504891d7e46cfbb21cadc11254dc8d286e45d5b420415c9810ae4c0837260c5b830629c18112e0c307706106b731031b98716dcc2916c60c83630e5da9862cd4c5156a620a3531a45a98c22d4c11968600cb430c61a18530d0c3976861cb3431255a18c24d0c7916863c83430271998434ccc11a66620c333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b88 : chunk11_b88.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b88 : ℕ := eval% accumulate 1085405046 4194304 chunk11_b88 state10_b88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b88 : accumulate 1085405046 4194304 chunk11_b88 state10_b88 = state11_b88 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b88 :
    records 575 input88 = chunk0_b88 ++ (chunk1_b88 ++ (chunk2_b88 ++ (chunk3_b88 ++ (chunk4_b88 ++ (chunk5_b88 ++ (chunk6_b88 ++ (chunk7_b88 ++ (chunk8_b88 ++ (chunk9_b88 ++ (chunk10_b88 ++ (chunk11_b88))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid88 : (records 575 input88).all (valid 7) = true := by
  rw [partition_b88]
  simp only [List.all_append, valid0_b88, valid1_b88, valid2_b88, valid3_b88, valid4_b88, valid5_b88, valid6_b88, valid7_b88, valid8_b88, valid9_b88, valid10_b88, valid11_b88, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b88 : state11_b88 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered88 :
    accumulate 1085405046 4194304 (records 575 input88) 0 = mask 4194304 := by
  calc
    accumulate 1085405046 4194304 (records 575 input88) 0 = state11_b88 := by
      rw [partition_b88, accumulate_append, edge0_b88, accumulate_append, edge1_b88, accumulate_append, edge2_b88, accumulate_append, edge3_b88, accumulate_append, edge4_b88, accumulate_append, edge5_b88, accumulate_append, edge6_b88, accumulate_append, edge7_b88, accumulate_append, edge8_b88, accumulate_append, edge9_b88, accumulate_append, edge10_b88, edge11_b88]
    _ = mask 4194304 := lastMask_b88

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage88 (q : ℕ) (lo : 1085405046 ≤ q) (hi : q < 1089599350) :
    Reach weight (range 132) 7 q :=
  certificate 1085405046 4194304 575 input88 witnessValid88 witnessCovered88 q lo hi

private def input89 : ℕ := 0x22494b7104915301227153013e852af102856ae1189d4ae13c852ae11a9952c1388942c13085e1115ccc922c5a40833930219c9820ae4c0857261c4b830e21c18410e0c287706007b730439b98918dcc1136c60c8b630e39b1861cd8c50d6c62c63630465a98132d4c1186a600c3530e59a9872ad4c4946a6349b53184da98d22d4c7906a63483530469a18132d0c39868628bb431459a18c2ad0c51568630a3431451a18e26d0c712686388b431a45a1803accc09b66618d3330669998832ccc59866620c333165d998e2cccc79466614eb23067591823ac8c09d6461ce3230c71918538c8c41b6461cdb230a6d918c34c8c7186463cbb23245991912ac8c9946460cfb13087989803cc4c41d6261ceb130a75898b38c4c49c6262cdb131a69898d32c4c81862650bb13265d89912ec4ca156260cfb030c7981803cc0c59d60628eb03107581873ac0c49c60630db032069818f34c0c69960648c3032061818f30c0ca9760650bb032a5981932cc0ca15606010af30881798040bcc59f5e624f2f32075798f3abcc69d5e648e2f32271799038bcc91b5e640daf32a69799434bcc99a5e658caf32a65799432bcc9995e65cc2f32a61798246b8c0a35c6011ae30a89718344b8c1225c60512e31685718942b8c3a15c6190ae3188171933eb8c91f5c64cf2e3247971913cb8c81e5c65ceae32c75719738b8cb1c5c660dae32e6d719934b8c1a35a6091ad3028d698046b4c3225a61112d30689698244b4c0a25a62d0ad31285698842b4c7205a63102d3148169933eb4c91f5a644fad3267969953ab4ca1d5a660e2d3326969824ab0c0255860d22c30491618148b0c3a3586191ac30a8d618346b0c123586051ac31489618944b0c3a25861912c30a89618e42b0c6a1586310ac31685618a42b0c8205863902c31a8161963eb0ca9f58650fac3267d61963cb0ca9e58650f2c3267961983ab0cb9d58664e2c33071619a36b0cc9a5860532b3009959864aacc225566052ab31091598748acc3245661522b30891598348acc1245662d1ab3148d598946acc4235661d1ab31889598b44acc8215663d0ab31c85598d42acc9a05664902b32281599040acc7a056658fab32a7d59963caccd1d56664eab33075599b38accd1c56664e2b30c9951854ca8c2265460d32a30299518a4aa8c4a55461d2aa30c9551854aa8c5a45462922a31291518848a8c3a4546391aa31a8d518c46a8c5a3546291aa32089518f44a8c7225463512a32685519242a8c8a1546410aa32c81519540a8ca205464d02a3327d51983ea8cc9e54660f2a33875519b3aa8cd1d5466ce2a3029d49804ea4c4265261d32930c9949854ca4c2265260d32931695498a4aa4c4a55261d2a931891498b48a4c4a4526391a931a8d498c46a4c8a25264112931e89498e44a4c6a2526510a932685499242a4c8a15265d02932c81499540a4ca2052668fa93327d49983ea4cd1e52664f2933875499b3aa4c327506153a83089d41834ea0c127506053a83009d418b4ca0c526506253283109941874ca0c725506352a831895418b4aa0c7245063522831891419146a0c8235063d1a831c8d419344a0c9225064512832e85419642a0caa1506510a833081419740a0cb2050670fa83367d419a3ea0ce1e5066cf2833479418e4c9cc6a64e6313273169939914a9cc8254e63d2a731c95398d4a9cc9244e64522732091398f489cc9a34e6491a73228d3996449ccaa24e651127326893998429ccba14e66502733081399d3e9cce1f4e66cfa733a79399c3c9ccaa54c6512a63269531924a98cb244c6552263289131934898cba34c6591a632a8d31984498cda14c6690a633285319c4098cda04c678fa632e9129964894caa44a6611a53348929994494cc224a6710a533685299d4094ce204a6651a43308d219a4490cca2486750a433885219b4290cea04867112333689199f408ccf204667d0a233c85119f4088cf2044629ca0972821ca0772819ca0572811ca0372809ca0172801ca107083dc20e70835c20c7082dc20a70825c2136e849ba116e841ba0f6e839ba0d6e85db2166c855b2146c84db2126c845b2106c86daa1a6a865aa186a871a21b68869a21968861a21d668719a1b6687d921e64875921f628798a1f6087982215e8817a255c89172235c88972255a8916a235a8896a265889562245888d6226568955a245689d5226548a14a275289d4239502d18034612cd843360ecd833360acd823361cc986b2618c985b2614c988b1620c587b161cc589b0624c188b062ebd8b2f62abd8c2e62eb98b2e632b58c2d634b18dab634ad8daa634a98ea9638a5902863ea190276429991256429591a4644919abb47

private def chunk0_b89 : List Record := records 48 0x275289d4239502d18034612cd843360ecd833360acd823361cc986b2618c985b2614c988b1620c587b161cc589b0624c188b062ebd8b2f62abd8c2e62eb98b2e632b58c2d634b18dab634ad8daa634a98ea9638a5902863ea190276429991256429591a4644919abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b89 : chunk0_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk0_b89 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b89 : accumulate 1089599350 4194304 chunk0_b89 0 = state0_b89 := by
  decide +kernel

private def chunk1_b89 : List Record := records 48 0x1add0bb642cd90ab6428d909b6424d908b6420d90db5434d50cb5430d50e34436d10d34432d10c3443acd0e33436cd0fb243cc90eb243ec50f3143ec10f30442bd102f44ab9122e446b9112e44ab5122d446b5112d44cb112ac448b111ac44cad12ab448ad13aa44ca914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b89 : chunk1_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk1_b89 state0_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b89 : accumulate 1089599350 4194304 chunk1_b89 state0_b89 = state1_b89 := by
  decide +kernel

private def chunk2_b89 : List Record := records 48 0x691253328929984494ce214a66d0a533a81299c4094cca3486611a43348921994490cea1486710a433685219d4090ce224666d12333e81199e408ccfa1446790a233e81119e4088c539412e5043940ee5033940ae50239406e50139402e50039420e107b841ce106b8418e105b8414e104b8426dd0937422dd083741edd07374

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b89 : chunk2_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk2_b89 state1_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b89 : accumulate 1089599350 4194304 chunk2_b89 state1_b89 = state2_b89 := by
  decide +kernel

private def chunk3_b89 : List Record := records 48 0x169939914a9cc8254e63d2a731c95398d4a9cc9244e64522732091398f489cc9a34e6491a73228d3996449ccaa24e651127326893998429ccba14e66502733081399d3e9cce1f4e66cfa733a79399c3c9ccaa54c6512a63269531924a98cb244c6552263289131934898cba34c6591a632a8d31984498cda14c6690a633285319c4098cda04c678fa632e9129964894caa44a6611a53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b89 : chunk3_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk3_b89 state2_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b89 : accumulate 1089599350 4194304 chunk3_b89 state2_b89 = state3_b89 := by
  decide +kernel

private def chunk4_b89 : List Record := records 48 0x327d49983ea4cd1e52664f2933875499b3aa4c327506153a83089d41834ea0c127506053a83009d418b4ca0c526506253283109941874ca0c725506352a831895418b4aa0c7245063522831891419146a0c8235063d1a831c8d419344a0c9225064512832e85419642a0caa1506510a833081419740a0cb2050670fa83367d419a3ea0ce1e5066cf2833479418e4c9cc6a64e6313273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b89 : chunk4_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk4_b89 state3_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b89 : accumulate 1089599350 4194304 chunk4_b89 state3_b89 = state4_b89 := by
  decide +kernel

private def chunk5_b89 : List Record := records 48 0x2685519242a8c8a1546410aa32c81519540a8ca205464d02a3327d51983ea8cc9e54660f2a33875519b3aa8cd1d5466ce2a3029d49804ea4c4265261d32930c9949854ca4c2265260d32931695498a4aa4c4a55261d2a931891498b48a4c4a4526391a931a8d498c46a4c8a25264112931e89498e44a4c6a2526510a932685499242a4c8a15265d02932c81499540a4ca2052668fa93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b89 : chunk5_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk5_b89 state4_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b89 : accumulate 1089599350 4194304 chunk5_b89 state4_b89 = state5_b89 := by
  decide +kernel

private def chunk6_b89 : List Record := records 48 0x148d598946acc4235661d1ab31889598b44acc8215663d0ab31c85598d42acc9a05664902b32281599040acc7a056658fab32a7d59963caccd1d56664eab33075599b38accd1c56664e2b30c9951854ca8c2265460d32a30299518a4aa8c4a55461d2aa30c9551854aa8c5a45462922a31291518848a8c3a4546391aa31a8d518c46a8c5a3546291aa32089518f44a8c7225463512a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b89 : chunk6_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk6_b89 state5_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b89 : accumulate 1089599350 4194304 chunk6_b89 state5_b89 = state6_b89 := by
  decide +kernel

private def chunk7_b89 : List Record := records 48 0x491618148b0c3a3586191ac30a8d618346b0c123586051ac31489618944b0c3a25861912c30a89618e42b0c6a1586310ac31685618a42b0c8205863902c31a8161963eb0ca9f58650fac3267d61963cb0ca9e58650f2c3267961983ab0cb9d58664e2c33071619a36b0cc9a5860532b3009959864aacc225566052ab31091598748acc3245661522b30891598348acc1245662d1ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b89 : chunk7_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk7_b89 state6_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b89 : accumulate 1089599350 4194304 chunk7_b89 state6_b89 = state7_b89 := by
  decide +kernel

private def chunk8_b89 : List Record := records 48 0xa89718344b8c1225c60512e31685718942b8c3a15c6190ae3188171933eb8c91f5c64cf2e3247971913cb8c81e5c65ceae32c75719738b8cb1c5c660dae32e6d719934b8c1a35a6091ad3028d698046b4c3225a61112d30689698244b4c0a25a62d0ad31285698842b4c7205a63102d3148169933eb4c91f5a644fad3267969953ab4ca1d5a660e2d3326969824ab0c0255860d22c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b89 : chunk8_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk8_b89 state7_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b89 : accumulate 1089599350 4194304 chunk8_b89 state7_b89 = state8_b89 := by
  decide +kernel

private def chunk9_b89 : List Record := records 48 0x265d89912ec4ca156260cfb030c7981803cc0c59d60628eb03107581873ac0c49c60630db032069818f34c0c69960648c3032061818f30c0ca9760650bb032a5981932cc0ca15606010af30881798040bcc59f5e624f2f32075798f3abcc69d5e648e2f32271799038bcc91b5e640daf32a69799434bcc99a5e658caf32a65799432bcc9995e65cc2f32a61798246b8c0a35c6011ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b89 : chunk9_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk9_b89 state8_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b89 : accumulate 1089599350 4194304 chunk9_b89 state8_b89 = state9_b89 := by
  decide +kernel

private def chunk10_b89 : List Record := records 48 0x1459a18c2ad0c51568630a3431451a18e26d0c712686388b431a45a1803accc09b66618d3330669998832ccc59866620c333165d998e2cccc79466614eb23067591823ac8c09d6461ce3230c71918538c8c41b6461cdb230a6d918c34c8c7186463cbb23245991912ac8c9946460cfb13087989803cc4c41d6261ceb130a75898b38c4c49c6262cdb131a69898d32c4c81862650bb13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b89 : chunk10_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk10_b89 state9_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b89 : accumulate 1089599350 4194304 chunk10_b89 state9_b89 = state10_b89 := by
  decide +kernel

private def chunk11_b89 : List Record := records 45 0x22494b7104915301227153013e852af102856ae1189d4ae13c852ae11a9952c1388942c13085e1115ccc922c5a40833930219c9820ae4c0857261c4b830e21c18410e0c287706007b730439b98918dcc1136c60c8b630e39b1861cd8c50d6c62c63630465a98132d4c1186a600c3530e59a9872ad4c4946a6349b53184da98d22d4c7906a63483530469a18132d0c39868628bb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b89 : chunk11_b89.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b89 : ℕ := eval% accumulate 1089599350 4194304 chunk11_b89 state10_b89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b89 : accumulate 1089599350 4194304 chunk11_b89 state10_b89 = state11_b89 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b89 :
    records 573 input89 = chunk0_b89 ++ (chunk1_b89 ++ (chunk2_b89 ++ (chunk3_b89 ++ (chunk4_b89 ++ (chunk5_b89 ++ (chunk6_b89 ++ (chunk7_b89 ++ (chunk8_b89 ++ (chunk9_b89 ++ (chunk10_b89 ++ (chunk11_b89))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid89 : (records 573 input89).all (valid 7) = true := by
  rw [partition_b89]
  simp only [List.all_append, valid0_b89, valid1_b89, valid2_b89, valid3_b89, valid4_b89, valid5_b89, valid6_b89, valid7_b89, valid8_b89, valid9_b89, valid10_b89, valid11_b89, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b89 : state11_b89 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered89 :
    accumulate 1089599350 4194304 (records 573 input89) 0 = mask 4194304 := by
  calc
    accumulate 1089599350 4194304 (records 573 input89) 0 = state11_b89 := by
      rw [partition_b89, accumulate_append, edge0_b89, accumulate_append, edge1_b89, accumulate_append, edge2_b89, accumulate_append, edge3_b89, accumulate_append, edge4_b89, accumulate_append, edge5_b89, accumulate_append, edge6_b89, accumulate_append, edge7_b89, accumulate_append, edge8_b89, accumulate_append, edge9_b89, accumulate_append, edge10_b89, edge11_b89]
    _ = mask 4194304 := lastMask_b89

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage89 (q : ℕ) (lo : 1089599350 ≤ q) (hi : q < 1093793654) :
    Reach weight (range 132) 7 q :=
  certificate 1089599350 4194304 573 input89 witnessValid89 witnessCovered89 q lo hi

private def input90 : ℕ := 0x38b2e5e2293aa5822864320c5e090f3cfc88a07c4455b7216b9a9195ac4912c5c40433930411c98106e4c082726046b830c29c18812e0c3097061443831031b98026d8c48f6c6207b630c3db18b1ad8c50d6c6246b631035b18132d4c0196a620bb530e59a98b2ad4c5156a628a3531c45a98f20d4c6906a608d3430865a18830d0c31868624bb431659a18c28d0c594686349b431e49a18e24d0c6926863c8b430271998834ccc41966638bb331a5d998e2cccc81566634ab33205199803cc8c31d6460ceb231071918738c8c31c64628d3231269918d32c8c59964628cb231c61918d30c8c9176463cbb23265991823cc4c51d62624eb13107589873ac4c31d6262ce3131471898938c4c69a62640cb131e65898e32c4c89862648bb13067d81813ec0c21e60628eb03107581873ac0c61c6062ce3031a6d818c36c0c79a60644cb032661819130c0c81860658bb032a5d81942ac0c1215e6050af30085798140bcc0205e62cfaf31879798a3cbcc79d5e634eaf32471799038bcc79c5e64cdaf3246d799534bcca1a5e64cd2f32e65799632bcca995e658c2f32a61798146b8c0235c61512e31485718842b8c6a05c62d02e3148171933eb8c91f5c644fae3207d71933cb8c91e5c644f2e32e7571943ab8cb9c5c660dae33069718048b4c2235a60d1ad3048d698744b4c3225a61112d30689698c42b4c5215a63502d31881698b40b4ca1f5a64cfad3227d69933cb4c91e5a65cead32c7569953ab4cb9c5a664dad3326969834ab0c125586012ac30891618248b0c0a45860122c3108d618746b0c323586151ac3068d618246b0c5a25862912c31089618744b0c322586390ac31a85618c42b0c8205863902c32c7d61953eb0ca1f5864cfac32e7961963cb0ca9e58650f2c33075619a38b0cc9c58660e2c3346d619936b0c2265660532b3009959864aacc225566092ab30295598848acc3a45661922b30a91598348acc5a3566251ab3108d598746acc6a25663112b31689598a44acc8a1566410ab31e85598e42acc9a05664902b32281599040accc1f56658fab3307959973caccd1d56664eab33671599a38accd1b5662132a30e9951864ca8c2a65461132a30699518b4aa8c525546252aa3109551864aa8c5a45462922a31291518848a8c3a4546391aa31a8d518b46a8c8225463d12a31c89518d44a8c9a1546490aa32285519640a8ca205464d02a3327d51983ea8cd1e54664f2a33079519c3aa8cd9d5466ce2a3069d49824ea4c0a7526013a93129949884ca4c3a65261932930a99498c4aa4c5a5526292a93129549884aa4c6245262d22931491498948a4c723526351a93188d499144a4c8225263d12931c89499542a4ca215264d0a932485499740a4cb205265502932881499a3ea4cc9f52660fa93347949993ca4ce1d5261d3a830c9d41854ea0c2275060d3a83049d41814ea0c6265062d3283149941894ca0c426506392a831a95418c4aa0c7a45063922831a91418c48a0c923506451a83208d418f46a0c8a25065d0a832c85419542a0ca215066102832e81419c3ea0cd9f50668fa833879419b3ca0c7264e6353273189939914a9cc8254e63d2a731c953992489cc8a44e64122731e913994469cc9a34e6491a73228d3997449ccb224e655127328893998429ccd204e66502733081399d3e9cce1f4e674f273387939964a98caa54c6512a63269531974898cb244c6512263269131974698cb234c6551a63328931984498cda14c6690a633285319c4098cda04c678fa632e9129964894caa44a6651a53308d299a4494cca24a6750a533885299b4294cea04a6691a43328d21984690cda24866912433289219d4290ce214866d0a433a81219c448ccda2466750a333e81199e408ccfa1446790a233e81118b72829ca0972821ca0772819ca0572811ca0372809ca0172841c20f70839c20d70831c20b70829c2146e84dba126e845ba106e83dba0e6e85db2166c855b2146c84db2126c845b21b6a869aa196a861aa1c6886da21a68865a218688759a1c6686d9a1f64879921d6487d8a1e62881821f6087982215e8817a255c89172235c88972255a8916a235a8896a265889562245888d6227568995a25568a152275489952285289d4a27508e54134602d18034614cd84b3610cd83b360ccd82b361ec9873261ac98632616c98931622c5883161ec58731628c189b0624c18baf62cbd8cae630b98bae632b58c2d634b18dab634ad8daa634a98f2963aa58e29640a190276429991256429591a4644919abb47

private def chunk0_b90 : List Record := records 48 0x27508e54134602d18034614cd84b3610cd83b360ccd82b361ec9873261ac98632616c98931622c5883161ec58731628c189b0624c18baf62cbd8cae630b98bae632b58c2d634b18dab634ad8daa634a98f2963aa58e29640a190276429991256429591a4644919abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b90 : chunk0_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk0_b90 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b90 : accumulate 1093793654 4194304 chunk0_b90 0 = state0_b90 := by
  decide +kernel

private def chunk1_b90 : List Record := records 48 0x2cd90ab6428d909b6424d908b6436d50d35432d50c35438d10db4434d10cb4430d10eb3438cd0db343ec90f3243ac90fb143cc5103043ec10f30442bd102f44ab9122e446b9112e44ab5122d446b5112d44cb112ac448b111ac44ead132b44aad142a44ea9132a450a513a94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b90 : chunk1_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk1_b90 state0_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b90 : accumulate 1093793654 4194304 chunk1_b90 state0_b90 = state1_b90 := by
  decide +kernel

private def chunk2_b90 : List Record := records 48 0xea14a6710a533685299d4094cd23486651a43308d219b4490cd224866512433a85219c4290cda14867502433889199b448ccea14667d02333c81199f4288cf214467d022316e50539412e5043940ee5033940ae50239406e50139402e5083841ee1073841ae10638416e10538428dd09b7424dd08b7420dd07b741cdd0bb64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b90 : chunk2_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk2_b90 state1_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b90 : accumulate 1093793654 4194304 chunk2_b90 state1_b90 = state2_b90 := by
  decide +kernel

private def chunk3_b90 : List Record := records 48 0x1e95398e4a9cc9244e64522732091398f489cca234e64d1a73248d3991469ccba24e65912732a893994449ccc214e669027332813998409cce9f4e670fa733a79399c3c9ccb254c6552a63289531934a98cba44c6592263289131934898cba34c6591a632a8d31994498cc224c66d0a63348531994298ce204c66d02633c7d31974894cb244a6552253328d29984694cd224a6651253

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b90 : chunk3_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk3_b90 state2_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b90 : accumulate 1093793654 4194304 chunk3_b90 state2_b90 = state3_b90 := by
  decide +kernel

private def chunk4_b90 : List Record := records 48 0x2a81499440a4cd1f52664fa93307d499a3ca4cc9e52670ea930e9d41864ea0c2a7506113a83069d41824ea0c0a75063132831699418a4ca0c4a65062132831c95418d4aa0c6255063d22831c91418d48a0c624506491a83228d419046a0c7a35064512832e85419642a0caa1506510a833081419740a0ce1f5066cfa83347d419c3ca0cd9e5063932731a99398c4c9cc8a54e6412a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b90 : chunk4_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk4_b90 state3_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b90 : accumulate 1093793654 4194304 chunk4_b90 state3_b90 = state4_b90 := by
  decide +kernel

private def chunk5_b90 : List Record := records 48 0x1e89518e44a8c6a25464d0aa32485519142a8cb205465102a3268151993ea8cc1f54668f2a3327951983ca8ce1d5466ceaa3367151834ea4c127526053a93009d49894ca4c4265261d32930c9949854ca4c6255262d2a93149549894aa4c4255263122931691498a48a4c4a4526391a931a8d498c46a4c8a25264112931e89498e44a4caa1526510a932685499242a4cba0526590293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b90 : chunk5_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk5_b90 state4_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b90 : accumulate 1093793654 4194304 chunk5_b90 state4_b90 = state5_b90 := by
  decide +kernel

private def chunk6_b90 : List Record := records 48 0xc91598548acc1a45662d1ab3128d598846acc3a35663512b31889598b44acc522566450ab32085598f42acc7215664d02b32481599140acc82056660fab32c7d59983caccb9e56668eab33275599b38accd1c56668dab3109951874ca8c3265461532a3089951834ca8c5a5546292aa3129551884aa8c3255462d22a31491518948a8c4245461d22a31c8d518d46a8c5a35464112a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b90 : chunk6_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk6_b90 state5_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b90 : accumulate 1093793654 4194304 chunk6_b90 state5_b90 = state6_b90 := by
  decide +kernel

private def chunk7_b90 : List Record := records 48 0x326d699934b4c1a5586092ac30095618448b0c1245860522c30091618846b0c3a3586191ac30a8d618346b0c1235862d12c31489618844b0c3a25861912c31c85618d42b0c6215864102c31c8161963eb0ca9f58650fac3267d61973cb0cb1e58654f2c3287961983ab0cd1c58664e2c33071619a36b0cc9b5861132b3029959804cacc325566112ab3049559814aacc4245661d22b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b90 : chunk7_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk7_b90 state6_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b90 : accumulate 1093793654 4194304 chunk7_b90 state6_b90 = state7_b90 := by
  decide +kernel

private def chunk8_b90 : List Record := records 48 0x2669799732bccb195e654caf32c61799530bcc0a35c6011ae30a89718a42b8c4215c63502e31681718a40b8c99f5c648fae3227d71903eb8c99e5c648f2e3227971973ab8ca1d5c65ce2e3306d719834b8c0245a6111ad3068d698246b4c3a25a61912d30889698344b4c6215a6290ad31a81698c40b4c5a05a650fad3267d69913eb4c99e5a648f2d32e7569963ab4ca9d5a65ce2d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b90 : chunk8_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk8_b90 state7_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b90 : accumulate 1093793654 4194304 chunk8_b90 state7_b90 = state8_b90 := by
  decide +kernel

private def chunk9_b90 : List Record := records 48 0x127589883ac4c39d62618eb131671898a38c4c49c62634d3132065898f32c4c71962644c313245d89833ec0c09f60610f303147581883ac0c39d60630e3031671818d36c0c61b6063cd3032265819330c0c89860640c3032c5d81952ec0ca15606090af30285798042bcc0a05e60102f3167d798c3cbcc51e5e63ceaf31a75799238bcc81c5e63ce2f3266d799236bcca9a5e650d2f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b90 : chunk9_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk9_b90 state8_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b90 : accumulate 1093793654 4194304 chunk9_b90 state8_b90 = state9_b90 := by
  decide +kernel

private def chunk10_b90 : List Record := records 48 0x105da9872cd4c5956a628ab531451a98e22d4c7906a63483530469a18432d0c41868618c343125da18b2cd0c6146862ca3431a4da18f24d0c7126863493431e45a18138ccc41a66620cb331c5d998d2eccc71666640ab331a55999028ccc01e64618eb230675918838c8c39c64618e3231469918934c8c6996462ccb231465918e30c8c69864648bb231e5d91932cc8c11e62628eb13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b90 : chunk10_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk10_b90 state9_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b90 : accumulate 1093793654 4194304 chunk10_b90 state9_b90 = state10_b90 := by
  decide +kernel

private def chunk11_b90 : List Record := records 30 0x1c5972f1149d52c1143219062f04879e7e44503e222adb90b5cd48cad6248962e20219c98208e4c0837260413930235c18614e0c409706184b830a21c18818dcc0136c6247b63103db1861ed8c58d6c6286b631235b1881ad8c0996a600cb53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b90 : chunk11_b90.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b90 : ℕ := eval% accumulate 1093793654 4194304 chunk11_b90 state10_b90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b90 : accumulate 1093793654 4194304 chunk11_b90 state10_b90 = state11_b90 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b90 :
    records 558 input90 = chunk0_b90 ++ (chunk1_b90 ++ (chunk2_b90 ++ (chunk3_b90 ++ (chunk4_b90 ++ (chunk5_b90 ++ (chunk6_b90 ++ (chunk7_b90 ++ (chunk8_b90 ++ (chunk9_b90 ++ (chunk10_b90 ++ (chunk11_b90))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid90 : (records 558 input90).all (valid 7) = true := by
  rw [partition_b90]
  simp only [List.all_append, valid0_b90, valid1_b90, valid2_b90, valid3_b90, valid4_b90, valid5_b90, valid6_b90, valid7_b90, valid8_b90, valid9_b90, valid10_b90, valid11_b90, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b90 : state11_b90 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered90 :
    accumulate 1093793654 4194304 (records 558 input90) 0 = mask 4194304 := by
  calc
    accumulate 1093793654 4194304 (records 558 input90) 0 = state11_b90 := by
      rw [partition_b90, accumulate_append, edge0_b90, accumulate_append, edge1_b90, accumulate_append, edge2_b90, accumulate_append, edge3_b90, accumulate_append, edge4_b90, accumulate_append, edge5_b90, accumulate_append, edge6_b90, accumulate_append, edge7_b90, accumulate_append, edge8_b90, accumulate_append, edge9_b90, accumulate_append, edge10_b90, edge11_b90]
    _ = mask 4194304 := lastMask_b90

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage90 (q : ℕ) (lo : 1093793654 ≤ q) (hi : q < 1097987958) :
    Reach weight (range 132) 7 q :=
  certificate 1093793654 4194304 558 input90 witnessValid90 witnessCovered90 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1081210742≤q) (hi : q<1097987958) :
    Reach weight (range 132) 7 q := by
  by_cases t87 : q<1085405046
  · exact coverage87 q (by omega) t87
  by_cases t88 : q<1089599350
  · exact coverage88 q (by omega) t88
  by_cases t89 : q<1093793654
  · exact coverage89 q (by omega) t89
  exact coverage90 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
