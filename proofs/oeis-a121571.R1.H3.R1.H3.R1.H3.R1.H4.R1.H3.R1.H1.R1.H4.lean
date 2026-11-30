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

private def caps8 : List (List (Option ℕ)) := [[none,(some 152229585),none,none,none,none,none],[none,(some 152226699),(some 152229646),none,none,none,none],[none,(some 152222970),(some 152226818),(some 152229765),none,none,none],[none,(some 152215509),(some 152223318),(some 152227166),(some 152230113),none,none],[none,(some 152204278),(some 152216052),(some 152223861),(some 152227709),(some 152230656),none],[none,(some 152191199),(some 152205444),(some 152217218),(some 152225027),(some 152228875),(some 152231822)],[none,(some 152173814),(some 152194146),(some 152208391),(some 152220165),(some 152227974),(some 152231822)],[none,(some 152144785),(some 152177662),(some 152197994),(some 152212239),(some 152224013),(some 152231822)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 152102105),(some 152152594),(some 152185471),(some 152205803),(some 152220048),(some 152231822)],[none,(some 152056188),(some 152113879),(some 152164368),(some 152197245),(some 152217577),(some 152231822)],[none,(some 151986470),(some 152070433),(some 152128124),(some 152178613),(some 152211490),(some 152231822)],[none,(some 151900920),(some 152006802),(some 152090765),(some 152148456),(some 152198945),(some 152231822)],[none,(some 151815471),(some 151933797),(some 152039679),(some 152123642),(some 152181333),(some 152231822)],[none,(some 151703668),(some 151865960),(some 151984286),(some 152090168),(some 152174131),(some 152231822)],[none,(some 151563616),(some 151761359),(some 151923651),(some 152041977),(some 152147859),(some 152231822)],[none,(some 151386153),(some 151647579),(some 151845322),(some 152007614),(some 152125940),(some 152231822)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 151123163),(some 151492035),(some 151753461),(some 151951204),(some 152113496),(some 152231822)],[none,(some 150807904),(some 151241489),(some 151610361),(some 151871787),(some 152069530),(some 152231822)],[none,(some 150501234),(some 150970196),(some 151403781),(some 151772653),(some 152034079),(some 152231822)],[none,(some 150152812),(some 150698977),(some 151167939),(some 151601524),(some 151970396),(some 152231822)],[none,(some 149826079),(some 150414238),(some 150960403),(some 151429365),(some 151862950),(some 152231822)],[none,(some 149515587),(some 150194951),(some 150783110),(some 151329275),(some 151798237),(some 152231822)],[none,(some 148865236),(some 149949172),(some 150628536),(some 151216695),(some 151762860),(some 152231822)],[none,(some 148107115),(some 149334198),(some 150418134),(some 151097498),(some 151685657),(some 152231822)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 147185466),(some 148653280),(some 149880363),(some 150964299),(some 151643663),(some 152231822)],[none,(some 146218204),(some 147773625),(some 149241439),(some 150468522),(some 151552458),(some 152231822)],[none,(some 144843883),(some 146897568),(some 148452989),(some 149920803),(some 151147886),(some 152231822)],[none,(some 143761629),(some 145927819),(some 147981504),(some 149536925),(some 151004739),(some 152231822)],[none,(some 142457157),(some 144988712),(some 147154902),(some 149208587),(some 150764008),(some 152231822)],[none,(some 140983672),(some 143924971),(some 146456526),(some 148622716),(some 150676401),(some 152231822)],[none,(some 139298275),(some 142539093),(some 145480392),(some 148011947),(some 150178137),(some 152231822)],[none,(some 137619689),(some 141351960),(some 144592778),(some 147534077),(some 150065632),(some 152231822)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 135508272),(some 139785879),(some 143518150),(some 146758968),(some 149700267),(some 152231822)],[none,(some 133567814),(some 138039827),(some 142317434),(some 146049705),(some 149290523),(some 152231822)],[none,(some 130963849),(some 136509113),(some 140981126),(some 145258733),(some 148991004),(some 152231822)],[none,(some 128423467),(some 134204667),(some 139749931),(some 144221944),(some 148499551),(some 152231822)],[none,(some 125880161),(some 132155738),(some 137936938),(some 143482202),(some 147954215),(some 152231822)],[none,(some 123623438),(some 130157768),(some 136433345),(some 142214545),(some 147759809),(some 152231822)],[none,(some 119836620),(some 128095451),(some 134629781),(some 140905358),(some 146686558),(some 152231822)],[none,(some 115077828),(some 125381884),(some 133640715),(some 140175045),(some 146450622),(some 152231822)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 109795537),(some 120859028),(some 131163084),(some 139421915),(some 145956245),(some 152231822)],[none,(some 104612537),(some 116071114),(some 127134605),(some 137438661),(some 145697492),(some 152231822)],[none,(some 98866469),(some 111146867),(some 122605444),(some 133668935),(some 143972991),(some 152231822)],[none,(some 93530264),(some 107125300),(some 119405698),(some 130864275),(some 141927766),(some 152231822)],[none,(some 89778476),(some 103834320),(some 117429356),(some 129709754),(some 141168331),(some 152231822)],[none,(some 84303942),(some 100841967),(some 114897811),(some 128492847),(some 140773245),(some 152231822)],[none,(some 77585559),(some 95762519),(some 112300544),(some 126356388),(some 139951424),(some 152231822)],[none,(some 69931163),(some 89865957),(some 108042917),(some 124580942),(some 138636786),(some 152231822)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 61709056),(some 83526199),(some 103460993),(some 121637953),(some 138175978),(some 152231822)],[none,(some 53291648),(some 75764900),(some 97582043),(some 117516837),(some 135693797),(some 152231822)],[none,(some 45299092),(some 69829673),(some 92302925),(some 114120068),(some 134054862),(some 152231822)],[none,(some 37497554),(some 63476052),(some 88006633),(some 110479885),(some 132297028),(some 152231822)],[none,(some 30706315),(some 57432348),(some 83410846),(some 107941427),(some 130414679),(some 152231822)],[none,(some 21814913),(some 52523458),(some 79249491),(some 105227989),(some 129758570),(some 152231822)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 7276190),(some 44288165),(some 74996710),(some 101722743),(some 127701241),(some 152231822)],[none,none,(some 31806771),(some 68818746),(some 99527291),(some 126253324),(some 152231822)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 18806303),(some 57785269),(some 94797244),(some 125505789),(some 152231822)],[none,none,(some 5540982),(some 45532336),(some 84511302),(some 121523277),(some 152231822)],[none,none,none,(some 36249527),(some 76240881),(some 115219847),(some 152231822)],[none,none,none,(some 31186339),(some 73261502),(some 113252856),(some 152231822)],[none,none,none,(some 20150252),(some 70165305),(some 112240468),(some 152231822)],[none,none,none,(some 1519548),(some 60141606),(some 110156659),(some 152231822)],[none,none,none,none,(some 43594711),(some 102216769),(some 152231822)],[none,none,none,none,(some 31717425),(some 93609764),(some 152231822)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 48209881),(some 108619578)],[none,none,none,none,none,(some 46805063),(some 108619578)],[none,none,none,none,none,(some 43922066),(some 108619578)],[none,none,none,none,none,(some 41313989),(some 108619578)],[none,none,none,none,none,(some 41313989),(some 108619578)],[none,none,none,none,none,(some 41313989),(some 108619578)]]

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
private def input91 : ℕ := 0x1038f3f13071431114915ac13c9142a11a95e11448ec8ba6724754b6234a9a90a62c8902d604043b930439c1811ae0c18c7061053831025c18510e0c307706009b730041b98128d8c1936c6049b631241b18a1ed8c38f6c6187b631639b18b1ad8c58c6c62863630469a98332d4c2186a604c353125da98b2ad4c5156a620ab531851a98a28d4c5936a63c8b530669a18632d0c29968600cb430c61a18430d0c61768628bb431a51a18c26d0c71168610e3330671998238ccc09c66618db331269998834ccc31a6662ccb331465998932ccc4196661ccb331861998b30ccc71766640b3331c59998d2cccc7956663ca333067991823cc8c09e64620eb230c7591843ac8c19d64628e3230c71918538c8c41b64630d3231669918d32c8c61964640c3231a6191912ec8c91664644ab23245191833ec4c09f62614f313087989833cc4c09e62628eb131671898a38c4c71b62640d3131e69898d34c4c69962648c3132261899030c4c79862654bb13285589853ec0c19f60608fb030c7981843cc0c19e60604f303187581893ac0c69c60630e3031671818a38c0c71b60630db032269819034c0c79a60638d3031a69819132c0c7996064cc3032461819130c0ca176064cbb03285981942ac0c1a15e6090af30085798640bcc2205e60902f30281798d3ebcc61f5e628faf31c79798d3cbcc61e5e62cf2f3227579903abcc79d5e64ce2f32271799436bcc99b5e644daf32c69799534bcca1a5e64cd2f32e65799632bcca995e650caf3088d718046b8c3a25c61912e30a89718444b8c5a15c6290ae31285718e40b8c6205c62d02e3148171933eb8c91f5c650f2e3267971923cb8c89e5c65ceae32c7571953ab8ca1d5c65ce2e3306d719934b8cc1a5c60122d30a8d698446b4c1235a6011ad31089698744b4c3225a61512d30889698c42b4c5a15a6290ad31285698e40b4c6a05a650fad3267d69923eb4ca9e5a648f2d32c75699838b4c2255860d2ac3049561814ab0c2245860d22c30491618148b0c024586211ac30e8d618646b0c2a3586111ac3068d618b44b0c5225862512c31089618744b0c721586350ac31885619140b0c7a05863902c32e7d61953eb0ca1f5865cf2c32c7961953cb0ca1e58660eac33271619838b0cd1b58664dac3069959814cacc026566212ab30e9559844aacc1a55662522b31091598748acc3245661522b30891598c46acc5a3566291ab3128d598846acc7225663112b32485599142acc8215663d0ab32681599240acc8a056660fab32e7d599a3aaccc9d56668e2b3049d51814ea8c4265461d32a30c9951854ca8c2265462d2aa3149551894aa8c4255461d2aa31891518b48a8c5245462522a31c8d518d46a8c6235464512a32089518f44a8c7225463512a32885519242a8c8a15465d02a32c81519540a8ca2054668faa3327d51983ea8cd1e54664f2a33875519b3aa8c2275260d3a93049d49804ea4c526526253293109949874ca4c3265261532931895498b4aa4c525526252a931a91498c48a4c5a4526292293208d498f46a4c723526351a93188d499244a4c8a25264112931e89499642a4caa1526510a932685499740a4cb205265502932881499a3ea4cc9f5266cf293347949993ca4ce1d5266cea93109d41874ea0c2a7506113a83069d41824ea0c6265062d3283149941894ca0c7a5506392a831a95418c4aa0c8245063d22831c91418d48a0c923506451a83208d418f46a0ca225064d12832489419742a0cb21506550a833081419c3ea0cd9f50670f2833679418f4c9cc7264e6353273189939924a9cc8a54e6412a731e953993489cc9244e64522732091398f489ccaa34e6511a73268d3992469ccba24e65912732a893994449ccc214e669027332813998409cce9f4e670fa733a7939964a98caa54c6512a63269531974898cb244c6552263289131984698cba34c6591a63328931984498ce214c66d0a633485319d4098ce204c66d02633c7d31984894cba44a6592253328d29984694cd224a66512533a85299c4294cda14a6750253348d21994690cc234866d1243348921994490cea1486710a433c81219d4090cea24667112333689199e428ccea14667d02333c81199f4288cf214462dca0a72825ca087281dca0672815ca047280dca0272805ca1170841c20f70839c20d70831c20b70829c2156e851ba136e849ba116e841ba0f6e85db2166c855b2146c84db2126c845b21c6a86daa1a6a865aa186a871a21b68869a219688799a1d668719a1b6687d921e64875921f628798a206087d821e608897a215e8817a255c89172235c88972255a8916a235a8996225588916227568995a25568a15227548a14a275289d4239506d18134602d18034614cd84b3610cd83b360ccd883261ec9873261ac98632616c98931622c5883161ec58a30626c1893062ebd8b2f632b98c2e62eb98cad630b58d2c636ad8d2b636a98f2963aa58e29640a190a76409d90a6646959125646919abb47

private def chunk0_b91 : List Record := records 48 0x275289d4239506d18134602d18034614cd84b3610cd83b360ccd883261ec9873261ac98632616c98931622c5883161ec58a30626c1893062ebd8b2f632b98c2e62eb98cad630b58d2c636ad8d2b636a98f2963aa58e29640a190a76409d90a6646959125646919abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b91 : chunk0_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk0_b91 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b91 : accumulate 1097987958 4194304 chunk0_b91 0 = state0_b91 := by
  decide +kernel

private def chunk1_b91 : List Record := records 48 0x1edd0bb642cd90ab6428d909b6424d908b6438d50db5434d50cb5430d50e34436d10d34432d10f3343acd0e33436cd0fb243cc90eb243ec50f31440c10fb043cc1112f442bd102f44ab9122e446b9112e44ab5122d446b5132c44ab1122c44ead132b44aad142a44ea914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b91 : chunk1_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk1_b91 state0_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b91 : accumulate 1097987958 4194304 chunk1_b91 state0_b91 = state1_b91 := by
  decide +kernel

private def chunk2_b91 : List Record := records 48 0x750a533885299b4294cea04a6691a43328d21984690cda24866912433289219d4290ce214867902433a81219d448cce224666d12333c85199d428ccfa04667902333e85119e4288c5b9414e504b9410e503b940ce502b9408e501b9404e500b9422e1083841ee1073841ae10638416e1053842add0a37426dd0937422dd08374

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b91 : chunk2_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk2_b91 state1_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b91 : accumulate 1097987958 4194304 chunk2_b91 state1_b91 = state2_b91 := by
  decide +kernel

private def chunk3_b91 : List Record := records 48 0x1e953993489cc9244e64522732091398f489ccaa34e6511a73268d3992469ccba24e65912732a893994449ccc214e669027332813998409cce9f4e670fa733a7939964a98caa54c6512a63269531974898cb244c6552263289131984698cba34c6591a63328931984498ce214c66d0a633485319d4098ce204c66d02633c7d31984894cba44a6592253328d29984694cd224a6651253

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b91 : chunk3_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk3_b91 state2_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b91 : accumulate 1097987958 4194304 chunk3_b91 state2_b91 = state3_b91 := by
  decide +kernel

private def chunk4_b91 : List Record := records 48 0x2881499a3ea4cc9f5266cf293347949993ca4ce1d5266cea93109d41874ea0c2a7506113a83069d41824ea0c6265062d3283149941894ca0c7a5506392a831a95418c4aa0c8245063d22831c91418d48a0c923506451a83208d418f46a0ca225064d12832489419742a0cb21506550a833081419c3ea0cd9f50670f2833679418f4c9cc7264e6353273189939924a9cc8a54e6412a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b91 : chunk4_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk4_b91 state3_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b91 : accumulate 1097987958 4194304 chunk4_b91 state3_b91 = state4_b91 := by
  decide +kernel

private def chunk5_b91 : List Record := records 48 0x2885519242a8c8a15465d02a32c81519540a8ca2054668faa3327d51983ea8cd1e54664f2a33875519b3aa8c2275260d3a93049d49804ea4c526526253293109949874ca4c3265261532931895498b4aa4c525526252a931a91498c48a4c5a4526292293208d498f46a4c723526351a93188d499244a4c8a25264112931e89499642a4caa1526510a932685499740a4cb20526550293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b91 : chunk5_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk5_b91 state4_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b91 : accumulate 1097987958 4194304 chunk5_b91 state4_b91 = state5_b91 := by
  decide +kernel

private def chunk6_b91 : List Record := records 48 0x1091598748acc3245661522b30891598c46acc5a3566291ab3128d598846acc7225663112b32485599142acc8215663d0ab32681599240acc8a056660fab32e7d599a3aaccc9d56668e2b3049d51814ea8c4265461d32a30c9951854ca8c2265462d2aa3149551894aa8c4255461d2aa31891518b48a8c5245462522a31c8d518d46a8c6235464512a32089518f44a8c7225463512a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b91 : chunk6_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk6_b91 state5_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b91 : accumulate 1097987958 4194304 chunk6_b91 state5_b91 = state6_b91 := by
  decide +kernel

private def chunk7_b91 : List Record := records 48 0x2c75699838b4c2255860d2ac3049561814ab0c2245860d22c30491618148b0c024586211ac30e8d618646b0c2a3586111ac3068d618b44b0c5225862512c31089618744b0c721586350ac31885619140b0c7a05863902c32e7d61953eb0ca1f5865cf2c32c7961953cb0ca1e58660eac33271619838b0cd1b58664dac3069959814cacc026566212ab30e9559844aacc1a55662522b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b91 : chunk7_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk7_b91 state6_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b91 : accumulate 1097987958 4194304 chunk7_b91 state6_b91 = state7_b91 := by
  decide +kernel

private def chunk8_b91 : List Record := records 48 0x88d718046b8c3a25c61912e30a89718444b8c5a15c6290ae31285718e40b8c6205c62d02e3148171933eb8c91f5c650f2e3267971923cb8c89e5c65ceae32c7571953ab8ca1d5c65ce2e3306d719934b8cc1a5c60122d30a8d698446b4c1235a6011ad31089698744b4c3225a61512d30889698c42b4c5a15a6290ad31285698e40b4c6a05a650fad3267d69923eb4ca9e5a648f2d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b91 : chunk8_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk8_b91 state7_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b91 : accumulate 1097987958 4194304 chunk8_b91 state7_b91 = state8_b91 := by
  decide +kernel

private def chunk9_b91 : List Record := records 48 0x1671818a38c0c71b60630db032269819034c0c79a60638d3031a69819132c0c7996064cc3032461819130c0ca176064cbb03285981942ac0c1a15e6090af30085798640bcc2205e60902f30281798d3ebcc61f5e628faf31c79798d3cbcc61e5e62cf2f3227579903abcc79d5e64ce2f32271799436bcc99b5e644daf32c69799534bcca1a5e64cd2f32e65799632bcca995e650caf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b91 : chunk9_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk9_b91 state8_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b91 : accumulate 1097987958 4194304 chunk9_b91 state8_b91 = state9_b91 := by
  decide +kernel

private def chunk10_b91 : List Record := records 48 0xc7591843ac8c19d64628e3230c71918538c8c41b64630d3231669918d32c8c61964640c3231a6191912ec8c91664644ab23245191833ec4c09f62614f313087989833cc4c09e62628eb131671898a38c4c71b62640d3131e69898d34c4c69962648c3132261899030c4c79862654bb13285589853ec0c19f60608fb030c7981843cc0c19e60604f303187581893ac0c69c60630e303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b91 : chunk10_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk10_b91 state9_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b91 : accumulate 1097987958 4194304 chunk10_b91 state9_b91 = state10_b91 := by
  decide +kernel

private def chunk11_b91 : List Record := records 48 0x469a98332d4c2186a604c353125da98b2ad4c5156a620ab531851a98a28d4c5936a63c8b530669a18632d0c29968600cb430c61a18430d0c61768628bb431a51a18c26d0c71168610e3330671998238ccc09c66618db331269998834ccc31a6662ccb331465998932ccc4196661ccb331861998b30ccc71766640b3331c59998d2cccc7956663ca333067991823cc8c09e64620eb23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b91 : chunk11_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk11_b91 state10_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b91 : accumulate 1097987958 4194304 chunk11_b91 state10_b91 = state11_b91 := by
  decide +kernel

private def chunk12_b91 : List Record := records 32 0x1038f3f13071431114915ac13c9142a11a95e11448ec8ba6724754b6234a9a90a62c8902d604043b930439c1811ae0c18c7061053831025c18510e0c307706009b730041b98128d8c1936c6049b631241b18a1ed8c38f6c6187b631639b18b1ad8c58c6c6286363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b91 : chunk12_b91.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b91 : ℕ := eval% accumulate 1097987958 4194304 chunk12_b91 state11_b91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b91 : accumulate 1097987958 4194304 chunk12_b91 state11_b91 = state12_b91 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b91 :
    records 608 input91 = chunk0_b91 ++ (chunk1_b91 ++ (chunk2_b91 ++ (chunk3_b91 ++ (chunk4_b91 ++ (chunk5_b91 ++ (chunk6_b91 ++ (chunk7_b91 ++ (chunk8_b91 ++ (chunk9_b91 ++ (chunk10_b91 ++ (chunk11_b91 ++ (chunk12_b91)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid91 : (records 608 input91).all (valid 7) = true := by
  rw [partition_b91]
  simp only [List.all_append, valid0_b91, valid1_b91, valid2_b91, valid3_b91, valid4_b91, valid5_b91, valid6_b91, valid7_b91, valid8_b91, valid9_b91, valid10_b91, valid11_b91, valid12_b91, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b91 : state12_b91 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered91 :
    accumulate 1097987958 4194304 (records 608 input91) 0 = mask 4194304 := by
  calc
    accumulate 1097987958 4194304 (records 608 input91) 0 = state12_b91 := by
      rw [partition_b91, accumulate_append, edge0_b91, accumulate_append, edge1_b91, accumulate_append, edge2_b91, accumulate_append, edge3_b91, accumulate_append, edge4_b91, accumulate_append, edge5_b91, accumulate_append, edge6_b91, accumulate_append, edge7_b91, accumulate_append, edge8_b91, accumulate_append, edge9_b91, accumulate_append, edge10_b91, accumulate_append, edge11_b91, edge12_b91]
    _ = mask 4194304 := lastMask_b91

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage91 (q : ℕ) (lo : 1097987958 ≤ q) (hi : q < 1102182262) :
    Reach weight (range 132) 7 q :=
  certificate 1097987958 4194304 608 input91 witnessValid91 witnessCovered91 q lo hi

private def input92 : ℕ := 0xc8d432106696b110a816301367942f120994ad1144e110b3500899f7c43923d22489e90b4ef08d9f7845923b23289d91c40ec90a470461536216b9a91d5ec081077260c33930219c9811ce0c00e7060c6b831229c18710e0c1926e6108b730841b9811edcc48d6e6245b730059b18228d8c1936c6089b63024db18620d8c50f6c6187b631435b18b18d8c09a6a620c3530e61a98430d4c1986a604c353125da98c2ad4c5956a630a3531651a98a28d4c6136a6348b531e41a98136d0c29a6860cd3430469a18632d0c29868630bb431a51a18b28d0c8136860ceb330275998638ccc29c6660ce3330271998336ccc49a66620d3331665998a32ccc61866640bb331c59998d2cccc89566640ab332251999028ccc8936660cf323047991813cc8c01e64620eb230c7591853ac8c21d64628e3230e71918a36c8c71a64634d3231869918b34c8c71964634cb231865919130c8c81864638c323225991942ac8c99564618fb13067d89863cc4c21e62608f313167589893ac4c41d6262ce3131471898e36c4c69b62640d3131e69898d34c4c89962644c3132061898f30c4cb1762654bb13285589883ec0c39f60618fb03047d81883cc0c39e60618f303087981833cc0c61d6062ceb031275818e38c0c69c60630e3032269819034c0c79a60644cb031e65819430c0cb1760654bb032a59818442bcc1a15e6090af30085798640bcc2205e60902f30281798b3ebcc71e5e630f2f3247579913abcc79d5e648e2f32271799436bccb9a5e658d2f32a69799434bccb995e658caf32a65798048b8c2235c60d1ae3028d718046b8c3a25c61912e30a89718444b8c1a25c6310ae31685718a42b8c4a15c63902e31a81718c40b8c5a05c64cfae3247d71943cb8c99e5c648f2e32c75719738b8cc9b5c660dae3326971804ab4c1a45a60922d30291698546b4c2235a60d1ad3048d698146b4c0235a62512d31089698744b4c3225a61512d31a85698b42b4c5215a63d02d31c81698d40b4ca1f5a64cfad32a7969943cb4c99e5a65cead33271699838b4cc9b5a660dad3326969804cb0c2255860d2ac3049561814ab0c0255861522c30891618248b0c0245861d1ac30a8d618446b0c5a25862912c31289618844b0c3a2586390ac31885619240b0c8a05864102c31e81618e40b0cb9f58658fac32a7d61943eb0cb9e58658f2c3287961993ab0cc1d58668e2c33271619a36b0c2a65661132b3069959824cacc0a65660132b3129559884aacc3a5566192ab30895598a48acc4a45662122b30e91598648acc2a4566311ab3168d598a46acc4a35663912b31a89598c44acc921566450ab32085598f42acca205664d02b32481599140accc1f56660f2b3347559993aaccd9c5660d3aa3049d51814ea8c0275462532a30e9951864ca8c2a65461132a31895518b4aa8c525546252aa31095518c48a8c5a45462922a31291518d46a8c6235464512a32089518f44a8c722546550aa32885519342a8c9215465d02a32c81519540a8ca2054668faa3327d519a3ca8cc9e54670eaa3367551844ea4c1a7526093a93029d49804ea4c5a6526293293129949884ca4c3a65261932931895498b4aa4c525526252a931c91498d48a4c6245262d2293208d498e46a4c6a35264912932289499044a4c7a2526590a932a85499442a4c9a15265d02932c81499540a4cd1f52664fa933679499a3ca4cc9e52670ea93129d41884ea0c3a7506193a830a9d41844ea0c6265062d3283149941904aa0c7a5506392a831a95419048a0c7a45063922831a91419346a0c923506451a83208d418f46a0caa25065112832689419742a0cb21506550a833081419c3ea0cd9f50674f2833879419b3ca0c8264e63d32731c9939924a9cc8a54e6412a731e953993489cc9244e64522732091398f489ccb234e6551a73288d3993469ccba24e65912732a893994449ccca14e6610a7334813999409cce9f4e674f2732e9531964a98caa54c6512a632e9131964898caa44c6512263308d31974698cd224c66512633089319c4298cda14c6690a633a81319c4098cda04c678fa63309129974894cd234a6651a53308d299b4494cd224a66512533a85299c4294cea04a6691a43328d21984690ce224866d12433489219d4290ce214867d02433c81219d448cce224666d12333e85199e428ccfa04667902333e85119e4288c639416e50539412e5043940ee5033940ae50239406e50938422e1083841ee1073841ae10638416e10b3742add0a37426dd0937422dd083741edd0bb642cd90ab6428d909b6424d90e35436d50d35432d50c3543ad10e34436d10d34432d10f3343acd0e33436cd0fb243cc9103143ec50f31440c10fb0444bd10af440bd12ae448b911ae444b9132d44ab5122d446b5132c44ab1122c44ead132b450a913aa450a513a9406d18134602d18034616cd8533612cd843360ecd8333622c9883261ec9873261ac98632624c588b1620c58a30626c18930630bd8baf632b98c2e62eb98cad636b18d2c636ad8d2b638a98daa63ea58f2963aa590286429d90276449990a6646959125646919abb47

private def chunk0_b92 : List Record := records 48 0x13a9406d18134602d18034616cd8533612cd843360ecd8333622c9883261ec9873261ac98632624c588b1620c58a30626c18930630bd8baf632b98c2e62eb98cad636b18d2c636ad8d2b638a98daa63ea58f2963aa590286429d90276449990a6646959125646919abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b92 : chunk0_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk0_b92 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b92 : accumulate 1102182262 4194304 chunk0_b92 0 = state0_b92 := by
  decide +kernel

private def chunk1_b92 : List Record := records 48 0x20dd07b742ed90b3642ad90a36426d90936438d50db5434d50cb5430d50eb4438d10db4434d10cb443ccd0eb3438cd0db343ec90f32440c50fb143cc5103043ec1112f442bd102f44ab9122e446b9112e44cb512ad448b511ad44cb112ac448b113ab44cad142a44ea914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b92 : chunk1_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk1_b92 state0_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b92 : accumulate 1102182262 4194304 chunk1_b92 state0_b92 = state1_b92 := by
  decide +kernel

private def chunk2_b92 : List Record := records 48 0x348929994494cea14a6710a533a81299a4690cca3486611a433889219b4490cd22486750a433885219f4090cf204867512333889199b448ccfa1466790a333e81199e408ccfa1446790a2318e505b9414e504b9410e503b940ce502b9408e501b9424e108b8420e107b841ce106b8418e105b842cdd0ab7428dd09b7424dd08b74

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b92 : chunk2_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk2_b92 state1_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b92 : accumulate 1102182262 4194304 chunk2_b92 state1_b92 = state2_b92 := by
  decide +kernel

private def chunk3_b92 : List Record := records 48 0x229539904a9cc7a54e64d227324913991489cc8244e63d22732c8d3995469cca234e64d1a732e893996449ccaa24e651127332853998429ccd204e66502733a7d399d3c9ccba54c6592a632a9531944a98cba44c65922632a9131944898cc234c65d1a63348931994498cc224c6710a633685319a4298cea04c67102633681319e3e98cc244a65d2253348d29994694cc234a66d1253

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b92 : chunk3_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk3_b92 state2_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b92 : accumulate 1102182262 4194304 chunk3_b92 state2_b92 = state3_b92 := by
  decide +kernel

private def chunk4_b92 : List Record := records 48 0x2685499740a4cb20526550293347d49993ea4cd9e52668f2933279499c3aa4c4a7506213a830e9d41864ea0c2a7506113a831899418b4ca0c526506412a831e95418e4aa0c6a55064122831e91418e48a0c6a45064d1a83248d419146a0c8235063d1a832a89419444a0c9a25065d0a832c85419542a0cc2050670fa83367d419d3ca0ce1e5066cf2832099398f4c9cc7264e6492a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b92 : chunk4_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk4_b92 state3_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b92 : accumulate 1102182262 4194304 chunk4_b92 state3_b92 = state4_b92 := by
  decide +kernel

private def chunk5_b92 : List Record := records 48 0x188d519144a8c8225463d12a31c89519542a8ca215464d0aa32485519740a8cb205465502a32881519a3ea8cc9f54668f2a33279519c3aa8cd9d546113a93069d49824ea4c0a7526013a931699498a4ca4c4a65262132930e9949864ca4c6255262d2a93149549894aa4c7245263522931891498b48a4c823526391a931a8d499244a4c8a25264112931e89499642a4caa1526510a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b92 : chunk5_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk5_b92 state4_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b92 : accumulate 1102182262 4194304 chunk5_b92 state4_b92 = state5_b92 := by
  decide +kernel

private def chunk6_b92 : List Record := records 48 0xe9559864aacc2255662922b31291598848acc3a45661922b30a91598c46acc5a3566291ab3128d598e44acc6a25663112b32485599142acc8215663d0ab32881599340acc9205664502b3307d59983caccd1d56664eab3367159834ea8c127546053aa3009d51894ca8c3a65461932a30a9951844ca8c6255462d2aa3149551894aa8c4255463122a31691518a48a8c4a4546351aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b92 : chunk6_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk6_b92 state5_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b92 : accumulate 1102182262 4194304 chunk6_b92 state5_b92 = state6_b92 := by
  decide +kernel

private def chunk7_b92 : List Record := records 48 0x326d699836b4cc9a5a60132c3089561834ab0c125586052ac30095618548b0c2245860922c30091618746b0c2a3586111ac31689618a44b0c4a25862112c30e89618e42b0c6215864902c32281619040b0c7a05863902c32e7d61963eb0ca9f58650fac32e7961963cb0ca1e58664eac33075619a38b0cc9c58668dac30a9959844cacc1a65660932b3029959804cacc4a5566212ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b92 : chunk7_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk7_b92 state6_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b92 : accumulate 1102182262 4194304 chunk7_b92 state6_b92 = state7_b92 := by
  decide +kernel

private def chunk8_b92 : List Record := records 48 0x689718c42b8c5a15c6290ae31285718e40b8c6a05c63102e3168171933eb8c91f5c650f2e3267971923cb8cb1d5c65ce2e3326d719836b8cc9a5c6012ad30691698248b4c0a45a6151ad3088d698346b4c1235a6051ad3008d698944b4c4225a61d12d30c89698544b4c6a15a62d0ad31485698f40b4c7205a63502d3287d69933eb4ca9e5a650f2d3267969973ab4cc9c5a660e2d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b92 : chunk8_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk8_b92 state7_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b92 : accumulate 1102182262 4194304 chunk8_b92 state7_b92 = state8_b92 := by
  decide +kernel

private def chunk9_b92 : List Record := records 48 0x1875818b3ac0c49d60638e3031a71818c38c0c89a60640d3031e69819132c0c79960650c3032c5d81952ec0ca96606110af30685798242bcc0215e61902f30881798240bcc0a05e62cfaf31c79798c3cbcc91d5e644eaf31e75799238bcc89c5e650daf32e69799634bcca9a5e650d2f32e65799632bcca995e60122e3088d718346b8c0a35c6011ae30e89718644b8c2a25c61112e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b92 : chunk9_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk9_b92 state8_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b92 : accumulate 1102182262 4194304 chunk9_b92 state8_b92 = state9_b92 := by
  decide +kernel

private def chunk10_b92 : List Record := records 48 0x875918a38c8c39c64628db231c69918d34c8c61a6462cd3231c65918d32c8c61964644c3232061918e30c8c89664650ab23265591863ec4c19f62618f313087989823cc4c59d62624eb131075898b38c4c51c62638db131a6d899034c4c79a62634d3132265899130c4c8186263cc3132c5d89952ec4ca1562620fb030e7d81863ec0c11f60620f3030e7981863cc0c21e6060cf303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b92 : chunk10_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk10_b92 state9_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b92 : accumulate 1102182262 4194304 chunk10_b92 state9_b92 = state10_b92 := by
  decide +kernel

private def chunk11_b92 : List Record := records 48 0x661a98130d4c4976a630ab531655a98c28d4c5946a628a353184da98d22d4c7906a604db430a69a18334d0c11a68618cb430a61a18c2ed0c6946862ca343204da1833accc09d66618e3330a71998338ccc09c6660cdb331269998834ccc59966628cb33186199902eccc71666634b333225599902accc89466640a333224d99833cc8c11e64604f323007991883ac8c31d64614eb23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b92 : chunk11_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk11_b92 state10_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b92 : accumulate 1102182262 4194304 chunk11_b92 state10_b92 = state11_b92 := by
  decide +kernel

private def chunk12_b92 : List Record := records 47 0x32350c8419a5ac442a058c04d9e50bc482652b445138442cd402267df10e48f489227a42d3bc2367de11648ec8ca27647103b24291c11854d885ae6a4757b02041dc9830ce4c0867260473830039c1831ae0c48a7061c43830649b98422dcc2106e6047b731235b98916dcc0166c608a363064db18226d8c0936c6188363143db1861ed8c50d6c62c63630269a98830d4c3986a610c353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b92 : chunk12_b92.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b92 : ℕ := eval% accumulate 1102182262 4194304 chunk12_b92 state11_b92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b92 : accumulate 1102182262 4194304 chunk12_b92 state11_b92 = state12_b92 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b92 :
    records 623 input92 = chunk0_b92 ++ (chunk1_b92 ++ (chunk2_b92 ++ (chunk3_b92 ++ (chunk4_b92 ++ (chunk5_b92 ++ (chunk6_b92 ++ (chunk7_b92 ++ (chunk8_b92 ++ (chunk9_b92 ++ (chunk10_b92 ++ (chunk11_b92 ++ (chunk12_b92)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid92 : (records 623 input92).all (valid 7) = true := by
  rw [partition_b92]
  simp only [List.all_append, valid0_b92, valid1_b92, valid2_b92, valid3_b92, valid4_b92, valid5_b92, valid6_b92, valid7_b92, valid8_b92, valid9_b92, valid10_b92, valid11_b92, valid12_b92, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b92 : state12_b92 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered92 :
    accumulate 1102182262 4194304 (records 623 input92) 0 = mask 4194304 := by
  calc
    accumulate 1102182262 4194304 (records 623 input92) 0 = state12_b92 := by
      rw [partition_b92, accumulate_append, edge0_b92, accumulate_append, edge1_b92, accumulate_append, edge2_b92, accumulate_append, edge3_b92, accumulate_append, edge4_b92, accumulate_append, edge5_b92, accumulate_append, edge6_b92, accumulate_append, edge7_b92, accumulate_append, edge8_b92, accumulate_append, edge9_b92, accumulate_append, edge10_b92, accumulate_append, edge11_b92, edge12_b92]
    _ = mask 4194304 := lastMask_b92

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage92 (q : ℕ) (lo : 1102182262 ≤ q) (hi : q < 1106376566) :
    Reach weight (range 132) 7 q :=
  certificate 1102182262 4194304 623 input92 witnessValid92 witnessCovered92 q lo hi

private def input93 : ℕ := 0x118b1b88a1cadb88342a9909332a9888e34b9788d40b1788644ad789c3ca578943cad709246a9689a3ea9609a44e890a5704296b7220c199165acc8631644004b930219c9831ae0c20a706089b731239b9881cdcc0966c6149b630a45b18b1ed8c50f6c60cd3530269a98132d4c0196a61cc3530861a9892ed4c5946a6309b530071a18236d0c01b68614d3430669a18532d0c0996861cc3430c61a18e2cd0c61668634ab431c51a18c28d0c893686409b431e4da18e26d0c81268604eb330a71998338ccc31b66624d3331069998a32ccc5186663cb3331c5999912accc91466644a333205199833ec8c11f64604fb23007d91833cc8c11e64624eb230a75918b38c8c59b64628db231669918d32c8c8186463cc323245d91952cc8c9166461cfb130c7d89853ec4c19f62608fb13027d89843cc4c51d62638e3131a71898d36c4c61b62644d3131e69899132c4c81962648c313226189942ac4c41f6061cfb030c7d81833ec0c41e60618f3031875818a3ac0c69c60640db031c6d819134c0c81a6063cd3032465819032c0c79960650c303266181962ec0ca17606110af30685798042bcc3205e60902f31c7d798d3ebcc61f5e64ceaf3247579913abcc79d5e650e2f32671799238bcc89c5e658daf32a6d799336bcc91b5e65cd2f32a69799434bccb995e654caf30095718048b8c2a35c6111ae3048d718146b8c0235c62512e31089718644b8c2a25c6310ae31685718a42b8c4a15c63502e3188171943eb8c99f5c648fae3287971933cb8cb9d5c658eae32a75719838b8cc9b5c660dae3326971824ab4c0255a61122d30691698248b4c0a45a60122d30e8d698646b4c2a35a6111ad3048d698a44b4c4225a61912d31a85698c42b4c5a15a6290ad32081698e40b4c6a05a658fad32a7d69943eb4c99f5a65cf2d32c7969953cb4ca1e5a64cf2d3307569973ab4cc9c5a664dad3306d69804cb0c2a5586112ac3069561824ab0c0a5586012ac30c91618548b0c2245860d22c30491618148b0c4a3586211ac30e8d618646b0c2a35863112c31489618944b0c422586410ac31e85618e42b0c6a15864902c31e8161963eb0ca9f58650fac32e7961963cb0cc9d58660eac33471619938b0c3265661532b3089959824cacc0a6566252ab3109559874aacc3255662922b31291598848acc3a45661922b3188d598b46acc5235663912b31a89598c44acc9a1566490ab32285599042acc7a15665102b32681599240accc1f56664f2b33079599b3aaccd1d5666ce2b3089d51834ea8c127546053aa3009d518a4ca8c4a65462132a30e9951864ca8c2a6546312aa31695518a4aa8c4a55463522a31891518b48a8c524546411aa31e8d518e46a8c6a35464912a32289519044a8c7a2546590aa32a85519442a8c9a15465d02a32c81519540a8ca2054668faa3327d519b3ca8cd1e54664f2a33875519b3aa8c028526153a93069d49824ea4c0a7526013a931699498a4ca4c4a65262132930e9949864ca4c725526352a931895498b4aa4c5255263922931a91498c48a4c5a4526451a93208d498f46a4c723526351a932689499244a4c8a25264112931e89499742a4cb21526550a932885499740a4cb20526550293367d499a3ea4cc9f5266cf2933479499c3aa4c4a7506213a830e9d41864ea0c2a7506113a831c99418d4ca0c6265062d3283149941904aa0c7a5506392a831a95419148a0c8245063d22831c91418d48a0c9a3506491a83228d419046a0cb225065512832889419344a0cc215065d0a832c85419940a0cc2050674fa83387d419b3ea0ce9e50670f283367941904c9cc7a64e63932731a9939934a9cc9254e6452a732095398f4a9cc9a44e649227322913996469ccaa34e6511a73268d3997449ccb224e655127332853998429ccda04e66902733281399d3e9cce9e4e65d2a632c9531954a98ca254c65d22632c9131954898ca244c6611a63348931994498cc224c6710a633685319d4098ce204c678fa633091299a4694cca34a6611a533689299a4494cea14a6710a533c81299d4094cd23486651a433889219b4490cd22486750a433e81219e4090cea24667112333e85199e428ccfa04667902333e85119e4288c639416e50539412e5043940ee5033940ae50239424e108b8420e107b841ce106b8418e10b3742add0a37426dd0937422dd083741edd0bb642cd90ab6428d909b6438d50db5434d50cb543ad10e34436d10d34432d10fb343ccd0eb3438cd0fb243cc9103143ec50f31440c1112f442bd102f44ab9122e446b9132d44ab5122d446b5132c44ab1122c44ead132b450a913aa450a513a9408d181b4604d180b4600d18633616cd8533612cd843360ecd88b2620c987b261cc986b2626c58931622c58a30626c18930632bd8c2f62ebd8cae630b98cad636b18d2c636ad8e2a636a98fa963ca58ea9642a190286429d9126642999225646959125646919abb47

private def chunk0_b93 : List Record := records 48 0x13a9408d181b4604d180b4600d18633616cd8533612cd843360ecd88b2620c987b261cc986b2626c58931622c58a30626c18930632bd8c2f62ebd8cae630b98cad636b18d2c636ad8e2a636a98fa963ca58ea9642a190286429d9126642999225646959125646919abb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b93 : chunk0_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk0_b93 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b93 : accumulate 1106376566 4194304 chunk0_b93 0 = state0_b93 := by
  decide +kernel

private def chunk1_b93 : List Record := records 48 0x28dd09b7424dd08b7420dd07b742ed90b3642ad90a36426d90e35436d50d35432d50eb4438d10db4434d10cb443ecd0f3343acd0e3343ec90f32440c50fb143cc51030444bd10af440bd12ae448b911ae44cb512ad448b511ad44cb112ac448b113ab44cad142a44ea914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b93 : chunk1_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk1_b93 state0_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b93 : accumulate 1106376566 4194304 chunk1_b93 state0_b93 = state1_b93 := by
  decide +kernel

private def chunk2_b93 : List Record := records 48 0xda14c67502633881319e3e98cc244a6691a53328d29984694cda24a66912533a85299c4294cf204a6750253348d21994690ce224866d12433489219d4290cfa04867902433a89199c448ccfa1466790a333e81199e408ccfa1446790a2318e505b9414e504b9410e503b940ce502b9408e50938422e1083841ee1073841ae1063842cdd0ab74

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b93 : chunk2_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk2_b93 state1_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b93 : accumulate 1106376566 4194304 chunk2_b93 state1_b93 = state2_b93 := by
  decide +kernel

private def chunk3_b93 : List Record := records 48 0x2c85419940a0cc2050674fa83387d419b3ea0ce9e50670f283367941904c9cc7a64e63932731a9939934a9cc9254e6452a732095398f4a9cc9a44e649227322913996469ccaa34e6511a73268d3997449ccb224e655127332853998429ccda04e66902733281399d3e9cce9e4e65d2a632c9531954a98ca254c65d22632c9131954898ca244c6611a63348931994498cc224c6710a63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b93 : chunk3_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk3_b93 state2_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b93 : accumulate 1106376566 4194304 chunk3_b93 state2_b93 = state3_b93 := by
  decide +kernel

private def chunk4_b93 : List Record := records 48 0x2689499244a4c8a25264112931e89499742a4cb21526550a932885499740a4cb20526550293367d499a3ea4cc9f5266cf2933479499c3aa4c4a7506213a830e9d41864ea0c2a7506113a831c99418d4ca0c6265062d3283149941904aa0c7a5506392a831a95419148a0c8245063d22831c91418d48a0c9a3506491a83228d419046a0cb225065512832889419344a0cc215065d0a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b93 : chunk4_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk4_b93 state3_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b93 : accumulate 1106376566 4194304 chunk4_b93 state3_b93 = state4_b93 := by
  decide +kernel

private def chunk5_b93 : List Record := records 48 0x1e8d518e46a8c6a35464912a32289519044a8c7a2546590aa32a85519442a8c9a15465d02a32c81519540a8ca2054668faa3327d519b3ca8cd1e54664f2a33875519b3aa8c028526153a93069d49824ea4c0a7526013a931699498a4ca4c4a65262132930e9949864ca4c725526352a931895498b4aa4c5255263922931a91498c48a4c5a4526451a93208d498f46a4c723526351a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b93 : chunk5_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk5_b93 state4_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b93 : accumulate 1106376566 4194304 chunk5_b93 state4_b93 = state5_b93 := by
  decide +kernel

private def chunk6_b93 : List Record := records 48 0x109559874aacc3255662922b31291598848acc3a45661922b3188d598b46acc5235663912b31a89598c44acc9a1566490ab32285599042acc7a15665102b32681599240accc1f56664f2b33079599b3aaccd1d5666ce2b3089d51834ea8c127546053aa3009d518a4ca8c4a65462132a30e9951864ca8c2a6546312aa31695518a4aa8c4a55463522a31891518b48a8c524546411aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b93 : chunk6_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk6_b93 state5_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b93 : accumulate 1106376566 4194304 chunk6_b93 state5_b93 = state6_b93 := by
  decide +kernel

private def chunk7_b93 : List Record := records 48 0x307569973ab4cc9c5a664dad3306d69804cb0c2a5586112ac3069561824ab0c0a5586012ac30c91618548b0c2245860d22c30491618148b0c4a3586211ac30e8d618646b0c2a35863112c31489618944b0c422586410ac31e85618e42b0c6a15864902c31e8161963eb0ca9f58650fac32e7961963cb0cc9d58660eac33471619938b0c3265661532b3089959824cacc0a6566252ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b93 : chunk7_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk7_b93 state6_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b93 : accumulate 1106376566 4194304 chunk7_b93 state6_b93 = state7_b93 := by
  decide +kernel

private def chunk8_b93 : List Record := records 48 0x1685718a42b8c4a15c63502e3188171943eb8c99f5c648fae3287971933cb8cb9d5c658eae32a75719838b8cc9b5c660dae3326971824ab4c0255a61122d30691698248b4c0a45a60122d30e8d698646b4c2a35a6111ad3048d698a44b4c4225a61912d31a85698c42b4c5a15a6290ad32081698e40b4c6a05a658fad32a7d69943eb4c99f5a65cf2d32c7969953cb4ca1e5a64cf2d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b93 : chunk8_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk8_b93 state7_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b93 : accumulate 1106376566 4194304 chunk8_b93 state7_b93 = state8_b93 := by
  decide +kernel

private def chunk9_b93 : List Record := records 48 0x1c6d819134c0c81a6063cd3032465819032c0c79960650c303266181962ec0ca17606110af30685798042bcc3205e60902f31c7d798d3ebcc61f5e64ceaf3247579913abcc79d5e650e2f32671799238bcc89c5e658daf32a6d799336bcc91b5e65cd2f32a69799434bccb995e654caf30095718048b8c2a35c6111ae3048d718146b8c0235c62512e31089718644b8c2a25c6310ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b93 : chunk9_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk9_b93 state8_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b93 : accumulate 1106376566 4194304 chunk9_b93 state8_b93 = state9_b93 := by
  decide +kernel

private def chunk10_b93 : List Record := records 48 0x205199833ec8c11f64604fb23007d91833cc8c11e64624eb230a75918b38c8c59b64628db231669918d32c8c8186463cc323245d91952cc8c9166461cfb130c7d89853ec4c19f62608fb13027d89843cc4c51d62638e3131a71898d36c4c61b62644d3131e69899132c4c81962648c313226189942ac4c41f6061cfb030c7d81833ec0c41e60618f3031875818a3ac0c69c60640db03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b93 : chunk10_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk10_b93 state9_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b93 : accumulate 1106376566 4194304 chunk10_b93 state9_b93 = state10_b93 := by
  decide +kernel

private def chunk11_b93 : List Record := records 48 0x1239b9881cdcc0966c6149b630a45b18b1ed8c50f6c60cd3530269a98132d4c0196a61cc3530861a9892ed4c5946a6309b530071a18236d0c01b68614d3430669a18532d0c0996861cc3430c61a18e2cd0c61668634ab431c51a18c28d0c893686409b431e4da18e26d0c81268604eb330a71998338ccc31b66624d3331069998a32ccc5186663cb3331c5999912accc91466644a333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b93 : chunk11_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk11_b93 state10_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b93 : accumulate 1106376566 4194304 chunk11_b93 state10_b93 = state11_b93 := by
  decide +kernel

private def chunk12_b93 : List Record := records 22 0x118b1b88a1cadb88342a9909332a9888e34b9788d40b1788644ad789c3ca578943cad709246a9689a3ea9609a44e890a5704296b7220c199165acc8631644004b930219c9831ae0c20a706089b73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b93 : chunk12_b93.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b93 : ℕ := eval% accumulate 1106376566 4194304 chunk12_b93 state11_b93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b93 : accumulate 1106376566 4194304 chunk12_b93 state11_b93 = state12_b93 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b93 :
    records 598 input93 = chunk0_b93 ++ (chunk1_b93 ++ (chunk2_b93 ++ (chunk3_b93 ++ (chunk4_b93 ++ (chunk5_b93 ++ (chunk6_b93 ++ (chunk7_b93 ++ (chunk8_b93 ++ (chunk9_b93 ++ (chunk10_b93 ++ (chunk11_b93 ++ (chunk12_b93)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid93 : (records 598 input93).all (valid 7) = true := by
  rw [partition_b93]
  simp only [List.all_append, valid0_b93, valid1_b93, valid2_b93, valid3_b93, valid4_b93, valid5_b93, valid6_b93, valid7_b93, valid8_b93, valid9_b93, valid10_b93, valid11_b93, valid12_b93, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b93 : state12_b93 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered93 :
    accumulate 1106376566 4194304 (records 598 input93) 0 = mask 4194304 := by
  calc
    accumulate 1106376566 4194304 (records 598 input93) 0 = state12_b93 := by
      rw [partition_b93, accumulate_append, edge0_b93, accumulate_append, edge1_b93, accumulate_append, edge2_b93, accumulate_append, edge3_b93, accumulate_append, edge4_b93, accumulate_append, edge5_b93, accumulate_append, edge6_b93, accumulate_append, edge7_b93, accumulate_append, edge8_b93, accumulate_append, edge9_b93, accumulate_append, edge10_b93, accumulate_append, edge11_b93, edge12_b93]
    _ = mask 4194304 := lastMask_b93

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage93 (q : ℕ) (lo : 1106376566 ≤ q) (hi : q < 1110570870) :
    Reach weight (range 132) 7 q :=
  certificate 1106376566 4194304 598 input93 witnessValid93 witnessCovered93 q lo hi

private def input94 : ℕ := 0x7309dc8813c9db88e2ea9a09030a998802abd908a38ad908f24b9889534a988902cbd808d4ea5789342ad70944ca168964ea5608a370489a57845153722eb9912254c481077260c33930839c18514e0c0936e60c93730845b9841edcc38d6e60cb3630051b18426d8c4926c61893631045b18b1ed8c50f6c61c7b631839b18b1cd8c58d6c604db530669a98632d4c1996a608cb530265a98930d4c2986a610c3531a55a98d26d4c8126a63893532045a98f22d4c09c68614cb430865a18332d0c4186861cc343185da18e2cd0c69668630b3431c55a19126d0c89268610eb33067599823accc09d66618e3330671998936ccc59a66624d3331069998b32ccc61866634bb33245999912cccc91566644ab332055998f2accc99466644a333244d99823ec8c09f64600fb230a7991843cc8c41d6461ceb230c7591853ac8c59c64620e3231c69918c34c8c79964634cb232261918f30c8ca1764648bb23285591873ec4c29f6260cfb130e7989853cc4c21e62630eb13167589893ac4c71c62634e3131871898e36c4c61b62644d3132069898f34c4c71a62648cb132461899130c4ca9762650bb132a5989873ec0c31f60628f303127981863cc0c71d60634eb031875818b3ac0c51d6063ce3031a71818d36c0c89a60640d3031e69819332c0c91960644cb032a61819430c0ca97606150af30885798242bcc0a15e6010af31081798640bcc2205e634faf3187d798e3cbcc99d5e644eaf32075799438bccb1b5e654daf3266d799734bcca1a5e65ccaf32c6579804ab8c1a45c60922e30291718048b8c3235c6151ae3088d718246b8c0a35c6011ae31289718644b8c2a25c6350ae31885718a42b8c6a05c63102e32a7d71933eb8cb1e5c654f2e3287971933cb8cc1d5c664e2e33071719a36b8cc9b5c660dae3326971834ab4c0a55a6012ad30891698348b4c1245a60122d3108d698746b4c3235a6151ad3088d698346b4c1235a62d12d31289698844b4c3225a6390ad31a85698c42b4c8205a63902d31a8169973eb4cb1f5a654fad3287d69933eb4cb9e5a658f2d32a7969943cb4cc1d5a668e2d33271699936b4c026586192ac30a9561844ab0c1a5586052ac30095618748b0c3245861522c30691618248b0c0a4586291ac3128d618846b0c3a3586191ac31889618b44b0c5225862512c32085618f42b0c721586350ac32481619140b0c8205863d02c32e7d61963eb0ca9f5865cf2c32c79619a3ab0cc9d58660eac33671619a38b0cc9c586013ab30e9959864cacc2a65661132b3069959814cacc525566252ab3109559874aacc3255662d22b31491598948acc4245661d22b3188d598b46acc5235664112b31e89598e44acc6a25664d0ab32485599142acc8215665902b32a81599440acc9a056664fab3307d59993caccc1e56670eab33675599a3aaccd9c5660142a30a9d51844ea8c1a7546093aa3029d51804ea8c5a65462932a3129951874ca8c326546312aa31695518a4aa8c7245463522a31891518b48a8c8235463d1aa31c8d518d46a8c9a25464912a32289519044a8c7a2546590aa32a85519442a8c9a15465d02a32c81519540a8cd1f54664faa33679519a3ca8cc9e54670eaa304a1498150a4c028526193a930a9d49844ea4c1a7526093a93029d49804ea4c5a6526293293129949884ca4c3a6526392a931a95498c4aa4c5a55263922931a91498c48a4c8a3526411a931e8d498e46a4c9a25264912932289499742a4cb21526550a932885499840a4cba0526590293367d499a3ea4ce1e5266cf2933479498a4ea0c4a7506213a830e9d41864ea0c2a75063932831a99418c4ca0c5a6506452a832095418f4aa0c725506352a832491419148a0c8245063d2283268d419246a0c8a35065d12832c89419544a0ca225064d12833085419742a0cd205066502833081419d3ea0cd9f50674f283387941914c9cc8264e63d32731c99398d4c9cc9a54e6492a73229539904a9cca244e64d227324913991489ccba34e6591a732a8d3994469ccba24e65912732a89399a429ccca14e6610a733681399a409ccca04e678fa733a7d39974a98cb254c6552a63289531974898cb244c6552263308d319a4498cca24c6710a633685319d4098ce204c66522533091299a4694cca34a67112533689299a4494cea14a67d02533c81299b4690cd23486651a433889219b4490cea14867d02433c81219d448cce224667d0a333c85199f408ccfa144631ca0b72829ca0972821ca0772819ca057284dc21270845c2107083dc20e70835c20c7085dba166e855ba146e84dba126e845ba106e861b2176c859b2156c851b2136c875aa1c6a86daa1a6a865aa1d68871a21b68869a21f668799a1d668719a1f6487992206287d8a216088182225e8857a265c89572245c88d72265a8956a245a88d6a265889562245889d5a26568a15227548a14a2752815a30468c0da30268c05a30068c319b0b66c299b0966c219b0766c45931064c3d930e64c35931362c498b1162c55831460c4d831260c657b185ec5d7b195cc61731a5ac6d631a58c715b1b56c71531b54c7d4b1e52c754b2150c8143214ec8933214cc912b234ac892b2348cd9dabb47

private def chunk0_b94 : List Record := records 48 0x268c05a30068c319b0b66c299b0966c219b0766c45931064c3d930e64c35931362c498b1162c55831460c4d831260c657b185ec5d7b195cc61731a5ac6d631a58c715b1b56c71531b54c7d4b1e52c754b2150c8143214ec8933214cc912b234ac892b2348cd9dabb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b94 : chunk0_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk0_b94 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b94 : accumulate 1110570870 4194304 chunk0_b94 0 = state0_b94 := by
  decide +kernel

private def chunk1_b94 : List Record := records 48 0x20dd0c3642ed90b3642ad90a36426d90eb5438d50db5434d50cb543ad10e34436d10d3443ecd0f3343acd0e3343ec90f32440c50fb1442c11030444bd10af44cb912ae448b911ae44cb512ad448b511ad44cb112ac448b113ab44cad142a44ea9142944ea502b4608d181b46

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b94 : chunk1_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk1_b94 state0_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b94 : accumulate 1110570870 4194304 chunk1_b94 state0_b94 = state1_b94 := by
  decide +kernel

private def chunk2_b94 : List Record := records 48 0x1c4098cca44a6612253348d29994694ce224a66d12533489299d4294cfa04a6790253368d219a4690cca34867112433689219d4290cfa04867902433a89199c448ccfa1466790a333e81199f4288c639416e50539412e5043940ee5033940ae509b8424e108b8420e107b841ce106b8418e10bb742cdd0ab7428dd09b7424dd08b74

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b94 : chunk2_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk2_b94 state1_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b94 : accumulate 1110570870 4194304 chunk2_b94 state1_b94 = state2_b94 := by
  decide +kernel

private def chunk3_b94 : List Record := records 48 0x3481419940a0cc2050674fa83367d419d3ca0ce1e5064532732099398f4c9cc7264e6353273269539924a9cc8a54e6412a7328913993489cc9244e64522732e8d3996469ccaa34e6511a732e893996449ccaa24e6690a7332853998429ccda04e66902733281399e3e9cce9f4e65d2a632c9531954a98ca254c65d22632c9131954898cc234c66912633289319c4298cda14c6750263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b94 : chunk3_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk3_b94 state2_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b94 : accumulate 1110570870 4194304 chunk3_b94 state2_b94 = state3_b94 := by
  decide +kernel

private def chunk4_b94 : List Record := records 48 0x228d499046a4c7a3526391a932689499244a4c8a25265d0a932c85499542a4ca215266102932e81499640a4cd9f52668fa933879499b3ca4cd1e526293a83129d41884ea0c3a7506193a830a9d418e4ca0c6a6506313283169941914aa0c8255063d2a831c95418d4aa0c9245064522832091418f48a0c9a3506491a83228d419744a0cb225065512832889419344a0cc215065d0a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b94 : chunk4_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk4_b94 state3_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b94 : accumulate 1110570870 4194304 chunk4_b94 state3_b94 = state4_b94 := by
  decide +kernel

private def chunk5_b94 : List Record := records 48 0x1c91518d48a8c6245462d22a3208d518f46a8c723546351aa32689519244a8c8a25464112a31e89519642a8caa1546510aa32685519740a8cb205465502a3347d51993ea8cd9e54668f2a33279519c3aa8c12852605429300a149864ea4c2a7526113a93069d49824ea4c0a7526013a931699498a4ca4c4a65262132930e99498e4aa4c6a5526312a931695498e48a4c6a4526312293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b94 : chunk5_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk5_b94 state4_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b94 : accumulate 1110570870 4194304 chunk5_b94 state4_b94 = state5_b94 := by
  decide +kernel

private def chunk6_b94 : List Record := records 48 0x149559894aacc4255661d2ab30c95598b48acc5245662522b31091598748acc6235662d1ab3148d599044acc7a25663912b31a89599342acc921566450ab32085599640accaa05665102b3268159993eaccc1f56664f2b33079599c3aaccd9d56668eab33671598050a8c2a7546113aa3069d51824ea8c0a7546013aa31699518a4ca8c4a65461d32a30c99518c4aa8c5a5546292aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b94 : chunk6_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk6_b94 state5_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b94 : accumulate 1110570870 4194304 chunk6_b94 state5_b94 = state6_b94 := by
  decide +kernel

private def chunk7_b94 : List Record := records 48 0x9961864ab0c2a5586112ac3069561814ab0c0255861d22c30c91618548b0c1a45860922c30291618a46b0c4a3586211ac30e8d618646b0c6225862d12c31489618944b0c8215863d0ac31c85618d42b0c9205864502c32081618f40b0cb9f58658fac32a7d61973cb0cb1e58668eac3327561983ab0cd9c58668e2c3327161804eacc3a65661932b30a9959844cacc1a65660532b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b94 : chunk7_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk7_b94 state6_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b94 : accumulate 1110570870 4194304 chunk7_b94 state6_b94 = state7_b94 := by
  decide +kernel

private def chunk8_b94 : List Record := records 48 0x2c7971953cb8ca1e5c64cf2e33075719938b8cc1c5c668dae3326d719836b8cc9a5c60d2ad3029569804ab4c2245a60d22d30491698048b4c4235a61d1ad30c8d698546b4c2235a60d1ad3048d698b44b4c4a25a62112d30c89698e42b4c6a15a6310ad32081698e40b4c6a05a65cfad32c7d69953eb4ca1f5a64cfad32e7969963cb4ca9e5a650f2d33075699a38b4cc9c5a664dad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b94 : chunk8_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk8_b94 state7_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b94 : accumulate 1110570870 4194304 chunk8_b94 state7_b94 = state8_b94 := by
  decide +kernel

private def chunk9_b94 : List Record := records 48 0x2465819132c0ca9860650c3032a5d818542bcc2215e6090af30285798042bcc4205e61902f30881798d3ebcc61f5e638f2f3267579913abcc81d5e650e2f32c6d799536bcc99b5e65cd2f32869799732bccb195e6012ae30691718248b8c0a45c60122e30c8d718546b8c2235c6091ae3028d718046b8c4a25c61912e30a89718d42b8c6215c6290ae31a81718c40b8ca9f5c64cfae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b94 : chunk9_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk9_b94 state8_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b94 : accumulate 1110570870 4194304 chunk9_b94 state8_b94 = state9_b94 := by
  decide +kernel

private def chunk10_b94 : List Record := records 48 0x1e65918d32c8c8986463cc323285d91922ec8ca156461cfb130a7d89833ec4c39e62614f3130879898c3ac4c59d62624eb131c71898d38c4c61c62638db13186d899134c4c81a6263cd3131c69899232c4c91862644c3132a5d89942ec4ca966261cfb030c7d818a3cc0c49e60618f3031c75818d3ac0c61d6062ceb031475818f38c0c69c60634db032269819034c0c79a6064ccb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b94 : chunk10_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk10_b94 state9_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b94 : accumulate 1110570870 4194304 chunk10_b94 state9_b94 = state10_b94 := by
  decide +kernel

private def chunk11_b94 : List Record := records 48 0x271a18532d0c2196860ccb431061a18730d0c61768638b3431a59a18c2cd0c715686449b432249a1843accc19d66608eb330275998638ccc19c66624db331669998934ccc41a6662ccb331861998d2eccc91666644b333245599912accc8156663cab332651999128ccc91366608fb23027d91803ec8c29e64610f323107591873ac8c31d64614eb231671918838c8c71a64630d323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b94 : chunk11_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk11_b94 state10_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b94 : accumulate 1110570870 4194304 chunk11_b94 state10_b94 = state11_b94 := by
  decide +kernel

private def chunk12_b94 : List Record := records 48 0x3c92e62254d2a62240b2f602353a95e24d0ab5c2513285a2593a958228dc122695e11454dc8bae644895312041dc9830ce4c20e706145383024db98324dcc2116e6107b730e35b9832cd8c0146c6109b631249b18624d8c4116c62c7b63143db1871ed8c60e6c62c73631635b18136d4c19a6a618cb530665a98232d4c0996a624c3530a61a98430d4c6956a6349b532049a98e24d4c8116a63c8b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b94 : chunk12_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk12_b94 state11_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b94 : accumulate 1110570870 4194304 chunk12_b94 state11_b94 = state12_b94 := by
  decide +kernel

private def chunk13_b94 : List Record := records 6 0xe613b9102793b711c5d53412061533100557b2114715b21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b94 : chunk13_b94.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b94 : ℕ := eval% accumulate 1110570870 4194304 chunk13_b94 state12_b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b94 : accumulate 1110570870 4194304 chunk13_b94 state12_b94 = state13_b94 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b94 :
    records 630 input94 = chunk0_b94 ++ (chunk1_b94 ++ (chunk2_b94 ++ (chunk3_b94 ++ (chunk4_b94 ++ (chunk5_b94 ++ (chunk6_b94 ++ (chunk7_b94 ++ (chunk8_b94 ++ (chunk9_b94 ++ (chunk10_b94 ++ (chunk11_b94 ++ (chunk12_b94 ++ (chunk13_b94))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid94 : (records 630 input94).all (valid 7) = true := by
  rw [partition_b94]
  simp only [List.all_append, valid0_b94, valid1_b94, valid2_b94, valid3_b94, valid4_b94, valid5_b94, valid6_b94, valid7_b94, valid8_b94, valid9_b94, valid10_b94, valid11_b94, valid12_b94, valid13_b94, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b94 : state13_b94 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered94 :
    accumulate 1110570870 4194304 (records 630 input94) 0 = mask 4194304 := by
  calc
    accumulate 1110570870 4194304 (records 630 input94) 0 = state13_b94 := by
      rw [partition_b94, accumulate_append, edge0_b94, accumulate_append, edge1_b94, accumulate_append, edge2_b94, accumulate_append, edge3_b94, accumulate_append, edge4_b94, accumulate_append, edge5_b94, accumulate_append, edge6_b94, accumulate_append, edge7_b94, accumulate_append, edge8_b94, accumulate_append, edge9_b94, accumulate_append, edge10_b94, accumulate_append, edge11_b94, accumulate_append, edge12_b94, edge13_b94]
    _ = mask 4194304 := lastMask_b94

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage94 (q : ℕ) (lo : 1110570870 ≤ q) (hi : q < 1114765174) :
    Reach weight (range 132) 7 q :=
  certificate 1110570870 4194304 630 input94 witnessValid94 witnessCovered94 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1097987958≤q) (hi : q<1114765174) :
    Reach weight (range 132) 7 q := by
  by_cases t91 : q<1102182262
  · exact coverage91 q (by omega) t91
  by_cases t92 : q<1106376566
  · exact coverage92 q (by omega) t92
  by_cases t93 : q<1110570870
  · exact coverage93 q (by omega) t93
  exact coverage94 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
