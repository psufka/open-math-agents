import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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

private def caps8 : List (List (Option ℕ)) := [[none,(some 135444516),none,none,none,none,none],[none,(some 135441630),(some 135444577),none,none,none,none],[none,(some 135437901),(some 135441749),(some 135444696),none,none,none],[none,(some 135430440),(some 135438249),(some 135442097),(some 135445044),none,none],[none,(some 135419209),(some 135430983),(some 135438792),(some 135442640),(some 135445587),none],[none,(some 135406130),(some 135420375),(some 135432149),(some 135439958),(some 135443806),(some 135446753)],[none,(some 135388745),(some 135409077),(some 135423322),(some 135435096),(some 135442905),(some 135446753)],[none,(some 135359716),(some 135392593),(some 135412925),(some 135427170),(some 135438944),(some 135446753)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 135317036),(some 135367525),(some 135400402),(some 135420734),(some 135434979),(some 135446753)],[none,(some 135271119),(some 135328810),(some 135379299),(some 135412176),(some 135432508),(some 135446753)],[none,(some 135201401),(some 135285364),(some 135343055),(some 135393544),(some 135426421),(some 135446753)],[none,(some 135115851),(some 135221733),(some 135305696),(some 135363387),(some 135413876),(some 135446753)],[none,(some 135030402),(some 135148728),(some 135254610),(some 135338573),(some 135396264),(some 135446753)],[none,(some 134918599),(some 135080891),(some 135199217),(some 135305099),(some 135389062),(some 135446753)],[none,(some 134778547),(some 134976290),(some 135138582),(some 135256908),(some 135362790),(some 135446753)],[none,(some 134601084),(some 134862510),(some 135060253),(some 135222545),(some 135340871),(some 135446753)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 134338094),(some 134706966),(some 134968392),(some 135166135),(some 135328427),(some 135446753)],[none,(some 134022835),(some 134456420),(some 134825292),(some 135086718),(some 135284461),(some 135446753)],[none,(some 133716165),(some 134185127),(some 134618712),(some 134987584),(some 135249010),(some 135446753)],[none,(some 133367743),(some 133913908),(some 134382870),(some 134816455),(some 135185327),(some 135446753)],[none,(some 133041010),(some 133629169),(some 134175334),(some 134644296),(some 135077881),(some 135446753)],[none,(some 132730518),(some 133409882),(some 133998041),(some 134544206),(some 135013168),(some 135446753)],[none,(some 132080167),(some 133164103),(some 133843467),(some 134431626),(some 134977791),(some 135446753)],[none,(some 131322046),(some 132549129),(some 133633065),(some 134312429),(some 134900588),(some 135446753)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 130400397),(some 131868211),(some 133095294),(some 134179230),(some 134858594),(some 135446753)],[none,(some 129433135),(some 130988556),(some 132456370),(some 133683453),(some 134767389),(some 135446753)],[none,(some 128058814),(some 130112499),(some 131667920),(some 133135734),(some 134362817),(some 135446753)],[none,(some 126976560),(some 129142750),(some 131196435),(some 132751856),(some 134219670),(some 135446753)],[none,(some 125672088),(some 128203643),(some 130369833),(some 132423518),(some 133978939),(some 135446753)],[none,(some 124198603),(some 127139902),(some 129671457),(some 131837647),(some 133891332),(some 135446753)],[none,(some 122513206),(some 125754024),(some 128695323),(some 131226878),(some 133393068),(some 135446753)],[none,(some 120834620),(some 124566891),(some 127807709),(some 130749008),(some 133280563),(some 135446753)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 118723203),(some 123000810),(some 126733081),(some 129973899),(some 132915198),(some 135446753)],[none,(some 116782745),(some 121254758),(some 125532365),(some 129264636),(some 132505454),(some 135446753)],[none,(some 114178780),(some 119724044),(some 124196057),(some 128473664),(some 132205935),(some 135446753)],[none,(some 111638398),(some 117419598),(some 122964862),(some 127436875),(some 131714482),(some 135446753)],[none,(some 109095092),(some 115370669),(some 121151869),(some 126697133),(some 131169146),(some 135446753)],[none,(some 106838369),(some 113372699),(some 119648276),(some 125429476),(some 130974740),(some 135446753)],[none,(some 103051551),(some 111310382),(some 117844712),(some 124120289),(some 129901489),(some 135446753)],[none,(some 98292759),(some 108596815),(some 116855646),(some 123389976),(some 129665553),(some 135446753)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 93010468),(some 104073959),(some 114378015),(some 122636846),(some 129171176),(some 135446753)],[none,(some 87827468),(some 99286045),(some 110349536),(some 120653592),(some 128912423),(some 135446753)],[none,(some 82081400),(some 94361798),(some 105820375),(some 116883866),(some 127187922),(some 135446753)],[none,(some 76745195),(some 90340231),(some 102620629),(some 114079206),(some 125142697),(some 135446753)],[none,(some 72993407),(some 87049251),(some 100644287),(some 112924685),(some 124383262),(some 135446753)],[none,(some 67518873),(some 84056898),(some 98112742),(some 111707778),(some 123988176),(some 135446753)],[none,(some 60800490),(some 78977450),(some 95515475),(some 109571319),(some 123166355),(some 135446753)],[none,(some 53146094),(some 73080888),(some 91257848),(some 107795873),(some 121851717),(some 135446753)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 44923987),(some 66741130),(some 86675924),(some 104852884),(some 121390909),(some 135446753)],[none,(some 36506579),(some 58979831),(some 80796974),(some 100731768),(some 118908728),(some 135446753)],[none,(some 28514023),(some 53044604),(some 75517856),(some 97334999),(some 117269793),(some 135446753)],[none,(some 20712485),(some 46690983),(some 71221564),(some 93694816),(some 115511959),(some 135446753)],[none,(some 13921246),(some 40647279),(some 66625777),(some 91156358),(some 113629610),(some 135446753)],[none,(some 5029844),(some 35738389),(some 62464422),(some 88442920),(some 112973501),(some 135446753)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 27503096),(some 58211641),(some 84937674),(some 110916172),(some 135446753)],[none,none,(some 15021702),(some 52033677),(some 82742222),(some 109468255),(some 135446753)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 2021234),(some 41000200),(some 78012175),(some 108720720),(some 135446753)],[none,none,none,(some 28747267),(some 67726233),(some 104738208),(some 135446753)],[none,none,none,(some 19464458),(some 59455812),(some 98434778),(some 135446753)],[none,none,none,(some 14762674),(some 56476433),(some 96467787),(some 135446753)],[none,none,none,(some 11666477),(some 53741640),(some 95455399),(some 135446753)],[none,none,none,(some 1642778),(some 51657831),(some 93732994),(some 135446753)],[none,none,none,none,(some 43717941),(some 93732994),(some 135446753)],[none,none,none,none,(some 31834717),(some 93732994),(some 135446753)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 4833933),(some 66648448),(some 127058145)],[none,none,none,none,(some 546118),(some 65243630),(some 127058145)],[none,none,none,none,none,(some 62360633),(some 127058145)],[none,none,none,none,none,(some 57848511),(some 127058145)],[none,none,none,none,none,(some 51470117),(some 127058145)],[none,none,none,none,none,(some 41259656),(some 127058145)]]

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
private def input123 : ℕ := 0x3975ce043a254e046195adc462550d8479362d444a358d04c1c58cc4ea150cc41235ec844a35ac84e2058c04c2656c04f2454b844aa56b4512552b451a550b045198844134023882010954f890247a48d439226c5c11e5ad88d3268485834246b5a1245ec8818c7660463b3081dd9861ee8c28f746107ba31039d1851ce8c48d746146ba30461c9822ee4c41672610b3931055c9862ae4c39472618a393164dc98a26e4c68e72610db83006dc18532e0c5987061cc3831c59c18f28e0c7937064493830475b9803adcc31c6e624db73106db98636dcc59a6e620d3731465b98e30dcc6986e644bb732059b9932adcc9156e648a3732251b9823ed8c21e6c60cf3630279b1863ad8c29d6c62ce3631471b18a36d8c49b6c63ccb631c65b19030d8ca176c64cbb632a59b1942cd8c1a16a6010b530481a98c3cd4c91d6a640eb532671a99238d4c89c6a640e353286da99236d4c89b6a65cd3532a69a99434d4cb996a654cb532865a99730d4c2216860d0b430085a18840d0c3a06861503430681a18e3ed0c69f6862cfb431c79a1923ad0c89d68650e3432671a19436d0cb1a68650d3432e65a18544ccc2226660d13330489998144ccc4a16661d0b330c85998542ccc5a0666250333247d99913eccc79f6664cf3332e7599953accc99d66658e3332a71999438cccc1b6665cdb332c6d999934cccc1a66660cb33049591814ac8c0256460d23230491918048c8c3a3646191b23048d918146c8c5226462513231089918744c8c322646390b231a85918c42c8c7a06463903231a8191963ec8ca9f64650fb23267d91963cc8ca1e6464cf323307591973ac8cc9c64660e323326d91814cc4c026626152b13089589834ac4c125626052b130095898748c4c3246261123130491898148c4c4236261d1b130c8d898c44c4c5a26262913132085898e42c4c6a16264903132281899040c4c7a06265cf3132c79899a3ac4cc1d62668e313327189844cc0c0a66060133030e9581864ac0c2256060d2b03049581814ac0c4246061d23030a91818448c0c523606251b03108d818746c0c6a26063113031689818a44c0c8a1606410b032681819140c0c82060660fb03307981973cc0cd1d60664eb033471818050bcc2a75e6113af3069d79824ebcc0a75e6013af31699798a4cbcc4a65e62132f31a95798c4abcc5a55e6292af31c91798d48bcc6245e6451af3208d798f46bcc7235e6351af32689799144bcc8225e63d12f32e85799542bcca215e65d02f32c81799540bccd9f5e668faf3327d799c3cbccd9e5e668f2f33875798056b8c32a5c61552e308a9718354b8c12a5c60552e30ea5718652b8c2a95c6114ae306a5718252b8c0a95c62d42e314a1718950b8c4285c61d42e30ca1718c4eb8c5a75c6293ae3249971914cb8c8265c63d32e3269571924ab8c8a55c65122e32691719248b8cba35c6591ae32a8d719844b8cba25c6690ae33285719c40b8cda05c66902e33c7d718356b4c12b5a6055ad300ad698754b4c32a5a61552d308a9698354b4c12a5a60552d312a5698852b4c3a95a6194ad308a5698352b4c6285a62d42d314a1698950b4c4285a6393ad31a9d698c4eb4c5a75a64d32d3249969914cb4c8265a63d32d32a9569944ab4c9a55a6492ad32c91699548b4ca245a64d22d32e8d699646b4caa35a66112d33685699a42b4cca15a67102d33681699e3eb4c32b586155ac308ad618356b0c12b586055ac300ad618a54b0c4aa5862152c30ea9618654b0c2aa5862d4ac314a5618952b0c4295861d4ac31ca1618d50b0c6285862d42c314a161904eb0c7a7586393ac31a9d61944cb0c9a65864932c3229961974ab0cb25586552ac32895619748b0cb245865522c32891619846b0cd225866512c33089619c42b0cda15867502c33881619e3eb0c62a5662d52b314a9598e52acc6a9566314ab316a5598a52acc8a85664142b31ea1598e50acc6a85664d3ab3249d59914eacc8275665d32b32c9959954cacca26566612ab32e95599848accd23566651ab33889599b44accd22566750ab33e81599e40acc8a9546414aa31ea5518e52a8c6a95464d42a324a1519150a8c828546593aa32a9d51944ea8c9a75466132a3349551994aa8cc255466922a33291519c46a8cda35467512a33889519f42a8cf215467d02a33c81519450a4c9a852649429322a149974ea4cb27526553a93289d49994ca4cc26526692a933295499b48a4cd245266522933a8d499c46a4cda35267512933e85499e42a4cfa0526613a832e9d419b4ca0cd265066532833895419b4aa0cea45067122833691419d46a0cfa25067912833a99399c4c9ccda64e6752a733a91399f469ccf234e67d12734085399f4a98cf254c67d22633c9131a14498d0224c6851a53408d29a14494d0a3486811a43428921867883dda0e76835da0c7682dda0a76825da1674855d2147484dd21274845d2107483dd21a72865ca187285dca1d70871c21b70869c21f6e879ba1d6e87db21e6c889aa216a881aa2268885a220688919a23668899a266489592246488d9226628958a246289d82266089582295e8a17a275e8ad722a5c8a5722c5a8ad6a2a5a8ad62066cc15b3046cc0db3026cc05b30e6ac35ab0c6ac2dab0a6ac25ab1268c45a31068c5d9b1666c559b1964c61931a62c6d831a60c797b1d5ec717b1f5cc79731d5cc816b1f5ac85632256c855b2254c85532552c914b2352c9d432650ce1dbbb67

private def chunk0_b123 : List Record := records 48 0x2c5a8ad6a2a5a8ad62066cc15b3046cc0db3026cc05b30e6ac35ab0c6ac2dab0a6ac25ab1268c45a31068c5d9b1666c559b1964c61931a62c6d831a60c797b1d5ec717b1f5cc79731d5cc816b1f5ac85632256c855b2254c85532552c914b2352c9d432650ce1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b123 : chunk0_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk0_b123 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b123 : accumulate 1232205686 4194304 chunk0_b123 0 = state0_b123 := by
  decide +kernel

private def chunk1_b123 : List Record := records 48 0x14ed04bb42ce90aba428e909ba424e908ba420e907ba434e50cb9430e50bb943ae10e38436e10d3843edd0f3743add0fb643cd91135442d51035444d110b4440d11233446cd113344cc912b2448c911b244cc512b1448c513b044cc112b0452bd142f44ebd15ae454b914ae4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b123 : chunk1_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk1_b123 state0_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b123 : accumulate 1232205686 4194304 chunk1_b123 state0_b123 = state1_b123 := by
  decide +kernel

private def chunk2_b123 : List Record := records 48 0xca4526751a93388d499b46a4cea25267d0a933c85499f40a4cc275065d3a833699419a4ca0cca6506712a833695419d48a0ce245066d22833a8d419f44a0cf225067532733899399b4c9ccea54e67522733e8d399e469ccfa24e6810a733e95319e4a98cfa44c6792263428931a04498d0a34a6811a53428929a14690d0234868512430cf107bb41ced06bb418ed05bb4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b123 : chunk2_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk2_b123 state1_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b123 : accumulate 1232205686 4194304 chunk2_b123 state1_b123 = state2_b123 := by
  decide +kernel

private def chunk3_b123 : List Record := records 48 0x328d599c44accda25666912b33a85599f40accf20566454aa320a5518f52a8c729546354aa326a1519250a8c8a85464142a32c9d51954ea8ca275464d3aa33099519a4aa8cca5546612aa33491519948a8ce235466d1aa33a89519c44a8cfa1546790aa33e81519e40a8ca285264d429324a1499150a4cba7526593a932a9d49944ea4cca6526613293349549994aa4cda4526692293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b123 : chunk3_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk3_b123 state2_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b123 : accumulate 1232205686 4194304 chunk3_b123 state2_b123 = state3_b123 := by
  decide +kernel

private def chunk4_b123 : List Record := records 48 0x1c9d618d4eb0ca265864d32c3249961914cb0cba5586592ac32a9561944ab0cba45865922c32a91619448b0cc235866912c33289619844b0ce215866d0ac33a81619c40b0cf1f5863152b316a9598a54acc729566354ab318a5598b52acc5295664542b320a1598f50acc7285663542b3269d59924eacc8a7566413ab32e9959964caccaa65665132b3309559974aaccc24566691ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b123 : chunk4_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk4_b123 state3_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b123 : accumulate 1232205686 4194304 chunk4_b123 state3_b123 = state4_b123 := by
  decide +kernel

private def chunk5_b123 : List Record := records 48 0x269969924cb4c8a65a64132d31e9969954ab4ca255a64d2ad32495699648b4caa45a65122d32691699746b4cb235a6551ad33089699b42b4cd215a6650ad33881699b40b4cf1f5a6195ac30aad618456b0c1ab586095ac302ad618056b0c52a5862552c310a9618754b0c32a5861552c316a5618a52b0c4a9586214ac30ea5618e50b0c6a85863142c316a1618a50b0c8275863d3ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b123 : chunk5_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk5_b123 state4_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b123 : accumulate 1232205686 4194304 chunk5_b123 state4_b123 = state5_b123 := by
  decide +kernel

private def chunk6_b123 : List Record := records 48 0x149d71924cb8c8a65c64132e31e9971934ab8c9255c6452ae32891719348b8c9245c65d1ae32c8d719546b8cc225c65d12e33485719942b8ce205c66d02e33481719e3eb8c1ab5a6095ad302ad698056b4c3aa5a61952d30aa9698454b4c1aa5a60952d302a9698952b4c4295a61d4ad30ca5698452b4c1a95a63142d316a1698a50b4c4a85a62142d31c9d698d4eb4c6275a62d3ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b123 : chunk6_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk6_b123 state5_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b123 : accumulate 1232205686 4194304 chunk6_b123 state5_b123 = state6_b123 := by
  decide +kernel

private def chunk7_b123 : List Record := records 48 0x1495798e48bcc6a45e63122f3228d799046bcc7a35e6391af31a8d799344bcc8a25e64112f31e89799742bccaa15e6510af32e81799640bccaa05e66cfaf3347d79993ebcce1e5e66cf2f33479799c3abcc02b5c61952e30aa9718454b8c1aa5c60952e302a9718752b8c3295c6154ae308a5718352b8c1295c6054ae316a1718a50b8c4a85c62142e30ea1718650b8c6275c62d3ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b123 : chunk7_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk7_b123 state6_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b123 : accumulate 1232205686 4194304 chunk7_b123 state6_b123 = state7_b123 := by
  decide +kernel

private def chunk8_b123 : List Record := records 48 0x3471899938c4c226606053303009981874ac0c325606112b03069581824ac0c0a56062123030e91818548c0c224606291b03128d818846c0c3a36063513031889818b44c0c522606450b032085819340c0c8a0606410303307d81983cc0cb9e60668eb033275819a38c0c0285e6153af3089d79834ebcc1275e6053af3009d798b4cbcc5265e62532f31099798d4abcc6255e62d2af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b123 : chunk8_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk8_b123 state7_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b123 : accumulate 1232205686 4194304 chunk8_b123 state7_b123 = state8_b123 := by
  decide +kernel

private def chunk9_b123 : List Record := records 48 0x1c85918d42c8c6216463d03231c81918d40c8cb1f64654fb23287d91933ec8cb1e64650f323267991983ac8cb9d64664e3233071919936c8c0a66260133130a9589844ac4c1a5626092b13029589804ac4c3a46261923130891898248c4c0a4626211b130e8d898646c4c6226262d13131489899042c4c721626350b132481899140c4c8206263d03132e7989963cc4cd1d62660eb13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b123 : chunk9_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk9_b123 state8_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b123 : accumulate 1232205686 4194304 chunk9_b123 state8_b123 = state9_b123 := by
  decide +kernel

private def chunk10_b123 : List Record := records 48 0x2871a19338d0ca1b68658d3432869a19732d0c2a26661113330689998244ccc0a2666250b330e85998642ccc2a16662d0333128199923eccc89f6663cfb33267999973accca9d6664ceb332c71999538ccca1c66660db332e6d999636cccc9a66660d333306599824ac8c0a5646012b230691918248c8c0246461d1b230c8d918246c8c0a36462913231289918844c8c3a2646191323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b123 : chunk10_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk10_b123 state9_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b123 : accumulate 1232205686 4194304 chunk10_b123 state9_b123 = state10_b123 := by
  decide +kernel

private def chunk11_b123 : List Record := records 48 0x679b1813cd8c31d6c614eb631671b18a38d8c51b6c624db631e65b18e32d8c8186c650bb63265db1952cd8ca166c60d0b530085a98240d4c61e6a648eb532075a99338d4c91c6a644e3532071a99436d4c91b6a644db532e69a99534d4ca1a6a65ccb532a65a99432d4cb986a6110b430685a18042d0c4206861d03430a81a18340d0c71f68634fb43167da18e3cd0c91d68644eb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b123 : chunk11_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk11_b123 state10_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b123 : accumulate 1232205686 4194304 chunk11_b123 state10_b123 = state11_b123 := by
  decide +kernel

private def chunk12_b123 : List Record := records 48 0x231d9840eecc30f746147ba3083dd1881ce8c28e746246ba30a35d18230e4c11772620b3930859c9882ae4c3157261ca3930c51c98b26e4c513726347393086dc18036e0c2997062cc3830e61c18e2ce0c7947063c9b832249c1823adcc01d6e618e373126db98836dcc31b6e62cd3731069b98a32dcc7186e634c373225db9902cdcc9956e648ab732451b99128dcc11f6c610f363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b123 : chunk12_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk12_b123 state11_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b123 : accumulate 1232205686 4194304 chunk12_b123 state11_b123 = state12_b123 := by
  decide +kernel

private def chunk13_b123 : List Record := records 29 0x1cbae7021d12a70230cad6e2312a86c23c9b16a2251ac68260e2c662750a8662091af642251ad6427102c6026132b6027922a5c22552b5a2892a95a28d2a858228cc42209a011c410084aa7c48123d246a1c91362e08f2d6c469934242c1a1235ad0922f6440c63b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b123 : chunk13_b123.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b123 : ℕ := eval% accumulate 1232205686 4194304 chunk13_b123 state12_b123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b123 : accumulate 1232205686 4194304 chunk13_b123 state12_b123 = state13_b123 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b123 :
    records 653 input123 = chunk0_b123 ++ (chunk1_b123 ++ (chunk2_b123 ++ (chunk3_b123 ++ (chunk4_b123 ++ (chunk5_b123 ++ (chunk6_b123 ++ (chunk7_b123 ++ (chunk8_b123 ++ (chunk9_b123 ++ (chunk10_b123 ++ (chunk11_b123 ++ (chunk12_b123 ++ (chunk13_b123))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid123 : (records 653 input123).all (valid 7) = true := by
  rw [partition_b123]
  simp only [List.all_append, valid0_b123, valid1_b123, valid2_b123, valid3_b123, valid4_b123, valid5_b123, valid6_b123, valid7_b123, valid8_b123, valid9_b123, valid10_b123, valid11_b123, valid12_b123, valid13_b123, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b123 : state13_b123 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered123 :
    accumulate 1232205686 4194304 (records 653 input123) 0 = mask 4194304 := by
  calc
    accumulate 1232205686 4194304 (records 653 input123) 0 = state13_b123 := by
      rw [partition_b123, accumulate_append, edge0_b123, accumulate_append, edge1_b123, accumulate_append, edge2_b123, accumulate_append, edge3_b123, accumulate_append, edge4_b123, accumulate_append, edge5_b123, accumulate_append, edge6_b123, accumulate_append, edge7_b123, accumulate_append, edge8_b123, accumulate_append, edge9_b123, accumulate_append, edge10_b123, accumulate_append, edge11_b123, accumulate_append, edge12_b123, edge13_b123]
    _ = mask 4194304 := lastMask_b123

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage123 (q : ℕ) (lo : 1232205686 ≤ q) (hi : q < 1236399990) :
    Reach weight (range 132) 7 q :=
  certificate 1232205686 4194304 653 input123 witnessValid123 witnessCovered123 q lo hi

private def input124 : ℕ := 0x1c409db08828c9a8864ca9a89944a5a88544b1a09836b198914aa998923ebd90933ab9909a3abd80a14ea1789a48b168a44ea5608d2514881688468dc22347a01194ef88f247c48143b222b5d11854e891a57444d8b8214d5b10f68d888336c46183623cb9b12162c88004786081bc3000de18418ecc00c766145bb30429d98712ecc1897661443b30a1dd98026e8c1127460093a30445d18122e8c0117460483a30e39d1861ce8c40d7462863a30065c98230e4c2177260cbb93045dc9852ce4c4957261cab930c55c98628e4c593726289b931a49c9803ae0c19c70608e3830271c18136e0c31a70614d3830669c18932e0c39970628c3830e61c18e2ee0c59770630b3831a51c1803cdcc29d6e60ceb731271b98738dcc31c6e610e3730c6db98b34dcc49a6e63cc3731c61b98d30dcc6186e648bb73225db9922cdcc8966e64cab732251b9813ed8c01f6c614f3630279b18a3ad8c29d6c630e3631671b18a38d8c41c6c62cdb631a69b18c34d8c8196c63ccb631c65b19130d8c8186c63cc363285db1932ed8c9176c64cb3632855b18442d4c1a16a60d03530481a98d3ed4c61f6a634f3531879a9923ad4c89d6a640eb532271a99436d4cb9a6a654d3532869a99532d4ca196a6110b430685a18042d0c32068634fb43187da1903cd0c71e68630f3432675a1923ad0c89d6863ceb432871a19338d0c91c68658db432a6da19632d0c1236661913330a89998344ccc1226660513330089998b42ccc4a16661d0b331881998940ccc99f66648fb33227d998f3eccc99e66648f333207999973acccb1d66654eb332e71999538cccc1b6665cdb333269999834cccc196660d2b23049591814ac8c0256461123230691918248c8c0a4646012323108d918746c8c323646151b23088d918146c8c5a26462913231289918644c8c721646350b231685918f40c8c6a06465cfb232c7d91953ec8ca1f6464cfb232e7991963cc8cc1d64668e3233271919838c8cc9b6460d3313049989814cc4c026626192b130a9589804ac4c4246261d23130c91898548c4c2246260d23130491898148c4c5a3626291b13128d898846c4c3a36263113131689898a44c4c8a1626410b131c85898d42c4c9a06264903132281899040c4c7a06265cfb132c7d89953ec4cc1e6265cf3132c79899a3ac4cc1d6266ce3133471899938c4cd1b626113303069981824cc0c0a6606013303109581874ac0c325606112b031291818848c0c3a4606311b03168d818a46c0c4a36063913031a89818c44c0c5a2606490b032285819042c0c7a16064d03032481819140c0cc1f6065cfb03347581993ac0cd9c60668e30306a1798250bcc0a85e60142f30c9d79854ebcc2275e60d3af3049d79814ebcc6265e62d32f3149979894cbcc4265e6392af31a95798c4abcc7245e63522f31891799246bcc8a35e6411af31e8d798e46bcc9a25e64912f32289799742bccb215e6550af32885799840bccba05e670faf3367d799a3ebcce1e5e66cf2f33479798156b8c32a5c61552e308a9718354b8c12a5c60552e310a5718752b8c3295c6154ae308a5718352b8c1295c62d42e314a1718950b8c4285c61d42e31c9d718d4eb8c6275c62d3ae3249971914cb8c8265c63d32e3289571934ab8c9255c6452ae32c91719548b8ca245c64d22e32491719746b8cb235c6551ae3288d719844b8cba25c6690ae33285719c40b8cda05c66902e33c7d718456b4c1ab5a6095ad302ad698056b4c42a5a61d52d30ca9698554b4c22a5a60d52d312a5698852b4c3a95a6194ad30aa5698452b4c6285a62d42d314a1698950b4c7275a6353ad3189d69934cb4c9265a64532d3209969964ab4caa55a6512ad32695699748b4cb245a65522d32891699348b4cba35a6591ad32a8d699944b4cc225a66d0ad33485699942b4ce205a66d02d33c7d698756b0c32b586155ac308ad618356b0c12b586055ac316a9618a54b0c4aa5862152c30ea9618654b0c5a9586294ac312a5618852b0c3a95863942c31aa1618c50b0c5a8586453ac3209d618f4eb0c727586353ac32a9961944cb0c9a65864932c32e9561964ab0caa5586512ac32e91619648b0caa4586611ac33489619944b0ce215866d0ac33a81619c40b0c6aa5663152b316a9598a54acc729566354ab318a5598b52acc8a85664142b31ea1598e50acc6a85664d3ab3249d59914eaccba65665932b32a9959944caccc255666522b33091599a46accca35667112b33689599d42accfa05667902b324a5519152a8c8295463d4aa31ca5519350a8c9285464542a32e9d51964ea8caa7546513aa3329951984ca8cd25546652aa33691519a48a8cca4546711aa3368d519d44a8ce225467d0aa33c85519f40a8caa852651429326a1499250a4cba7526593a932a9d49944ea4cd265266532933099499b4aa4cd25526652a933891499b48a4cd24526751a93388d499b46a4cea25267d0a933c8549984ea0cda65066932833299419d4aa0ce255066d2a833a91419c48a0cda4506751a833e89419e44a0cea64e67132733699399d4a9ccf244e67522733e8d399e469cd0214e67d2a633c95319f4898d0234c6851263408931a04894d0a34a6811a53428929a14690d02348685124310f103bc40cf102bc408f101bc404f100bc400f1083b41eed073b41aed063b416ed053b412ed0b3a42ae90a3a426e9093a422e9083a41ee90d39432e50c3942ee50eb8438e10db8434e10fb743cdd0eb743ed90f36444d510b5440d51134442d112b3448cd11b3444cd133244ac91232446c9133144ac5123144ec11330452bd142f44ebd162e456b9152e452b9162d456b5152d456b11e2866cc15b3046cc0db3026cc05b30e6ac35ab0c6ac2dab0a6ac4da31268c45a31766c599b1566c65931864c698b1b60c69831f5ec797b1d5ec7d731e5cc7573205ac7d6b2158c895b2156c8d532254c954b2452c9d432650ce1dbbb67

private def chunk0_b124 : List Record := records 48 0x52b9162d456b5152d456b11e2866cc15b3046cc0db3026cc05b30e6ac35ab0c6ac2dab0a6ac4da31268c45a31766c599b1566c65931864c698b1b60c69831f5ec797b1d5ec7d731e5cc7573205ac7d6b2158c895b2156c8d532254c954b2452c9d432650ce1dbbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b124 : chunk0_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk0_b124 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b124 : accumulate 1236399990 4194304 chunk0_b124 0 = state0_b124 := by
  decide +kernel

private def chunk1_b124 : List Record := records 48 0x16ed053b412ed0b3a42ae90a3a426e9093a422e9083a41ee90d39432e50c3942ee50eb8438e10db8434e10fb743cdd0eb743ed90f36444d510b5440d51134442d112b3448cd11b3444cd133244ac91232446c9133144ac5123144ec11330452bd142f44ebd162e456b9152e4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b124 : chunk1_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk1_b124 state0_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b124 : accumulate 1236399990 4194304 chunk1_b124 state0_b124 = state1_b124 := by
  decide +kernel

private def chunk2_b124 : List Record := records 48 0xda65066932833299419d4aa0ce255066d2a833a91419c48a0cda4506751a833e89419e44a0cea64e67132733699399d4a9ccf244e67522733e8d399e469cd0214e67d2a633c95319f4898d0234c6851263408931a04894d0a34a6811a53428929a14690d02348685124310f103bc40cf102bc408f101bc404f100bc400f1083b41eed073b41aed063b4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b124 : chunk2_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk2_b124 state1_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b124 : accumulate 1236399990 4194304 chunk2_b124 state1_b124 = state2_b124 := by
  decide +kernel

private def chunk3_b124 : List Record := records 48 0x20a5518f52a8c7295464d42a324a1519150a8cba7546593aa32a9d51944ea8cca65466132a3349551994aa8cda45466922a33291519c46a8cda35467512a33889519f42a8cf215467d02a32aa1499450a4c9a85264942932e9d49964ea4caa7526513a93349949994ca4cc265266d2a93349549994aa4ce245266d22933491499d46a4ce235266d1a933a89499f42a4cf21526613a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b124 : chunk3_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk3_b124 state2_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b124 : accumulate 1236399990 4194304 chunk3_b124 state2_b124 = state3_b124 := by
  decide +kernel

private def chunk4_b124 : List Record := records 48 0x269961924cb0cba5586592ac32a9561944ab0cba45865922c32a91619846b0cd225866512c33885619b42b0cea05867102c31aa9598c54acc5aa5662952b31ca5598d52acc6295662d4ab322a1599050acc7a85663942b31aa159934eacc927566453ab32e9959964caccaa65665132b33095599948accc24566691ab3328d599c44accda2566750ab33e81599e40acc929546454aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b124 : chunk4_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk4_b124 state3_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b124 : accumulate 1236399990 4194304 chunk4_b124 state3_b124 = state4_b124 := by
  decide +kernel

private def chunk5_b124 : List Record := records 48 0x2a9569944ab4c9a55a65d22d32c91699548b4ca245a64d22d32e8d699646b4caa35a66512d33089699b42b4cd215a6650ad33881699b40b4cf1f5a61d5ac30cad618556b0c22b5860d5ac304ad618156b0c5aa5862952c312a9618854b0c3aa5861952c316a5618a52b0c4a9586214ac30ea5618e50b0c6a85863142c316a161914eb0c8275863d3ac31c9d618d4eb0caa65865132c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b124 : chunk5_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk5_b124 state4_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b124 : accumulate 1236399990 4194304 chunk5_b124 state4_b124 = state5_b124 := by
  decide +kernel

private def chunk6_b124 : List Record := records 48 0x249571914ab8cb245c65522e32891719348b8c9245c65d1ae32c8d719546b8ca235c66112e32e89719a42b8cca15c67102e33681719a40b8cf1f5c6115ad306ad698256b4c0ab5a6015ad310a9698754b4c32a5a61552d308a9698354b4c4a95a6214ad30ea5698652b4c2a95a6114ad318a1698b50b4c5285a62542d31c9d698d4eb4c6275a64d32d3249969914cb4c8265a6592ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b124 : chunk6_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk6_b124 state5_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b124 : accumulate 1236399990 4194304 chunk6_b124 state5_b124 = state6_b124 := by
  decide +kernel

private def chunk7_b124 : List Record := records 48 0x228d799046bcc7a35e6391af32689799244bcc8a25e65d0af32c85799542bcca215e66102f32e81799c3ebccd9f5e668faf33879799b3cbccd1e5e6055ae30ca9718554b8c22a5c60d52e304a9718154b8c4295c61d4ae30ca5718552b8c2295c60d4ae304a5718b50b8c5285c62542e310a1718750b8c7275c6353ae3189d718b4eb8c9265c64532e32099718f4cb8ca255c64d2ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b124 : chunk7_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk7_b124 state6_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b124 : accumulate 1236399990 4194304 chunk7_b124 state6_b124 = state7_b124 := by
  decide +kernel

private def chunk8_b124 : List Record := records 48 0xc9581844ac0c4a46062123030e91818c46c0c5a3606291b03128d818e44c0c6a26063113031689819242c0c8a1606410b031e85819340c0c920606450303307d81973ec0cd1d60664eb033671819a38c0c1a85e60942f302a1798050bcc3275e6153af3089d79834ebcc1275e6053af31899798b4cbcc5265e62532f31099798e4abcc6a55e6312af31c91798d48bcc6245e6491af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b124 : chunk8_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk8_b124 state7_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b124 : accumulate 1236399990 4194304 chunk8_b124 state7_b124 = state8_b124 := by
  decide +kernel

private def chunk9_b124 : List Record := records 48 0x9989864ac4c2a5626012b131091898748c4c3246261523130891898348c4c124626052313168d898a46c4c4a3626211b130e8d898c44c4c5a26262913132285899042c4c721626350b132681899240c4c8a06264103131e8189973ec4cb1f62654fb13307989973cc4cb1e62668eb133075899b38c4cd1c62664e313346d89844cc0c1a6606093303029981804cc0c4256061d2b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b124 : chunk9_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk9_b124 state8_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b124 : accumulate 1236399990 4194304 chunk9_b124 state8_b124 = state9_b124 := by
  decide +kernel

private def chunk10_b124 : List Record := records 48 0x2c7599953acccb9c66654e333306d999736cccc9a66660d333306599834ac8c125646052b230095918448c8c1a46460923230291918048c8c4236461d1b230c8d918546c8c223646051b231689918a44c8c4a26461913231c85918d42c8c5a16463d03231a8191973ec8cb1f64654fb23287d91933ec8cb9e64658f3233075919a38c8cc9c64660e323326d91834cc4c126626053313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b124 : chunk10_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk10_b124 state9_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b124 : accumulate 1236399990 4194304 chunk10_b124 state9_b124 = state10_b124 := by
  decide +kernel

private def chunk11_b124 : List Record := records 48 0x2275a9903ad4c89c6a650db532e69a99534d4ca1a6a654cb532865a98442d0c1a1686010b430c81a18d3ed0c61f68640f3431c79a18c3cd0c99d68648eb432275a18f3ad0ca1c6864ce3432471a19636d0ca9b68658cb43048d998644ccc2a26660d13330489998144ccc0226662d0b331285998742ccc620666250333267d99923eccc89f6663cfb33267999923cccc81e6665ceb33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b124 : chunk11_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk11_b124 state10_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b124 : accumulate 1236399990 4194304 chunk11_b124 state10_b124 = state11_b124 := by
  decide +kernel

private def chunk12_b124 : List Record := records 48 0xc71b98438dcc31b6e62cd3731269b98f30dcc7186e634c3731861b9922edcc8976e648b3732259b9932adcc8946e604fb63007db1853cd8c09e6c628eb630a75b18c38d8c59c6c628e3631071b18b36d8c69a6c630d3632065b18f32d8c7196c644c3632061b18f30d8ca176c64cbb63245db1932cd8ca156c6110b530685a98340d4c1206a634fb53187da98d3cd4c61e6a648eb53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b124 : chunk12_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk12_b124 state11_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b124 : accumulate 1236399990 4194304 chunk12_b124 state11_b124 = state12_b124 := by
  decide +kernel

private def chunk13_b124 : List Record := records 48 0x625d98510ecc287766009ba30449d18024e8c111746048ba30045d18120e8c38e7461873a31035d18a18e8c01972608c393085dc9832ee4c11772614b3931255c9872ae4c31572618a393164dc98a26e4c69272600eb830671c18238e0c09c70604db830c69c18534e0c19a70624cb830e65c18a30e0c39870638bb83165dc18c2ce0c69470600f3730a75b9833adcc49c6e61ce373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b124 : chunk13_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk13_b124 state12_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b124 : accumulate 1236399990 4194304 chunk13_b124 state12_b124 = state13_b124 := by
  decide +kernel

private def chunk14_b124 : List Record := records 38 0x710276c220a326a21932a6a2651296a21512c68260dac662452aa66248faf6424ceae64268eaf602853a85e26922c5a2913a9582349452205a211a37088d1e804653be23c91f12050ec88ad7446153a24695d11362e085356c43da36220cdb11860d88f2e6c4858b220011e18206f0c0037861063b30031d98516ecc10a7661c4bb3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid14_b124 : chunk14_b124.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state14_b124 : ℕ := eval% accumulate 1236399990 4194304 chunk14_b124 state13_b124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge14_b124 : accumulate 1236399990 4194304 chunk14_b124 state13_b124 = state14_b124 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b124 :
    records 710 input124 = chunk0_b124 ++ (chunk1_b124 ++ (chunk2_b124 ++ (chunk3_b124 ++ (chunk4_b124 ++ (chunk5_b124 ++ (chunk6_b124 ++ (chunk7_b124 ++ (chunk8_b124 ++ (chunk9_b124 ++ (chunk10_b124 ++ (chunk11_b124 ++ (chunk12_b124 ++ (chunk13_b124 ++ (chunk14_b124)))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid124 : (records 710 input124).all (valid 7) = true := by
  rw [partition_b124]
  simp only [List.all_append, valid0_b124, valid1_b124, valid2_b124, valid3_b124, valid4_b124, valid5_b124, valid6_b124, valid7_b124, valid8_b124, valid9_b124, valid10_b124, valid11_b124, valid12_b124, valid13_b124, valid14_b124, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b124 : state14_b124 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered124 :
    accumulate 1236399990 4194304 (records 710 input124) 0 = mask 4194304 := by
  calc
    accumulate 1236399990 4194304 (records 710 input124) 0 = state14_b124 := by
      rw [partition_b124, accumulate_append, edge0_b124, accumulate_append, edge1_b124, accumulate_append, edge2_b124, accumulate_append, edge3_b124, accumulate_append, edge4_b124, accumulate_append, edge5_b124, accumulate_append, edge6_b124, accumulate_append, edge7_b124, accumulate_append, edge8_b124, accumulate_append, edge9_b124, accumulate_append, edge10_b124, accumulate_append, edge11_b124, accumulate_append, edge12_b124, accumulate_append, edge13_b124, edge14_b124]
    _ = mask 4194304 := lastMask_b124

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage124 (q : ℕ) (lo : 1236399990 ≤ q) (hi : q < 1240594294) :
    Reach weight (range 132) 7 q :=
  certificate 1236399990 4194304 710 input124 witnessValid124 witnessCovered124 q lo hi

private def input125 : ℕ := 0x14458b7112498b61184d9b41227d6b4130954341127d83312669833116995b31269153310a8d7b2104956b2132914b2142912b21346d73111e9963113a816b0116a16af1469542f132916ae12a9d62e13c955ad1409d52c118861915370c862484459240214a9f91e46fc8fa27e4554be23a95f11952f4892c764416ba22cb9c91362e08e2f7048d53821ad1b91264dc8c326a469934242c5912062c880047860473b30039d9811aecc20c766145bb3042dd98612ecc2127462083a30841d18320e8c50d746246ba31631d18330e4c41772610bb931259c98a2ae4c51472620a393184dc98b24e4c70f726347b930071c18436e0c19b70600db831069c18534e0c49970630c3831661c18c2ee0c71670634b3831a51c1803edcc41d6e608eb73146db98936dcc7196e630cb73245db9912edcc9966e648b3730a7db1823ed8c01f6c618f3630a79b1843cd8c09e6c62ceb631475b18b38d8c51c6c638db63166db19034d8c71a6c640cb631e65b18e32d8c6996c64cc3632061b1952ed8ca176c64cbb632659b18442d4c0216a62103530e81a98440d4c1206a634fb531c79a9923ad4c81d6a63ceb532671a99238d4ca1b6a65cd3532a69a99434d4ca996a60113430c85a18442d0c1a1686090b431281a18740d0c3206863cfb431a7da18c3ed0c81e6863cf3431c79a18d3cd0c99d68648eb432275a19638d0ca9c68650e3432671a19636d0ca9b68650db432e69a19634d0ca9a68660cb43068d998246ccc0a3666011b330e89998644ccc2a26661113330689998244ccc0a2666290b331285998742ccc5a06664cfb33247d998f3eccc99e66648f3332e7599963acccc1c66664d333069591824ac8c0256461523230891918348c8c1246460523230091918946c8c423646191b230a8d918b44c8c5226462513231089918744c8c721646350b231885919140c8c8206463d03231c81918d40c8cb9f64658fb232a7d91943ec8cb9e64658f323327591983ac8cd1c64664e3233071919a36c8cc9b6460d3313009989864ac4c2256260d2b130295898748c4c3246261523130891898a46c4c4a3626211b130e8d898d44c4c6226262d13131489899142c4c821626390b131a85899340c4c920626450313208189983ec4cb1f62660f3132e79899a3ac4cc9d6266ce313347189854cc0c2266060d3303049981814cc0c026606252b03109581864ac0c5246062123030e91818648c0c2a4606291b03128d818e44c0c6a26063113032485819142c0c8216063d0b032881819340c0c920606450303307d81983cc0cd9d60668eb033275819b38c0c1a85e60942f302a1798050bcc3a75e6193af30a9d79844ebcc1a75e6093af3029d798c4cbcc5a65e62932f31299798e4abcc6a55e6312af31e91798e48bcc6a45e63122f3248d799146bcc8235e63d1af32889799344bcc9225e64512f32e85799642bccaa15e6510af33081799740bcce1f5e66cfaf3347d799c3cbccd9e5e60d5ae304ad718156b8c02b5c61d52e30ca9718554b8c22a5c60d52e304a9718154b8c4a95c6214ae30ea5718652b8c2a95c6114ae318a1718b50b8c5285c62542e310a1718e4eb8c6a75c6313ae3169d71934cb8c9265c64532e32099718f4cb8caa55c6512ae3269571924ab8cb245c65522e32891719348b8cba35c6591ae32a8d719844b8cd215c6650ae33881719b40b8cf1f5c6115ad306ad698256b4c0ab5a6015ad312a9698854b4c3aa5a61952d30aa9698454b4c5295a6254ad310a5698752b4c3295a6154ad318a1698b50b4c5285a62542d31e9d698e4eb4c6a75a6313ad3269969924cb4c8a65a6592ad32a9569944ab4c9a55a65d22d32c91699548b4ca245a6611ad32e8d699646b4cca25a66112d33885699b42b4cd215a67502d33881699b40b4cf1f5a6215ac30ead618656b0c2ab586115ac306ad618256b0c0ab5862d52c314a9618954b0c42a5861d52c318a5618b52b0c529586254ac310a5618e50b0c6a85863142c3249d61914eb0c8275863d3ac31c9d61964cb0caa65865132c3269961974ab0cb25586552ac32895619748b0cb245865522c3328d619846b0cd225866512c33a85619c42b0cda15867502c31ca9598d54acc62a5662d52b31ca5598d52acc6295664942b322a1599050acc7a8566513ab3269d59924eacc8a75665d32b32c9959954caccca5566612ab33491599948accc245666d1ab3348d599946acce225666d12b33a85599f40accf20566494aa322a5519052a8c7a95465142a326a1519250a8c8a85465d3aa32c9d51954ea8ca275466532a33099519a4aa8cca55466d22a33491519948a8cea3546711aa3368d519d44a8cfa1546790aa32ca1499550a4ca285264d42932e9d49964ea4caa7526693293329949984ca4cda5526692a933295499c48a4cda45266922933a8d499c46a4cda35267912933a89499f42a4cf21526653a83309d419c4ca0cda65066932833a95419c4aa0cda55067522833891419e46a0cfa25067912833a99399c4c9ccda64e6752a733e91399e489ccfa34e6791a734085399f4a98d0234c6851263408931a04894d0a34a6811a53428929a14690c43c40ef1033c40af1023c406f1013c402f1003c422ed083b41eed073b41aed063b416ed053b42ee90b3a42ae90a3a426e9093a422e9083a434e50cb9430e50eb8438e10db843edd0f3743add0fb643cd91135442d51035446d11134442d112b3448cd11b3444cd133244ac9123244ec5133144ac513b044cc1152f452bd142f44ebd162e456b9152e458b515ad456b11e2806ec21b3076cc19b3056cc11b3036cc41ab0f6ac39ab0d6ac31ab0b6ac4da31268c45a31766c599b1566c65931864c698b1b60c69831f5ec797b1d5ec7d731e5cc7573205ac85632256c855b2354c89532552c914b2750ce5dc3b77

private def chunk0_b125 : List Record := records 48 0x56b9152e458b515ad456b11e2806ec21b3076cc19b3056cc11b3036cc41ab0f6ac39ab0d6ac31ab0b6ac4da31268c45a31766c599b1566c65931864c698b1b60c69831f5ec797b1d5ec7d731e5cc7573205ac85632256c855b2354c89532552c914b2750ce5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b125 : chunk0_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk0_b125 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b125 : accumulate 1240594294 4194304 chunk0_b125 0 = state0_b125 := by
  decide +kernel

private def chunk1_b125 : List Record := records 48 0x1eed073b41aed063b416ed053b42ee90b3a42ae90a3a426e9093a422e9083a434e50cb9430e50eb8438e10db843edd0f3743add0fb643cd91135442d51035446d11134442d112b3448cd11b3444cd133244ac9123244ec5133144ac513b044cc1152f452bd142f44ebd162e4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b125 : chunk1_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk1_b125 state0_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b125 : accumulate 1240594294 4194304 chunk1_b125 state0_b125 = state1_b125 := by
  decide +kernel

private def chunk2_b125 : List Record := records 48 0x1c46a4cda35267912933a89499f42a4cf21526653a83309d419c4ca0cda65066932833a95419c4aa0cda55067522833891419e46a0cfa25067912833a99399c4c9ccda64e6752a733e91399e489ccfa34e6791a734085399f4a98d0234c6851263408931a04894d0a34a6811a53428929a14690c43c40ef1033c40af1023c406f1013c402f1003c422ed083b4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b125 : chunk2_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk2_b125 state1_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b125 : accumulate 1240594294 4194304 chunk2_b125 state1_b125 = state2_b125 := by
  decide +kernel

private def chunk3_b125 : List Record := records 48 0x328d599c44accda2566750ab33e81599e40acc929546454aa320a5518f52a8ca285464d42a324a1519150a8cba7546593aa32a9d51944ea8cca65466132a3349551994aa8cda45466922a33291519d46a8ce235466d1aa33a89519f42a8cf215465942932aa1499450a4c9a85265d3a932c9d49954ea4cd265266532933099499b4aa4cd25526652a933891499b48a4cd24526751a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b125 : chunk3_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk3_b125 state2_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b125 : accumulate 1240594294 4194304 chunk3_b125 state2_b125 = state3_b125 := by
  decide +kernel

private def chunk4_b125 : List Record := records 48 0x229d61904eb0c7a7586393ac32c9961954cb0ca265864d32c32e9561964ab0caa5586512ac32e91619648b0caa4586651ac3308d619a44b0cca2586750ac33885619b42b0cea05863952b31aa9598c54acc5aa566394ab31aa5598c52acc9285664542b320a1598f50acca275664d3ab3249d59914eaccba65665932b32a9959994aaccc255666922b33291599848accda3566691ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b125 : chunk4_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk4_b125 state3_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b125 : accumulate 1240594294 4194304 chunk4_b125 state3_b125 = state4_b125 := by
  decide +kernel

private def chunk5_b125 : List Record := records 48 0x1c9d698d4eb4c6275a64d32d3249969914cb4cb255a6552ad3289569934ab4cba45a65922d32a91699448b4cc235a65d1ad32c8d699944b4cc225a6710ad33685699a42b4cea05a67102d33681699e3eb4c42b5861d5ac30cad618556b0c22b5860d5ac304ad618156b0c5aa5862952c312a9618854b0c3aa586314ac316a5618a52b0c4a9586214ac31ca1618d50b0c628586493ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b125 : chunk5_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk5_b125 state4_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b125 : accumulate 1240594294 4194304 chunk5_b125 state4_b125 = state5_b125 := by
  decide +kernel

private def chunk6_b125 : List Record := records 48 0x1c9d718d4eb8c6275c62d3ae3269971924cb8c8a65c64132e31e9971954ab8ca255c64d2ae32495719648b8caa45c65122e32691719746b8cb235c6551ae33089719a42b8cca15c67102e33681719e3eb8c22b5a60d5ad304ad698156b4c02b5a62552d310a9698754b4c32a5a61552d308a9698a52b4c4a95a6214ad30ea5698652b4c2a95a63142d316a1698a50b4c4a85a63d3ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b125 : chunk6_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk6_b125 state5_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b125 : accumulate 1240594294 4194304 chunk6_b125 state5_b125 = state6_b125 := by
  decide +kernel

private def chunk7_b125 : List Record := records 48 0x1c95798d4abcc6255e63d22f31c91798d48bcc6245e6491af3228d799046bcc7a35e65112f32689799244bcc8a25e65d0af32c85799542bcca215e66102f32e81799c3ebccd9f5e668faf33879799b3cbcc1ab5c6095ae302ad718056b8c3aa5c61952e30aa9718454b8c1aa5c60952e302a9718952b8c4295c61d4ae30ca5718552b8c2295c63142e316a1718a50b8c4a85c62142e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b125 : chunk7_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk7_b125 state6_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b125 : accumulate 1240594294 4194304 chunk7_b125 state6_b125 = state7_b125 := by
  decide +kernel

private def chunk8_b125 : List Record := records 48 0xa9981844cc0c1a6606093303029981804cc0c4a5606212b030c95818a48c0c4246061d23030c91818548c0c523606251b031c89818d44c0c622606490b032285819042c0c7a16065103032681819240c0c8a060660fb033079819b3ac0cd1d60664eb033671818350bcc1285e60542f300a179874ebcc3275e6153af3089d79834ebcc1275e6053af31899798b4cbcc5265e62532f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b125 : chunk8_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk8_b125 state7_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b125 : accumulate 1240594294 4194304 chunk8_b125 state7_b125 = state8_b125 := by
  decide +kernel

private def chunk9_b125 : List Record := records 48 0x1a8191973ec8cb1f64654fb23287d91973cc8cb1e64664eb233075919a38c8cc9c64660e323346d919936c8c1a66260133130c9589844ac4c1a5626052b130e91898648c4c2a4626112313148d898946c4c4236261d1b131a89898c44c4c5a26262913132285899042c4c721626350b132681899240c4c8a0626410313307d89963ec4cc1e6265cf313347589993ac4cd9c62668e313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b125 : chunk9_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk9_b125 state8_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b125 : accumulate 1240594294 4194304 chunk9_b125 state8_b125 = state9_b125 := by
  decide +kernel

private def chunk10_b125 : List Record := records 48 0x48d998146ccc0236661d13330c89998544ccc2226660d13330489998144ccc521666250b330e85998b40ccc99f66648fb331e7d99933cccc91e6665ceb332c75999838cccc9a6660d2b23049591804ac8c2a46461123230691918248c8c0a4646012323128d918846c8c323646151b231689918a44c8c4a26462113230e89918e42c8c6a1646310b232281919040c8c7a0646390323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b125 : chunk10_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk10_b125 state9_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b125 : accumulate 1240594294 4194304 chunk10_b125 state9_b125 = state10_b125 := by
  decide +kernel

private def chunk11_b125 : List Record := records 48 0x885a98042d4c4206a61d03530881a98240d4c69f6a638f3532475a9903ad4c79d6a64ce3532471a99436d4cb9a6a654d3532869a99532d4c022686190b430885a18342d0c1216862503430e81a18640d0c79f68634fb43187da1903cd0c79e68638f3431a79a1933ad0c91d68644eb432c71a19538d0ca1c6864ce3432c6da19536d0ca1b6865cd3432c69a19534d0cc196860d1b33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b125 : chunk11_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk11_b125 state10_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b125 : accumulate 1240594294 4194304 chunk11_b125 state10_b125 = state11_b125 := by
  decide +kernel

private def chunk12_b125 : List Record := records 48 0x86dc18336e0c01b70620d3830a69c18932e0c6187062cc383185dc18e2ce0c69670634a383007db9883adcc11d6e628db73126db98e32dcc6196e648bb73225db9932cdcc9166e614fb63047db1803ed8c31e6c614f3630879b1813cd8c59d6c628eb631671b18a38d8c71b6c62cdb632069b18e34d8c8196c63ccb631c65b18d32d8c9986c640c3632a5db1942ed8c9976c64cb363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b125 : chunk12_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk12_b125 state11_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b125 : accumulate 1240594294 4194304 chunk12_b125 state11_b125 = state12_b125 := by
  decide +kernel

private def chunk13_b125 : List Record := records 48 0x2a6e190c49088b248042953f23c8df91f44fc8aa97c4752be232a5e91258ec882d74459739226c5c11c5ee091aa70435a37224c9b91864d48d32684858b2240c5910008f0c08e7660073b30235d98418ecc28b766085bb30c25d98424e8c4107461083a30641d18a1ae8c48d7462c63a30661c9882ee4c21772624b3931455c98a28e4c414726309b931649c98e1ee4c68f72600e383

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b125 : chunk13_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk13_b125 state12_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b125 : accumulate 1240594294 4194304 chunk13_b125 state12_b125 = state13_b125 := by
  decide +kernel

private def chunk14_b125 : List Record := records 23 0x288b16e2249316c2309b368244fad682612a868224fb06624cd306622d32b6624d22a662151af642092ad642652296428522564268dae6223d32c6227502d6022d42d5e28d2a85e26522d5c2553ac5c2792ab5a2813aa582310c32

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid14_b125 : chunk14_b125.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state14_b125 : ℕ := eval% accumulate 1240594294 4194304 chunk14_b125 state13_b125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge14_b125 : accumulate 1240594294 4194304 chunk14_b125 state13_b125 = state14_b125 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b125 :
    records 695 input125 = chunk0_b125 ++ (chunk1_b125 ++ (chunk2_b125 ++ (chunk3_b125 ++ (chunk4_b125 ++ (chunk5_b125 ++ (chunk6_b125 ++ (chunk7_b125 ++ (chunk8_b125 ++ (chunk9_b125 ++ (chunk10_b125 ++ (chunk11_b125 ++ (chunk12_b125 ++ (chunk13_b125 ++ (chunk14_b125)))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid125 : (records 695 input125).all (valid 7) = true := by
  rw [partition_b125]
  simp only [List.all_append, valid0_b125, valid1_b125, valid2_b125, valid3_b125, valid4_b125, valid5_b125, valid6_b125, valid7_b125, valid8_b125, valid9_b125, valid10_b125, valid11_b125, valid12_b125, valid13_b125, valid14_b125, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b125 : state14_b125 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered125 :
    accumulate 1240594294 4194304 (records 695 input125) 0 = mask 4194304 := by
  calc
    accumulate 1240594294 4194304 (records 695 input125) 0 = state14_b125 := by
      rw [partition_b125, accumulate_append, edge0_b125, accumulate_append, edge1_b125, accumulate_append, edge2_b125, accumulate_append, edge3_b125, accumulate_append, edge4_b125, accumulate_append, edge5_b125, accumulate_append, edge6_b125, accumulate_append, edge7_b125, accumulate_append, edge8_b125, accumulate_append, edge9_b125, accumulate_append, edge10_b125, accumulate_append, edge11_b125, accumulate_append, edge12_b125, accumulate_append, edge13_b125, edge14_b125]
    _ = mask 4194304 := lastMask_b125

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage125 (q : ℕ) (lo : 1240594294 ≤ q) (hi : q < 1244788598) :
    Reach weight (range 132) 7 q :=
  certificate 1240594294 4194304 695 input125 witnessValid125 witnessCovered125 q lo hi

private def input126 : ℕ := 0x329143413c8d3b311495731132717b0134816b011ca55b01329962d142a152b1146a211031108a19864791bf226a9e9125ae88aae7248153921cc9c11a60e08e2f70455936248b1a92260cc92af644001bc30235d98118ecc08b7661853b3044dd18024e8c1117460cc3930461c98130e4c0187261cbb930e59c9892ae4c41572620a393184dc98a26e4c6927263c83931a3dc9803ae0c21c7060ce3830271c18536e0c19b70604db83006dc18834e0c29a70628cb830e65c18930e0c71770640b3832055c19128e0c8147063ca3831c51c1823cdcc01e6e614eb730c71b98b36dcc49b6e638cb732061b9912edcc19f6c608fb63027db1803ed8c29e6c608f3630279b18b3ad8c39d6c630e3631671b18d36d8c59b6c640d3631a69b19132d8c8196c63ccb631c65b19330d8ca976c650bb63265db1942ad8c1a16a6050b530085a98840d4c3206a61503532079a98f3cd4c71e6a630f3532871a99338d4c91c6a658db53286da99534d4ca1a6a654cb530289a18044d0c3a1686150b430885a18342d0c71f68634fb432279a1903cd0c79e68638f3432675a1913ad0cb1c68654e3432871a19338d0cb9b68654db432e69a19634d0cc196865ccb430091998346ccc123666051b330e89998644ccc2a26661113330689998144ccc5a1666250b331085998e40ccc6a06662d0333267d99923eccc89f6664cf333247999973accca9d66664d333306999804cc8c2256460d2b23029591804ac8c2a46461123230691918248c8c0a46461d1b230c8d918546c8c6226462d13231489918944c8c422646350b231885919140c8c7a06463903232c7d91953ec8ca1f6465cf3232c7991943cc8cc9d64660eb233471919938c8cd1b64664db23089989834cc4c0a6626013313109589874ac4c2a5626112b131291898748c4c3246261523130891898c46c4c5a3626291b13128d898846c4c7226263513131889898b44c4c921626450b132085898f42c4c9a0626490313228189993ac4cd9c62668e3130c9981854cc0c2266060d3303029981804cc0c4a5606212b030e9581864ac0c2a56062d23031291818848c0c3a4606192303188d818b46c0c5236063d13031c89818d44c0c6226064d0b032485819042c0ca206064d0303248181983ec0cc9e60660f3033675819a3ac0c2285e60942f302a1798050bcc4275e61d3af30c9d79854ebcc2275e60d3af31899798b4cbcc6255e64122f31e91798e48bcc6a45e64d1af3248d799146bcc8235e63d1af32889799344bcc9225e65d0af32c85799542bccc205e66cfaf33a79799c3cbccd9e5e6115ae306ad718256b8c0ab5c6015ae310a9718754b8c32a5c61552e308a9718354b8c4a95c61d4ae30ca5718552b8c6285c62d42e314a1718950b8c7275c6353ae3269971924cb8c8a65c64132e32c9571954ab8ca255c64d2ae32e91719648b8caa45c65122e32e8d719646b8caa35c66512e33089719b42b8cd215c67502e33881719b40b8cf1f5c6155ad308ad698356b4c12b5a6055ad300ad698954b4c42a5a61d52d30ca9698554b4c5a95a6294ad312a5698852b4c3a95a6194ad31aa1698a50b4c8275a63d3ad31c9d698d4eb4ca265a64d32d3249969914cb4cba55a6552ad32895699748b4cb245a65522d32891699846b4cba35a66912d33289699844b4ce215a66d0ad33485699d40b4ce205a66d02d33c7d698856b0c3ab586195ac30aad618456b0c1ab5863152c316a9618a54b0c4aa5862152c30ea9618c52b0c5a9586294ac312a5618f50b0c7285863542c318a161924eb0c8a7586413ac31e9d61974cb0cb265865532c3289961974ab0cb255866122c32e91619946b0cc235866d12c33489619944b0cea1586710ac33685619d40b0c72a5663552b318a9599052acc7a9566394ab31aa5598c52acc9285664542b320a159944eacc9a7566493ab3309959974caccb26566652ab33095599a48accca45666122b3368d599a46accca35667512b33889599b44accf21566750ab33e81599e40acc929546454aa320a5518f52a8caa85465142a326a1519250a8cba7546593aa32a9d51944ea8cd265466532a33099519b4aa8cd25546652aa33891519b48a8cd24546751aa3388d519b46a8cea25467d0aa33c85519650a4caa852651429326a149974ea4cb27526553a93349949994ca4cc26526712a933695499a4aa4ce245266d22933a8d499c46a4cf225267512933e8549994ea0cc275067132833699419a4ca0cea5506712a833a91419c48a0cfa3506791a833e89419e44a0d0215067532733899399e4a9ccfa44e67922733e8d399e469cd0214e6811a63428931a04498d0244a6851a53408d29a14690c4bc410f103bc40cf102bc408f101bc404f100bc400f108bb420ed07bb41ced06bb418ed05bb414ed0bba42ce90aba428e909ba424e908ba436e50d39432e50c3943ae10e38436e10fb743cdd103643ed90f36444d510b5446d11134442d112b3448cd11b3444cd133244ac9123244ec5133144ec11330454bd14af450bd13af458b915ae454b9162d456b51e2806ec21b3076cc19b3056cc11b3036cc41ab0f6ac39ab0d6ac31ab1468c4da31268c5d9b1666c559b1964c61931b62c698b1b60c69831f5ec797b1d5ec81731f5cc7973205ac89632158c8d5b2256c91532354c89532652c954b2750ce5dc3b77

private def chunk0_b126 : List Record := records 48 0x54b9162d456b51e2806ec21b3076cc19b3056cc11b3036cc41ab0f6ac39ab0d6ac31ab1468c4da31268c5d9b1666c559b1964c61931b62c698b1b60c69831f5ec797b1d5ec81731f5cc7973205ac89632158c8d5b2256c91532354c89532652c954b2750ce5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b126 : chunk0_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk0_b126 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b126 : accumulate 1244788598 4194304 chunk0_b126 0 = state0_b126 := by
  decide +kernel

private def chunk1_b126 : List Record := records 48 0x20ed07bb41ced06bb418ed05bb414ed0bba42ce90aba428e909ba424e908ba436e50d39432e50c3943ae10e38436e10fb743cdd103643ed90f36444d510b5446d11134442d112b3448cd11b3444cd133244ac9123244ec5133144ec11330454bd14af450bd13af458b915ae4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b126 : chunk1_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk1_b126 state0_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b126 : accumulate 1244788598 4194304 chunk1_b126 state0_b126 = state1_b126 := by
  decide +kernel

private def chunk2_b126 : List Record := records 48 0x1a4aa4ce245266d22933a8d499c46a4cf225267512933e8549994ea0cc275067132833699419a4ca0cea5506712a833a91419c48a0cfa3506791a833e89419e44a0d0215067532733899399e4a9ccfa44e67922733e8d399e469cd0214e6811a63428931a04498d0244a6851a53408d29a14690c4bc410f103bc40cf102bc408f101bc404f100bc400f108bb4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b126 : chunk2_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk2_b126 state1_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b126 : accumulate 1244788598 4194304 chunk2_b126 state1_b126 = state2_b126 := by
  decide +kernel

private def chunk3_b126 : List Record := records 48 0x348d599946accea25667112b33689599e42accea15667d02b33c81599252a8c8a9546414aa31ea5519550a8ca285464d42a324a151974ea8cb27546553aa3289d519a4ca8cca65466132a33695519a4aa8cca55467122a33691519a48a8cea3546711aa3368d519d44a8cfa1546790aa32ca1499550a4ca285264d42932e9d49964ea4caa7526693293329949984ca4ce255266d2a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b126 : chunk3_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk3_b126 state2_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b126 : accumulate 1244788598 4194304 chunk3_b126 state2_b126 = state3_b126 := by
  decide +kernel

private def chunk4_b126 : List Record := records 48 0x1ea1618e50b0c6a85863142c3249d61914eb0c8275863d3ac32e9961964cb0caa65865132c32e9561964ab0cc245865d22c3328d619846b0cda25866912c33289619d42b0ce215866d0ac33a81618e54acc6aa5663152b320a5598f52acc729566354ab318a5599250acc8a85664142b3289d59934eacc9275666132b32e9959964caccca5566612ab33491599948accc245666d1ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b126 : chunk4_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk4_b126 state3_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b126 : accumulate 1244788598 4194304 chunk4_b126 state3_b126 = state4_b126 := by
  decide +kernel

private def chunk5_b126 : List Record := records 48 0x10a5698752b4c3295a63542d314a169904eb4c7a75a6393ad31a9d69944cb4c9a65a64932d3229969974ab4caa55a6512ad32e91699648b4caa45a65122d3308d699746b4cd225a66512d33089699c42b4cda15a6690ad33a81699c40b4cda05a678fad310ad618756b0c32b586155ac308ad618356b0c62a5862d52c314a9618954b0c42a5861d52c318a5618b52b0c529586254ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b126 : chunk5_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk5_b126 state4_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b126 : accumulate 1244788598 4194304 chunk5_b126 state4_b126 = state5_b126 := by
  decide +kernel

private def chunk6_b126 : List Record := records 48 0x6a9718952b8c3a95c6194ae30aa5718c50b8c5a85c62942e312a1718e4eb8c6a75c64d32e3249971914cb8c8265c6592ae32a9571944ab8c9a55c65d22e32c91719548b8ca245c65d1ae32c8d719546b8cca25c66112e33685719a42b8cea05c67102e33681719e3eb8c2ab5a6115ad306ad698256b4c0ab5a6015ad312a9698854b4c3aa5a61952d30aa9698b52b4c5295a6254ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b126 : chunk6_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk6_b126 state5_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b126 : accumulate 1244788598 4194304 chunk6_b126 state5_b126 = state6_b126 := by
  decide +kernel

private def chunk7_b126 : List Record := records 48 0x307d81993cc0cc1e6066ceb033475818450bcc1285e60542f300a179884ebcc3a75e6193af30a9d79844ebcc1a75e63132f31699798c4abcc8245e63d22f31c91798d48bcc9a35e6491af3228d799046bcc7a35e65112f32689799244bccba15e6590af32a85799840bccd9f5e674f2f33879799b3cbcc22b5c60d5ae304ad718156b8c02b5c62152e30ea9718654b8c2aa5c61152e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b126 : chunk7_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk7_b126 state6_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b126 : accumulate 1244788598 4194304 chunk7_b126 state6_b126 = state7_b126 := by
  decide +kernel

private def chunk8_b126 : List Record := records 48 0x188d898b46c4c523626251b13108d898e44c4c6a26263113131689899242c4c8a1626410b131e85899340c4c9206264503133275899b38c4cd1c6261933030a9981844cc0c1a6606053303009981894ac0c4256061d2b030c9581854ac0c5a46062523031091818748c0c324606311b03168d818a46c0c7a26063913031a89818c44c0c9a1606490b032085819440c0c9a0606490303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b126 : chunk8_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk8_b126 state7_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b126 : accumulate 1244788598 4194304 chunk8_b126 state7_b126 = state8_b126 := by
  decide +kernel

private def chunk9_b126 : List Record := records 48 0x9991844ac8c1a5646052b230095918548c8c2246460d23230491918148c8c3a3646191b230a8d918c44c8c5a26462913231289918844c8c6a1646310b232281918f40c8c72064658fb232a7d91943ec8cb9e64658f323287991993ac8cc1d64668e3233271919a36c8cc9b646113313069989814cc4c026626212b130e9589854ac4c2256262523130e91898648c4c2a4626112313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b126 : chunk9_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk9_b126 state8_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b126 : accumulate 1244788598 4194304 chunk9_b126 state8_b126 = state9_b126 := by
  decide +kernel

private def chunk10_b126 : List Record := records 48 0x89a18742d0c2a1686110b430685a18e3ed0c69f68644f3432079a18f3cd0c71e6864ceb432275a19638d0ca9c68650e3432671a19736d0ca9b6865cd3432c69a19832d0cb99686012333068d998246ccc0a36661d13330c89998544ccc2226660d13330289998b42ccc4a1666210b331c81998d40ccc5a06664cfb33247d99913eccc99e66648f3332e7599953acccc9a66660d333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b126 : chunk10_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk10_b126 state9_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b126 : accumulate 1244788598 4194304 chunk10_b126 state9_b126 = state10_b126 := by
  decide +kernel

private def chunk11_b126 : List Record := records 48 0x166db98936dcc7196e640c373225db9833ed8c11f6c604fb63007db1853cd8c11e6c604f3631675b1873ad8c61c6c62ce3631a6db18b36d8c81a6c634d3632265b19032d8c7996c638cb632661b1952ed8ca176c64cbb632855b18342d4c0a16a6010b531081a98640d4c2a06a640f3531e79a98e3cd4c61e6a650e3532671a99238d4cb1b6a650db532a69a99434d4ca996a6051343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b126 : chunk11_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk11_b126 state10_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b126 : accumulate 1244788598 4194304 chunk11_b126 state10_b126 = state11_b126 := by
  decide +kernel

private def chunk12_b126 : List Record := records 48 0x44c199255ec88003786046bb30231d98116ecc30a766089ba30049d18222e8c19872608c3930261c98030e4c3977261cb3931255c9882ae4c414726309b93144dc98d24e4c790726347b930075c18438e0c19c70604e3830a6dc18336e0c09b70600db831069c18534e0c5197061ccb831261c18e2ee0c81670640ab832251c19028e0c79470638a3830479b9803cdcc29d6e618e373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b126 : chunk12_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk12_b126 state11_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b126 : accumulate 1244788598 4194304 chunk12_b126 state11_b126 = state12_b126 := by
  decide +kernel

private def chunk13_b126 : List Record := records 21 0x65228682791a7662292ae62264e2f6026902d602394ab6026532c5a28542a56228d44220622114330c8f237e44d53d224b5d1155ce4902a72439938234c1c11c5ee08ab26c4916352

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b126 : chunk13_b126.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b126 : ℕ := eval% accumulate 1244788598 4194304 chunk13_b126 state12_b126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b126 : accumulate 1244788598 4194304 chunk13_b126 state12_b126 = state13_b126 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b126 :
    records 645 input126 = chunk0_b126 ++ (chunk1_b126 ++ (chunk2_b126 ++ (chunk3_b126 ++ (chunk4_b126 ++ (chunk5_b126 ++ (chunk6_b126 ++ (chunk7_b126 ++ (chunk8_b126 ++ (chunk9_b126 ++ (chunk10_b126 ++ (chunk11_b126 ++ (chunk12_b126 ++ (chunk13_b126))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid126 : (records 645 input126).all (valid 7) = true := by
  rw [partition_b126]
  simp only [List.all_append, valid0_b126, valid1_b126, valid2_b126, valid3_b126, valid4_b126, valid5_b126, valid6_b126, valid7_b126, valid8_b126, valid9_b126, valid10_b126, valid11_b126, valid12_b126, valid13_b126, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b126 : state13_b126 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered126 :
    accumulate 1244788598 4194304 (records 645 input126) 0 = mask 4194304 := by
  calc
    accumulate 1244788598 4194304 (records 645 input126) 0 = state13_b126 := by
      rw [partition_b126, accumulate_append, edge0_b126, accumulate_append, edge1_b126, accumulate_append, edge2_b126, accumulate_append, edge3_b126, accumulate_append, edge4_b126, accumulate_append, edge5_b126, accumulate_append, edge6_b126, accumulate_append, edge7_b126, accumulate_append, edge8_b126, accumulate_append, edge9_b126, accumulate_append, edge10_b126, accumulate_append, edge11_b126, accumulate_append, edge12_b126, edge13_b126]
    _ = mask 4194304 := lastMask_b126

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage126 (q : ℕ) (lo : 1244788598 ≤ q) (hi : q < 1248982902) :
    Reach weight (range 132) 7 q :=
  certificate 1244788598 4194304 645 input126 witnessValid126 witnessCovered126 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1232205686≤q) (hi : q<1248982902) :
    Reach weight (range 132) 7 q := by
  by_cases t123 : q<1236399990
  · exact coverage123 q (by omega) t123
  by_cases t124 : q<1240594294
  · exact coverage124 q (by omega) t124
  by_cases t125 : q<1244788598
  · exact coverage125 q (by omega) t125
  exact coverage126 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
