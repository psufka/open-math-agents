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

private def caps8 : List (List (Option ℕ)) := [[none,(some 118606330),none,none,none,none,none],[none,(some 118603444),(some 118606391),none,none,none,none],[none,(some 118599715),(some 118603563),(some 118606510),none,none,none],[none,(some 118592254),(some 118600063),(some 118603911),(some 118606858),none,none],[none,(some 118581023),(some 118592797),(some 118600606),(some 118604454),(some 118607401),none],[none,(some 118567944),(some 118582189),(some 118593963),(some 118601772),(some 118605620),(some 118608567)],[none,(some 118550559),(some 118570891),(some 118585136),(some 118596910),(some 118604719),(some 118608567)],[none,(some 118521530),(some 118554407),(some 118574739),(some 118588984),(some 118600758),(some 118608567)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 118478850),(some 118529339),(some 118562216),(some 118582548),(some 118596793),(some 118608567)],[none,(some 118432933),(some 118490624),(some 118541113),(some 118573990),(some 118594322),(some 118608567)],[none,(some 118363215),(some 118447178),(some 118504869),(some 118555358),(some 118588235),(some 118608567)],[none,(some 118277665),(some 118383547),(some 118467510),(some 118525201),(some 118575690),(some 118608567)],[none,(some 118192216),(some 118310542),(some 118416424),(some 118500387),(some 118558078),(some 118608567)],[none,(some 118080413),(some 118242705),(some 118361031),(some 118466913),(some 118550876),(some 118608567)],[none,(some 117940361),(some 118138104),(some 118300396),(some 118418722),(some 118524604),(some 118608567)],[none,(some 117762898),(some 118024324),(some 118222067),(some 118384359),(some 118502685),(some 118608567)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 117499908),(some 117868780),(some 118130206),(some 118327949),(some 118490241),(some 118608567)],[none,(some 117184649),(some 117618234),(some 117987106),(some 118248532),(some 118446275),(some 118608567)],[none,(some 116877979),(some 117346941),(some 117780526),(some 118149398),(some 118410824),(some 118608567)],[none,(some 116529557),(some 117075722),(some 117544684),(some 117978269),(some 118347141),(some 118608567)],[none,(some 116202824),(some 116790983),(some 117337148),(some 117806110),(some 118239695),(some 118608567)],[none,(some 115892332),(some 116571696),(some 117159855),(some 117706020),(some 118174982),(some 118608567)],[none,(some 115241981),(some 116325917),(some 117005281),(some 117593440),(some 118139605),(some 118608567)],[none,(some 114483860),(some 115710943),(some 116794879),(some 117474243),(some 118062402),(some 118608567)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 113562211),(some 115030025),(some 116257108),(some 117341044),(some 118020408),(some 118608567)],[none,(some 112594949),(some 114150370),(some 115618184),(some 116845267),(some 117929203),(some 118608567)],[none,(some 111220628),(some 113274313),(some 114829734),(some 116297548),(some 117524631),(some 118608567)],[none,(some 110138374),(some 112304564),(some 114358249),(some 115913670),(some 117381484),(some 118608567)],[none,(some 108833902),(some 111365457),(some 113531647),(some 115585332),(some 117140753),(some 118608567)],[none,(some 107360417),(some 110301716),(some 112833271),(some 114999461),(some 117053146),(some 118608567)],[none,(some 105675020),(some 108915838),(some 111857137),(some 114388692),(some 116554882),(some 118608567)],[none,(some 103996434),(some 107728705),(some 110969523),(some 113910822),(some 116442377),(some 118608567)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 101885017),(some 106162624),(some 109894895),(some 113135713),(some 116077012),(some 118608567)],[none,(some 99944559),(some 104416572),(some 108694179),(some 112426450),(some 115667268),(some 118608567)],[none,(some 97340594),(some 102885858),(some 107357871),(some 111635478),(some 115367749),(some 118608567)],[none,(some 94800212),(some 100581412),(some 106126676),(some 110598689),(some 114876296),(some 118608567)],[none,(some 92256906),(some 98532483),(some 104313683),(some 109858947),(some 114330960),(some 118608567)],[none,(some 90000183),(some 96534513),(some 102810090),(some 108591290),(some 114136554),(some 118608567)],[none,(some 86213365),(some 94472196),(some 101006526),(some 107282103),(some 113063303),(some 118608567)],[none,(some 81454573),(some 91758629),(some 100017460),(some 106551790),(some 112827367),(some 118608567)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 76172282),(some 87235773),(some 97539829),(some 105798660),(some 112332990),(some 118608567)],[none,(some 70989282),(some 82447859),(some 93511350),(some 103815406),(some 112074237),(some 118608567)],[none,(some 65243214),(some 77523612),(some 88982189),(some 100045680),(some 110349736),(some 118608567)],[none,(some 59907009),(some 73502045),(some 85782443),(some 97241020),(some 108304511),(some 118608567)],[none,(some 56155221),(some 70211065),(some 83806101),(some 96086499),(some 107545076),(some 118608567)],[none,(some 50680687),(some 67218712),(some 81274556),(some 94869592),(some 107149990),(some 118608567)],[none,(some 43962304),(some 62139264),(some 78677289),(some 92733133),(some 106328169),(some 118608567)],[none,(some 36307908),(some 56242702),(some 74419662),(some 90957687),(some 105013531),(some 118608567)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 28085801),(some 49902944),(some 69837738),(some 88014698),(some 104552723),(some 118608567)],[none,(some 19668393),(some 42141645),(some 63958788),(some 83893582),(some 102070542),(some 118608567)],[none,(some 12374188),(some 36206418),(some 58679670),(some 80496813),(some 100431607),(some 118608567)],[none,(some 8734005),(some 30551148),(some 54383378),(some 76856630),(some 98673773),(some 118608567)],[none,none,(some 28668799),(some 50485942),(some 74318172),(some 96791424),(some 118608567)],[none,none,(some 20747164),(some 50485942),(some 71604734),(some 96135315),(some 118608567)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 16494383),(some 43220416),(some 69198914),(some 94077986),(some 118608567)],[none,none,(some 10316419),(some 41024964),(some 67750997),(some 93729495),(some 118608567)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,none,(some 36294917),(some 67003462),(some 93729495),(some 118608567)],[none,none,none,(some 26008975),(some 63020950),(some 93729495),(some 118608567)],[none,none,none,(some 17738554),(some 56717520),(some 93729495),(some 118608567)],[none,none,none,(some 14759175),(some 54750529),(some 93729495),(some 118608567)],[none,none,none,(some 11662978),(some 53738141),(some 93729495),(some 118608567)],[none,none,none,(some 1639279),(some 51654332),(some 93729495),(some 118608567)],[none,none,none,none,(some 43714442),(some 93729495),(some 118608567)],[none,none,none,none,(some 31959395),(some 93729495),(some 118608567)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 58198870),(some 118608567)],[none,none,none,none,none,(some 56794052),(some 118608567)],[none,none,none,none,none,(some 53911055),(some 118608567)],[none,none,none,none,none,(some 49398933),(some 118608567)],[none,none,none,none,none,(some 43020539),(some 118608567)],[none,none,none,none,none,(some 41193085),(some 118608567)]]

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
private def input131 : ℕ := 0x248adc08144b9a88b32c9a09532c1a0a24699a0814abd988d44bd989534c5909b44ad90974ca990894cbd88824eb988993eb9888152b5888654ad889750a980a144a980994cb1789f44b570914908892682478fc02409de9224af488ad7846163a222cdc12358dc8108786082bc30611e18024ecc0917660083b3063dd9801eecc38d766146bb31231d98718ecc30c76608bba30859d1832ce8c0947461c9ba31249d18624e8c58f7463473a31839d18b1ce8c09972614c3931655c98d28e4c8137263c9b931c4dc98d26e4c8127263c93931c49c9853ae0c19d70620e3830c71c18936e0c49a70644bb832459c1922ae0c89570640ab832251c1863edcc29f6e60cfb73027db9873cdcc19e6e62ceb731275b9873adcc61c6e628e3731c6db98c36dcc8196e644c3732c5db98040d8c41f6c614fb631679b18a3cd8c49e6c638eb631875b18e38d8c69c6c63cdb632269b19034d8cb186c64cc363008da98444d4c0a26a61d0b531881a98940d4c89f6a640fb532479a9953ad4ca1d6a650e3532e6da99536d4c0236861913430a89a18344d0c1226860513430089a18a42d0c4a1686210b430e85a18c40d0c5a0686290343267da1923ed0c89f6863cfb432679a1923cd0cb1d68654eb432e71a19538d0cc1b68664d3433069a1834accc0a56661123330491998148ccc4236661d1b330c8d998546ccc2236662d13331489998944ccc4226661d13330c89998c42ccc7206665cfb332c7d99953eccca1f6664cfb332e7999963cccca9e66650f3333075999a38cccc9c66664db330a9991844cc8c1a6646053323009991884ac8c325646152b231291918748c8c324646152323188d918b46c8c7226463513231889919240c8c8a064660fb232e7d919a3ac8cc9d6466ce323347191824ec4c0a7626013b130e9989864cc4c2a6626113313149589894ac4c6246262d23131491898848c4c723626351b13168d899044c4c7a26263913131a89899442c4c9a1626490b132e81899540c4c9a062668fb13307d89993cc4cd9d6260d3b03049d81804ec0c4a66061d33030c9981854cc0c6256062d2b031295818c48c0c5a4606292303208d818f46c0c723606351b032489819144c0c8226063d13032c85819542c0ca216064d0b032e81819640c0caa0606510303347d81993ec0ce1d6066ceb0306a9798254bcc0aa5e60152f308a5798352bcc1295e6054af300a5798850bcc3a85e61942f30aa1798450bcc1a85e62d3af3149d79894ebcc4275e61d3af31e99798c4cbcc9255e6452af32095798f4abcc9a45e64522f32091798f48bccaa35e6511af3268d799246bccaa25e65112f33085799940bcce9f5e674f2f306b1718258b8c0ac5c60162e310ad718756b8c32b5c6155ae308ad718356b8c5aa5c62952e312a9718854b8c3aa5c6314ae316a5718a52b8c4a95c63942e31aa1718c50b8c9275c6453ae3209d718f4eb8cb265c65532e3289971934cb8cba55c6592ae32a95719848b8cba45c65922e3328d719846b8cd225c66512e33a85719c42b8cda15c67502e30ab1698458b4c1ac5a60962d302b1698058b4c4ab5a6215ad30ead698656b4c2ab5a6115ad318a9698b54b4c52a5a62552d31aa5698c52b4c5a95a6294ad320a1698f50b4c7285a63542d3249d69914eb4c8275a63d3ad32e9969964cb4caa65a65132d3309569974ab4cc245a65d22d3348d699946b4cc235a66d12d33489699944b4ce215a67902d33a81698b56b0c52b586255ac310ad618756b0c72a5863552c318a9618b54b0c7a9586394ac31aa5618c52b0c9285864542c31ea161944eb0c9a7586493ac3309961974cb0cb26586652ac33095619a48b0cca45866122c3368d619a46b0cca35867512c33889619b44b0cf21586750ac33e81619e40b0c8aa5664152b31ea9598e54acc929566454ab320a5599550acca285664d42b324a159974eaccb27566553ab3289d59994caccc265666d2ab3349559994aacce245666d22b33491599d46acce235666d1ab33a89599f42accf21566554aa328a5519352a8c9295465d42a32ca1519550a8ca28546613aa33699519a4ca8cca6546752aa33895519b4aa8cea45467122a33691519e46a8cea35467d12a33c89519750a4cb28526554293329d49984ea4ce265266d32933499499d4aa4ce255267522933891499f46a4cf235267d12933c8949a042a4cda7506693a83329d419d4ca0ce26506792a833e91419e48a0cfa3506791a834085419f4c9ccf264e67d2a733c95399f489cd0a24e6811273409531a04898d0a34c6852253448d29a24690c63c416f1053c412f1043c40ef1033c40af1023c406f109bb424ed08bb420ed07bb41ced06bb430e90bba42ce90aba428e90eb9438e50db9434e50cb943ee10f3843ae1103743edd0f37442d91036448d511b5444d512b4448d111b4444d1133344acd1233446cd13b244cc9143144ec5143044ec115af454bd14af45ab9162e456b9162d408dd81b7604dd80b7600dd85b6614d984b6610d983b660cd988b5620d587b561cd58ab4628d189b4632cd8c3362ecd8d32636c58d31638c1902f63ebd8f2f640b98fae642b591ac644b1922b646ad92aa648a991aa64ea59329674ee5dc3b77

private def chunk0_b131 : List Record := records 48 0x5ab9162e456b9162d408dd81b7604dd80b7600dd85b6614d984b6610d983b660cd988b5620d587b561cd58ab4628d189b4632cd8c3362ecd8d32636c58d31638c1902f63ebd8f2f640b98fae642b591ac644b1922b646ad92aa648a991aa64ea59329674ee5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b131 : chunk0_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk0_b131 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b131 : accumulate 1265760118 4194304 chunk0_b131 0 = state0_b131 := by
  decide +kernel

private def chunk1_b131 : List Record := records 48 0xaf1023c406f109bb424ed08bb420ed07bb41ced06bb430e90bba42ce90aba428e90eb9438e50db9434e50cb943ee10f3843ae1103743edd0f37442d91036448d511b5444d512b4448d111b4444d1133344acd1233446cd13b244cc9143144ec5143044ec115af454bd14af4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b131 : chunk1_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk1_b131 state0_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b131 : accumulate 1265760118 4194304 chunk1_b131 state0_b131 = state1_b131 := by
  decide +kernel

private def chunk2_b131 : List Record := records 48 0x1750a4cb28526554293329d49984ea4ce265266d32933499499d4aa4ce255267522933891499f46a4cf235267d12933c8949a042a4cda7506693a83329d419d4ca0ce26506792a833e91419e48a0cfa3506791a834085419f4c9ccf264e67d2a733c95399f489cd0a24e6811273409531a04898d0a34c6852253448d29a24690c63c416f1053c412f1043c40ef1033c4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b131 : chunk2_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk2_b131 state1_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b131 : accumulate 1265760118 4194304 chunk2_b131 state1_b131 = state2_b131 := by
  decide +kernel

private def chunk3_b131 : List Record := records 48 0x1ca9599252acc8a9566414ab32aa1599450acc9a85664942b32e9d59964eaccaa7566513ab3329959984caccda5566692ab33295599c48accda45666922b33a8d599c46accda35667512b33e85599e42accaa9546514aa326a5519252a8cba85465942a32aa1519450a8cc275466d32a3349951994ca8cea5546712aa33695519d48a8ce245466d22a33c8d519d46a8cfa25467912a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b131 : chunk3_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk3_b131 state2_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b131 : accumulate 1265760118 4194304 chunk3_b131 state2_b131 = state3_b131 := by
  decide +kernel

private def chunk4_b131 : List Record := records 48 0x328d699846b4cda25a66912d33289699c42b4cf205a67502d316ad618a56b0c4ab586215ac30ead618e54b0c6aa5863152c316a9618f52b0c729586354ac318a5619250b0c8a85863d42c3289d61934eb0c9275866132c32e9961964cb0cca5586612ac33491619948b0cc245866d1ac3348d619946b0cea25867112c33689619e42b0cea15867d02c33c81619154acc82a5663d52b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b131 : chunk4_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk4_b131 state3_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b131 : accumulate 1265760118 4194304 chunk4_b131 state3_b131 = state4_b131 := by
  decide +kernel

private def chunk5_b131 : List Record := records 48 0x3091719748b8cb245c6651ae3308d719a44b8cca25c6750ae33885719b42b8cea05c61562d308b1698358b4c12c5a60562d300b1698956b4c42b5a61d5ad30cad698556b4c22b5a63152d316a9698a54b4c4aa5a6354ad318a5698b52b4c5295a64142d31ea1698e50b4c6a85a6493ad3229d69904eb4c7a75a65d32d32c9969954cb4ca265a6612ad32e95699848b4cba45a6691ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b131 : chunk5_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk5_b131 state4_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b131 : accumulate 1265760118 4194304 chunk5_b131 state4_b131 = state5_b131 := by
  decide +kernel

private def chunk6_b131 : List Record := records 48 0x1e95799348bcc8a45e64122f31e91799546bcca235e64d1af3248d799544bcca225e6610af33281799d3ebcce9e5e60d62e304b1718158b8c02c5c6215ae30ead718656b8c2ab5c6115ae306ad718b54b8c52a5c62552e310a9718754b8c6295c62d4ae314a5718952b8c7285c63542e318a171924eb8c8a75c6413ae31e9d71964cb8caa65c65132e3269971974ab8cb255c6552ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b131 : chunk6_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk6_b131 state5_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b131 : accumulate 1265760118 4194304 chunk6_b131 state5_b131 = state6_b131 := by
  decide +kernel

private def chunk7_b131 : List Record := records 48 0x1891818b48c0c524606411b031e8d818e46c0c6a36064913032289819044c0c7a2606590b032a85819442c0c9a16065d03032c81819540c0ca2060668fb03327d819c3ac0cd9d6060d52f304a9798154bcc02a5e6114af306a5798252bcc0a95e6014af310a1798750bcc3285e61542f308a1798350bcc5a75e6293af3129d79884ebcc3a75e63d32f3189979924abcc8a55e6412af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b131 : chunk7_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk7_b131 state6_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b131 : accumulate 1265760118 4194304 chunk7_b131 state6_b131 = state7_b131 := by
  decide +kernel

private def chunk8_b131 : List Record := records 48 0x2481919140c8cc1f6465cfb23347591993ac8cd9c64668e323049d89814ec4c0276261d33130c9989854cc4c226626292b131295898c48c4c5a46262923131091898e46c4c6a36262d1b132089898f44c4c7226263513132885899342c4c9216265d03132a81899340c4cd1f62660fb133279899b3ac4c1a7606093b03009d81894cc0c3a66061933030a99818c4ac0c5a5606252b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b131 : chunk8_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk8_b131 state7_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b131 : accumulate 1265760118 4194304 chunk8_b131 state7_b131 = state8_b131 := by
  decide +kernel

private def chunk9_b131 : List Record := records 48 0x69599814accc2246660923330291998846ccc3a3666191b330a8d998446ccc5a26662913331289998844ccc3a26661913331885998e40cccb9f66658fb332a7d99943eccc99f6665cf3332c7999953cccca1e66660eb333471999938cccc9b666153323089991834cc8c0a6646013323109591864ac8c2a56462523230e91918648c8c2a4646311b23168d918e44c8c6a2646311323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b131 : chunk9_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk9_b131 state8_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b131 : accumulate 1265760118 4194304 chunk9_b131 state8_b131 = state9_b131 := by
  decide +kernel

private def chunk10_b131 : List Record := records 48 0x1c71b18d38d8c79b6c644d3632069b19630d8c9986c6011b530889a98144d4c3a16a63103531281a9913ed4c81f6a648f3532a75a9943ad4ca1c6a65cdb532a6da98046d0c3226861513430689a18244d0c0a26860113431485a18942d0c4216861d0b431881a18b40d0c5206864cfb43247da1913ed0c79f6864cf3432479a1963ad0ca9d6865ce3432a71a19836d0cc9a68660d343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b131 : chunk10_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk10_b131 state9_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b131 : accumulate 1265760118 4194304 chunk10_b131 state9_b131 = state10_b131 := by
  decide +kernel

private def chunk11_b131 : List Record := records 48 0x1639d18132e4c2987262cab931a51c99026e4c793726389b931a4dc99024e4c7927263893930a75c1833ae0c41c70618e383126dc18934e0c89770648b3832455c1912ae0c81570644a3830c7db9853edcc19f6e604fb730e79b9833cdcc59d6e624eb730e75b98c38dcc51c6e638db73186db99032dcc8986e658bb730081b1883ed8c29f6c62cf3631479b1893cd8c71d6c630eb63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b131 : chunk11_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk11_b131 state10_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b131 : accumulate 1265760118 4194304 chunk11_b131 state10_b131 = state11_b131 := by
  decide +kernel

private def chunk12_b131 : List Record := records 48 0x2a658341448d334102957b311a897b312a698b2136895b212e99532112997b11049d7311327d731102a56b110ca95b112ea1530142895301329962f13e896ae1229211124d048f1f804813bd24495e9115af08c2c744459b8246b1b90210f0c1057860c23c30049d98122ecc0107660c7bb3003dd9871aecc28d7662463b30e31d98618ecc11774610b3a30659d18128e8c3937462493a30c49d18b1ee8c68e7463073a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b131 : chunk12_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk12_b131 state11_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b131 : accumulate 1265760118 4194304 chunk12_b131 state11_b131 = state12_b131 := by
  decide +kernel

private def chunk13_b131 : List Record := records 3 0x4915b810289735116659341

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b131 : chunk13_b131.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b131 : ℕ := eval% accumulate 1265760118 4194304 chunk13_b131 state12_b131

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b131 : accumulate 1265760118 4194304 chunk13_b131 state12_b131 = state13_b131 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b131 :
    records 627 input131 = chunk0_b131 ++ (chunk1_b131 ++ (chunk2_b131 ++ (chunk3_b131 ++ (chunk4_b131 ++ (chunk5_b131 ++ (chunk6_b131 ++ (chunk7_b131 ++ (chunk8_b131 ++ (chunk9_b131 ++ (chunk10_b131 ++ (chunk11_b131 ++ (chunk12_b131 ++ (chunk13_b131))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid131 : (records 627 input131).all (valid 7) = true := by
  rw [partition_b131]
  simp only [List.all_append, valid0_b131, valid1_b131, valid2_b131, valid3_b131, valid4_b131, valid5_b131, valid6_b131, valid7_b131, valid8_b131, valid9_b131, valid10_b131, valid11_b131, valid12_b131, valid13_b131, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b131 : state13_b131 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered131 :
    accumulate 1265760118 4194304 (records 627 input131) 0 = mask 4194304 := by
  calc
    accumulate 1265760118 4194304 (records 627 input131) 0 = state13_b131 := by
      rw [partition_b131, accumulate_append, edge0_b131, accumulate_append, edge1_b131, accumulate_append, edge2_b131, accumulate_append, edge3_b131, accumulate_append, edge4_b131, accumulate_append, edge5_b131, accumulate_append, edge6_b131, accumulate_append, edge7_b131, accumulate_append, edge8_b131, accumulate_append, edge9_b131, accumulate_append, edge10_b131, accumulate_append, edge11_b131, accumulate_append, edge12_b131, edge13_b131]
    _ = mask 4194304 := lastMask_b131

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage131 (q : ℕ) (lo : 1265760118 ≤ q) (hi : q < 1269954422) :
    Reach weight (range 132) 7 q :=
  certificate 1265760118 4194304 627 input131 witnessValid131 witnessCovered131 q lo hi

private def input132 : ℕ := 0x267d6b411c917b21049d7321327d6b1140915b01266221152f108c9a864812be23ebdc11f5edc80097860043c3041de1840cf0c0857860093b30c39d9831cecc18d7661463b30e2dd98626e8c3127463083a31241d18c1ee8c58f7463073a31639d18534e4c11a72614cb931a55c98d28e4c693726449393146dc18936e0c41b70638c3832659c1932ae0c9157064ca3830c7db9833edcc41e6e61cf3730c79b9823cdcc61d6e620eb731c71b98d36dcc61b6e644d3731e69b99232dcc8996e640cb732a5db9942edcc51f6c620fb631679b1893cd8c69d6c640e3631c71b18d38d8c71b6c64ccb632465b19530d8ca186c6011b530289a98044d4c3a16a62d0353247da98f3ed4c99e6a648f3532279a9903cd4cb9d6a658eb532a75a9933ad4cb9c6a650e3532e6da98644d0c2a26860913430289a18a42d0c4a1686210b430e85a18d40d0c620686290343267da1923cd0cb1d68654eb432875a19838d0cb9c68660d343089599834accc125666052b330095998548ccc224666052333128d998846ccc323666151b331689998a44ccc4a2666350b332281998e40ccca1f6665cf333287999993acccc1d66668e333326d99864cc8c2a66460d3323049991814cc8c026646252b23109591854ac8c524646212323188d918a46c8c6a26463113232485919142c8c821646510323248191983ec8cc9e6466ceb233275919b38c8c1a7626093b13029d89804ec4c4a66261d33130c9989894ac4c6246262d23131491898e46c4c6a3626311b132289898f44c4ca216264d0b132485899740c4cb20626510313347d89983ec4cd9d6260143030a9d81844ec0c1a7606093b03029d818a4cc0c4a66061933031895818b4ac0c5256063923031a91818c48c0c5a46063d1b031c8d818d46c0c9226064513032089818f44c0cb21606550b032885819342c0cba06065903032a81819a3ec0cc9f6066cf3033279819c3ac0c12a5e60552f30aa5798452bcc1a95e6094af300a5798950bcc4285e61942f30aa1798450bcc5a75e6293af3129d79884ebcc8265e63d32f31a9979934abcc8a55e6412af32691799248bcc8a45e64122f32c8d799546bcca235e64d1af32e89799544bcca225e6650af33085799a40bcce9f5e6016ae308b1718358b8c12c5c60562e300b1718856b8c3ab5c6195ae308ad718c54b8c5aa5c62952e312a9718854b8c6295c62d4ae314a5719050b8c7a85c63942e31aa1718c50b8c9275c6413ae31e9d71974cb8cb265c65532e3289971934cb8cc255c65d2ae32c95719848b8cba45c6691ae3328d719b44b8cd225c66512e33a85719c42b8cda15c67502e30cb1698558b4c22c5a60d62d304b1698158b4c02c5a6255ad310ad698756b4c32b5a6155ad318a9698b54b4c52a5a6394ad31aa5698c52b4c5a95a6294ad322a1699050b4c7285a63542d3269d69924eb4c8a75a6413ad32e9969964cb4caa65a65132d32e95699848b4cd235a6651ad33889699b44b4cd225a6750ad33885699e40b4c62b5862d5ac314ad618956b0c72a5863552c318a9619052b0c7a9586394ac31aa5619350b0c9285864542c320a1618f50b0caa7586513ac3269d61924eb0cc265865d32c3329561984ab0cd245866522c33091619c46b0cda3586691ac33a89619c44b0cda25867d0ac33c85619f40b0cf205864952b322a9599054acc7aa5664d4ab324a5599152acc8295663d4ab32ca1599550acca285664d42b32e9d59964eaccaa75666932b33099599b4aaccd25566652ab33891599b48accd24566751ab3388d599d44accfa1566790ab32ca5519552a8ca295464d4aa32ea1519650a8caa8546653aa3309d519c4ca8cda65466932a33a95519c4aa8cda55467522a33891519f46a8cf235467d12a33c8951a042a8cc285265d4293349d49994ea4cc275267132933699499d4aa4ce255267522933e8d499e46a4cfa25267912934085499b4ea0cd27506653a833a99419c4ca0cfa5506792a833e91419e48a0cfa35068112834085419f4c9ccf264e67d2a733c95399f489cd0234e6851273408939a04a98d0a44c6812263428d31a14894d1234a6891a4318f105bc414f104bc410f103bc40cf102bc408f10a3b426ed093b422ed083b41eed073b41aed0c3a42ee90b3a42ae90a3a43ae50e39436e50d39432e50fb843ce10eb8440dd0fb743cdd10b6440d91235446d5113544ad11234446d1113444ccd12b3448cd13b244cc9143144ec5143044ec115af454bd14af45ab9162e458b502b7608dd81b7604dd80b7600dd8636616d98536612d9843660ed98935622d5883561ed5873562cd18ab4628d189b4632cd8c33634c98db163ac18e30640bd8faf640b9912d642b5922c646b1912c648ad91ab64aa9922a646a9942964ea59329674ee5dc3b77

private def chunk0_b132 : List Record := records 48 0x58b502b7608dd81b7604dd80b7600dd8636616d98536612d9843660ed98935622d5883561ed5873562cd18ab4628d189b4632cd8c33634c98db163ac18e30640bd8faf640b9912d642b5922c646b1912c648ad91ab64aa9922a646a9942964ea59329674ee5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b132 : chunk0_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk0_b132 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b132 : accumulate 1269954422 4194304 chunk0_b132 0 = state0_b132 := by
  decide +kernel

private def chunk1_b132 : List Record := records 48 0x8f10a3b426ed093b422ed083b41eed073b41aed0c3a42ee90b3a42ae90a3a43ae50e39436e50d39432e50fb843ce10eb8440dd0fb743cdd10b6440d91235446d5113544ad11234446d1113444ccd12b3448cd13b244cc9143144ec5143044ec115af454bd14af45ab9162e4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b132 : chunk1_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk1_b132 state0_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b132 : accumulate 1269954422 4194304 chunk1_b132 state0_b132 = state1_b132 := by
  decide +kernel

private def chunk2_b132 : List Record := records 48 0x349d49994ea4cc275267132933699499d4aa4ce255267522933e8d499e46a4cfa25267912934085499b4ea0cd27506653a833a99419c4ca0cfa5506792a833e91419e48a0cfa35068112834085419f4c9ccf264e67d2a733c95399f489cd0234e6851273408939a04a98d0a44c6812263428d31a14894d1234a6891a4318f105bc414f104bc410f103bc40cf102bc4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b132 : chunk2_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk2_b132 state1_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b132 : accumulate 1269954422 4194304 chunk2_b132 state1_b132 = state2_b132 := by
  decide +kernel

private def chunk3_b132 : List Record := records 48 0x24a5599152acc8295663d4ab32ca1599550acca285664d42b32e9d59964eaccaa75666932b33099599b4aaccd25566652ab33891599b48accd24566751ab3388d599d44accfa1566790ab32ca5519552a8ca295464d4aa32ea1519650a8caa8546653aa3309d519c4ca8cda65466932a33a95519c4aa8cda55467522a33891519f46a8cf235467d12a33c8951a042a8cc285265d4293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b132 : chunk3_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk3_b132 state2_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b132 : accumulate 1269954422 4194304 chunk3_b132 state2_b132 = state3_b132 := by
  decide +kernel

private def chunk4_b132 : List Record := records 48 0x3889699b44b4cd225a6750ad33885699e40b4c62b5862d5ac314ad618956b0c72a5863552c318a9619052b0c7a9586394ac31aa5619350b0c9285864542c320a1618f50b0caa7586513ac3269d61924eb0cc265865d32c3329561984ab0cd245866522c33091619c46b0cda3586691ac33a89619c44b0cda25867d0ac33c85619f40b0cf205864952b322a9599054acc7aa5664d4ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b132 : chunk4_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk4_b132 state3_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b132 : accumulate 1269954422 4194304 chunk4_b132 state3_b132 = state4_b132 := by
  decide +kernel

private def chunk5_b132 : List Record := records 48 0x2c95719848b8cba45c6691ae3328d719b44b8cd225c66512e33a85719c42b8cda15c67502e30cb1698558b4c22c5a60d62d304b1698158b4c02c5a6255ad310ad698756b4c32b5a6155ad318a9698b54b4c52a5a6394ad31aa5698c52b4c5a95a6294ad322a1699050b4c7285a63542d3269d69924eb4c8a75a6413ad32e9969964cb4caa65a65132d32e95699848b4cd235a6651ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b132 : chunk5_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk5_b132 state4_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b132 : accumulate 1269954422 4194304 chunk5_b132 state4_b132 = state5_b132 := by
  decide +kernel

private def chunk6_b132 : List Record := records 48 0x2691799248bcc8a45e64122f32c8d799546bcca235e64d1af32e89799544bcca225e6650af33085799a40bcce9f5e6016ae308b1718358b8c12c5c60562e300b1718856b8c3ab5c6195ae308ad718c54b8c5aa5c62952e312a9718854b8c6295c62d4ae314a5719050b8c7a85c63942e31aa1718c50b8c9275c6413ae31e9d71974cb8cb265c65532e3289971934cb8cc255c65d2ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b132 : chunk6_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk6_b132 state5_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b132 : accumulate 1269954422 4194304 chunk6_b132 state5_b132 = state6_b132 := by
  decide +kernel

private def chunk7_b132 : List Record := records 48 0x1895818b4ac0c5256063923031a91818c48c0c5a46063d1b031c8d818d46c0c9226064513032089818f44c0cb21606550b032885819342c0cba06065903032a81819a3ec0cc9f6066cf3033279819c3ac0c12a5e60552f30aa5798452bcc1a95e6094af300a5798950bcc4285e61942f30aa1798450bcc5a75e6293af3129d79884ebcc8265e63d32f31a9979934abcc8a55e6412af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b132 : chunk7_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk7_b132 state6_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b132 : accumulate 1269954422 4194304 chunk7_b132 state6_b132 = state7_b132 := by
  decide +kernel

private def chunk8_b132 : List Record := records 48 0x188d918a46c8c6a26463113232485919142c8c821646510323248191983ec8cc9e6466ceb233275919b38c8c1a7626093b13029d89804ec4c4a66261d33130c9989894ac4c6246262d23131491898e46c4c6a3626311b132289898f44c4ca216264d0b132485899740c4cb20626510313347d89983ec4cd9d6260143030a9d81844ec0c1a7606093b03029d818a4cc0c4a6606193303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b132 : chunk8_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk8_b132 state7_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b132 : accumulate 1269954422 4194304 chunk8_b132 state7_b132 = state8_b132 := by
  decide +kernel

private def chunk9_b132 : List Record := records 48 0xe85a18d40d0c620686290343267da1923cd0cb1d68654eb432875a19838d0cb9c68660d343089599834accc125666052b330095998548ccc224666052333128d998846ccc323666151b331689998a44ccc4a2666350b332281998e40ccca1f6665cf333287999993acccc1d66668e333326d99864cc8c2a66460d3323049991814cc8c026646252b23109591854ac8c524646212323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b132 : chunk9_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk9_b132 state8_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b132 : accumulate 1269954422 4194304 chunk9_b132 state8_b132 = state9_b132 := by
  decide +kernel

private def chunk10_b132 : List Record := records 48 0x1c71b98d36dcc61b6e644d3731e69b99232dcc8996e640cb732a5db9942edcc51f6c620fb631679b1893cd8c69d6c640e3631c71b18d38d8c71b6c64ccb632465b19530d8ca186c6011b530289a98044d4c3a16a62d0353247da98f3ed4c99e6a648f3532279a9903cd4cb9d6a658eb532a75a9933ad4cb9c6a650e3532e6da98644d0c2a26860913430289a18a42d0c4a1686210b43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b132 : chunk10_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk10_b132 state9_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b132 : accumulate 1269954422 4194304 chunk10_b132 state9_b132 = state10_b132 := by
  decide +kernel

private def chunk11_b132 : List Record := records 48 0x266221152f108c9a864812be23ebdc11f5edc80097860043c3041de1840cf0c0857860093b30c39d9831cecc18d7661463b30e2dd98626e8c3127463083a31241d18c1ee8c58f7463073a31639d18534e4c11a72614cb931a55c98d28e4c693726449393146dc18936e0c41b70638c3832659c1932ae0c9157064ca3830c7db9833edcc41e6e61cf3730c79b9823cdcc61d6e620eb73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b132 : chunk11_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk11_b132 state10_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b132 : accumulate 1269954422 4194304 chunk11_b132 state10_b132 = state11_b132 := by
  decide +kernel

private def chunk12_b132 : List Record := records 5 0x267d6b411c917b21049d7321327d6b1140915b01

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b132 : chunk12_b132.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b132 : ℕ := eval% accumulate 1269954422 4194304 chunk12_b132 state11_b132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b132 : accumulate 1269954422 4194304 chunk12_b132 state11_b132 = state12_b132 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b132 :
    records 581 input132 = chunk0_b132 ++ (chunk1_b132 ++ (chunk2_b132 ++ (chunk3_b132 ++ (chunk4_b132 ++ (chunk5_b132 ++ (chunk6_b132 ++ (chunk7_b132 ++ (chunk8_b132 ++ (chunk9_b132 ++ (chunk10_b132 ++ (chunk11_b132 ++ (chunk12_b132)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid132 : (records 581 input132).all (valid 7) = true := by
  rw [partition_b132]
  simp only [List.all_append, valid0_b132, valid1_b132, valid2_b132, valid3_b132, valid4_b132, valid5_b132, valid6_b132, valid7_b132, valid8_b132, valid9_b132, valid10_b132, valid11_b132, valid12_b132, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b132 : state12_b132 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered132 :
    accumulate 1269954422 4194304 (records 581 input132) 0 = mask 4194304 := by
  calc
    accumulate 1269954422 4194304 (records 581 input132) 0 = state12_b132 := by
      rw [partition_b132, accumulate_append, edge0_b132, accumulate_append, edge1_b132, accumulate_append, edge2_b132, accumulate_append, edge3_b132, accumulate_append, edge4_b132, accumulate_append, edge5_b132, accumulate_append, edge6_b132, accumulate_append, edge7_b132, accumulate_append, edge8_b132, accumulate_append, edge9_b132, accumulate_append, edge10_b132, accumulate_append, edge11_b132, edge12_b132]
    _ = mask 4194304 := lastMask_b132

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage132 (q : ℕ) (lo : 1269954422 ≤ q) (hi : q < 1274148726) :
    Reach weight (range 132) 7 q :=
  certificate 1269954422 4194304 581 input132 witnessValid132 witnessCovered132 q lo hi

private def input133 : ℕ := 0x72656d4402360d050a24cd045a65ac84d215cc451a64ec444285ec04c2954c04fa556bc4f235ab84d208447d23f23ac1c11a62d8942f6240053c30021e1850cf0c013766088bb30c31d9802ee8c1967461c93a31839d18236e4c09b72618cb930a65c98d2ae4c6157263c9b932249c9833ae0c39c7062cdb83146dc18a34e0c81870648bb832655c1912ae0c21f6e60cfb730879b98b3adcc71c6e630db732861b99330dccb176e654bb73285db98a3ed8c49f6c62cf3631279b18d3ad8c61d6c640e3631c71b19236d8c89a6c64ccb632465b18146d4c2226a60113531485a98942d4c91f6a640fb531e7da9933cd4c91e6a640f3532a75a9943ad4ca9c6a65cdb533269a99834d4cc196a60d1b43008da18644d0c2a26860d13430489a18144d0c521686250b431c81a18c40d0c89f6864cf3432479a1963ad0ca9d68660e3433269a1854accc2256660d2b33049599814accc3246661523330491998946ccc423666151b331889998b44ccc522666410b331e85998d42ccc9206663d03332c7d99953ecccb9e66658f3333275999a38cccc9c66668db33326d99814cc8c525646252b230e9591864ac8c2a56462d23231491918848c8c3a46461923231a8d918c46c8c5a3646291b231c89918c44c8c9a1646490b232285919042c8c9a064664fb23307d91993cc8cd9d64668eb23367191824ec4c0a7626013b13149989884cc4c326626312b131295898d48c4c524626411b131a8d899244c4c8a26264113131e89899642c4caa16264d0b132e81899540c4cd1f62664fb133279899c3ac4c028606153b03089d81834ec0c127606053b03009d818a4cc0c4a66062133030e99818d4ac0c625606292b031891818b48c0c8a3606411b031e8d818e46c0c6a36064d13032489819144c0c7a26065d0b032c85819542c0ca216065d03032c81819a3ec0cc9f60670f3033679819a3cc0ce1d6061152f306a9798254bcc0aa5e60152f30aa5798452bcc1a95e6054af300a5798950bcc4285e61d42f30ca1798550bcc6275e62d3af3149d79894ebcc7265e63532f3269579924abcc8255e64d22f32291799746bccb235e6551af3288d799346bccb225e65512f33485799942bccc215e66d02f33481799940bcce9f5e674f2f302b571805ab8c2ac5c61162e306b1718258b8c0ac5c60162e312ad718856b8c32b5c6155ae318a9718b54b8c52a5c62552e31aa5718c52b8c5a95c6294ae320a1718f50b8c7285c63542e3249d71914eb8c8275c63d3ae32e9971964cb8caa65c65132e3309571974ab8cc245c6691ae3328d719846b8cda25c66912e33a85719c42b8cf205c61d62d30cb1698558b4c1ac5a60962d302b1698b56b4c52b5a6255ad310ad698756b4c32b5a63552d318a9698b54b4c52a5a6394ad31aa5698c52b4c5a95a64542d320a1698f50b4c7285a64d3ad3249d69914eb4cba65a65932d32a9969944cb4cc255a66522d33091699a46b4cca35a67112d33a85699f40b4cf205a6315ac316ad618a56b0c4ab5863d52c31ca9618d54b0c62a586414ac31ea5618e52b0c6a95864d42c324a1619150b0c828586593ac32a9d61944eb0c9a75866132c32e99619a4ab0cca5586612ac33491619948b0ce235866d1ac3348d619d44b0ce225866d12c33e85619e42b0cfa05867902c324a9599154acc82a5663d52b326a5599252acc8a9566414ab32ca1599550acca285664d42b32e9d59964eaccaa75666932b33299599c4aaccda5566692ab33891599b48accea3566711ab33c89599d44accb29546554aa328a5519352a8cc285465d42a32ca151994ea8cc275467132a33699519a4ca8cea5546712aa33a91519c48a8cfa3546791aa33e89519e44a8d0215466142932ea1499a4ea4cca7526613a933a99499c4ca4cda6526752a933a91499f46a4cf235267d12934085499c4ea0cda7506693a833a99419f4aa0cf255067d22833c9141a044a0cfa64e67932733e9539a0469cd0a24e6811273429531a04a98d0a44c6812263428d31a14894d1234a6891a4318f105bc414f104bc410f103bc40cf102bc42aed0a3b426ed093b422ed083b41eed0cba430e90bba42ce90aba428e90eb9438e50db9434e50fb843ce10eb8440dd0fb7442d9103644ad51235446d5113544ad11234446d1113444ccd12b3448cd13b244cc9143144ec514b0450c113b0456bd152f452bd16ae458b9162d40add8237606dd8137602dd8037618d985b6614d984b6610d983b6624d588b5620d587b562cd18ab4628d189b4632cd8c33634c98e31636c58eb0638c1902f63ebd902e644b590ad648b191ac644b192ab648ad91ab64aa9922a646a9942964ea59329674ee5dc3b77

private def chunk0_b133 : List Record := records 48 0xadd8237606dd8137602dd8037618d985b6614d984b6610d983b6624d588b5620d587b562cd18ab4628d189b4632cd8c33634c98e31636c58eb0638c1902f63ebd902e644b590ad648b191ac644b192ab648ad91ab64aa9922a646a9942964ea59329674ee5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b133 : chunk0_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk0_b133 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b133 : accumulate 1274148726 4194304 chunk0_b133 0 = state0_b133 := by
  decide +kernel

private def chunk1_b133 : List Record := records 48 0x2aed0a3b426ed093b422ed083b41eed0cba430e90bba42ce90aba428e90eb9438e50db9434e50fb843ce10eb8440dd0fb7442d9103644ad51235446d5113544ad11234446d1113444ccd12b3448cd13b244cc9143144ec514b0450c113b0456bd152f452bd16ae458b9162d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b133 : chunk1_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk1_b133 state0_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b133 : accumulate 1274148726 4194304 chunk1_b133 state0_b133 = state1_b133 := by
  decide +kernel

private def chunk2_b133 : List Record := records 48 0x3e89519e44a8d0215466142932ea1499a4ea4cca7526613a933a99499c4ca4cda6526752a933a91499f46a4cf235267d12934085499c4ea0cda7506693a833a99419f4aa0cf255067d22833c9141a044a0cfa64e67932733e9539a0469cd0a24e6811273429531a04a98d0a44c6812263428d31a14894d1234a6891a4318f105bc414f104bc410f103bc40cf102bc4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b133 : chunk2_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk2_b133 state1_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b133 : accumulate 1274148726 4194304 chunk2_b133 state1_b133 = state2_b133 := by
  decide +kernel

private def chunk3_b133 : List Record := records 48 0x3e85619e42b0cfa05867902c324a9599154acc82a5663d52b326a5599252acc8a9566414ab32ca1599550acca285664d42b32e9d59964eaccaa75666932b33299599c4aaccda5566692ab33891599b48accea3566711ab33c89599d44accb29546554aa328a5519352a8cc285465d42a32ca151994ea8cc275467132a33699519a4ca8cea5546712aa33a91519c48a8cfa3546791aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b133 : chunk3_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk3_b133 state2_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b133 : accumulate 1274148726 4194304 chunk3_b133 state2_b133 = state3_b133 := by
  decide +kernel

private def chunk4_b133 : List Record := records 48 0x249d69914eb4cba65a65932d32a9969944cb4cc255a66522d33091699a46b4cca35a67112d33a85699f40b4cf205a6315ac316ad618a56b0c4ab5863d52c31ca9618d54b0c62a586414ac31ea5618e52b0c6a95864d42c324a1619150b0c828586593ac32a9d61944eb0c9a75866132c32e99619a4ab0cca5586612ac33491619948b0ce235866d1ac3348d619d44b0ce225866d12c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b133 : chunk4_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk4_b133 state3_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b133 : accumulate 1274148726 4194304 chunk4_b133 state3_b133 = state4_b133 := by
  decide +kernel

private def chunk5_b133 : List Record := records 48 0x20a1718f50b8c7285c63542e3249d71914eb8c8275c63d3ae32e9971964cb8caa65c65132e3309571974ab8cc245c6691ae3328d719846b8cda25c66912e33a85719c42b8cf205c61d62d30cb1698558b4c1ac5a60962d302b1698b56b4c52b5a6255ad310ad698756b4c32b5a63552d318a9698b54b4c52a5a6394ad31aa5698c52b4c5a95a64542d320a1698f50b4c7285a64d3ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b133 : chunk5_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk5_b133 state4_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b133 : accumulate 1274148726 4194304 chunk5_b133 state4_b133 = state5_b133 := by
  decide +kernel

private def chunk6_b133 : List Record := records 48 0xca1798550bcc6275e62d3af3149d79894ebcc7265e63532f3269579924abcc8255e64d22f32291799746bccb235e6551af3288d799346bccb225e65512f33485799942bccc215e66d02f33481799940bcce9f5e674f2f302b571805ab8c2ac5c61162e306b1718258b8c0ac5c60162e312ad718856b8c32b5c6155ae318a9718b54b8c52a5c62552e31aa5718c52b8c5a95c6294ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b133 : chunk6_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk6_b133 state5_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b133 : accumulate 1274148726 4194304 chunk6_b133 state5_b133 = state6_b133 := by
  decide +kernel

private def chunk7_b133 : List Record := records 48 0x89d81834ec0c127606053b03009d818a4cc0c4a66062133030e99818d4ac0c625606292b031891818b48c0c8a3606411b031e8d818e46c0c6a36064d13032489819144c0c7a26065d0b032c85819542c0ca216065d03032c81819a3ec0cc9f60670f3033679819a3cc0ce1d6061152f306a9798254bcc0aa5e60152f30aa5798452bcc1a95e6054af300a5798950bcc4285e61d42f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b133 : chunk7_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk7_b133 state6_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b133 : accumulate 1274148726 4194304 chunk7_b133 state6_b133 = state7_b133 := by
  decide +kernel

private def chunk8_b133 : List Record := records 48 0x1491918848c8c3a46461923231a8d918c46c8c5a3646291b231c89918c44c8c9a1646490b232285919042c8c9a064664fb23307d91993cc8cd9d64668eb23367191824ec4c0a7626013b13149989884cc4c326626312b131295898d48c4c524626411b131a8d899244c4c8a26264113131e89899642c4caa16264d0b132e81899540c4cd1f62664fb133279899c3ac4c028606153b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b133 : chunk8_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk8_b133 state7_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b133 : accumulate 1274148726 4194304 chunk8_b133 state7_b133 = state8_b133 := by
  decide +kernel

private def chunk9_b133 : List Record := records 48 0x489a18144d0c521686250b431c81a18c40d0c89f6864cf3432479a1963ad0ca9d68660e3433269a1854accc2256660d2b33049599814accc3246661523330491998946ccc423666151b331889998b44ccc522666410b331e85998d42ccc9206663d03332c7d99953ecccb9e66658f3333275999a38cccc9c66668db33326d99814cc8c525646252b230e9591864ac8c2a56462d2323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b133 : chunk9_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk9_b133 state8_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b133 : accumulate 1274148726 4194304 chunk9_b133 state8_b133 = state9_b133 := by
  decide +kernel

private def chunk10_b133 : List Record := records 48 0x2655c1912ae0c21f6e60cfb730879b98b3adcc71c6e630db732861b99330dccb176e654bb73285db98a3ed8c49f6c62cf3631279b18d3ad8c61d6c640e3631c71b19236d8c89a6c64ccb632465b18146d4c2226a60113531485a98942d4c91f6a640fb531e7da9933cd4c91e6a640f3532a75a9943ad4ca9c6a65cdb533269a99834d4cc196a60d1b43008da18644d0c2a26860d1343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b133 : chunk10_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk10_b133 state9_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b133 : accumulate 1274148726 4194304 chunk10_b133 state9_b133 = state10_b133 := by
  decide +kernel

private def chunk11_b133 : List Record := records 40 0x72656d4402360d050a24cd045a65ac84d215cc451a64ec444285ec04c2954c04fa556bc4f235ab84d208447d23f23ac1c11a62d8942f6240053c30021e1850cf0c013766088bb30c31d9802ee8c1967461c93a31839d18236e4c09b72618cb930a65c98d2ae4c6157263c9b932249c9833ae0c39c7062cdb83146dc18a34e0c81870648bb83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b133 : chunk11_b133.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b133 : ℕ := eval% accumulate 1274148726 4194304 chunk11_b133 state10_b133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b133 : accumulate 1274148726 4194304 chunk11_b133 state10_b133 = state11_b133 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b133 :
    records 568 input133 = chunk0_b133 ++ (chunk1_b133 ++ (chunk2_b133 ++ (chunk3_b133 ++ (chunk4_b133 ++ (chunk5_b133 ++ (chunk6_b133 ++ (chunk7_b133 ++ (chunk8_b133 ++ (chunk9_b133 ++ (chunk10_b133 ++ (chunk11_b133))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid133 : (records 568 input133).all (valid 7) = true := by
  rw [partition_b133]
  simp only [List.all_append, valid0_b133, valid1_b133, valid2_b133, valid3_b133, valid4_b133, valid5_b133, valid6_b133, valid7_b133, valid8_b133, valid9_b133, valid10_b133, valid11_b133, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b133 : state11_b133 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered133 :
    accumulate 1274148726 4194304 (records 568 input133) 0 = mask 4194304 := by
  calc
    accumulate 1274148726 4194304 (records 568 input133) 0 = state11_b133 := by
      rw [partition_b133, accumulate_append, edge0_b133, accumulate_append, edge1_b133, accumulate_append, edge2_b133, accumulate_append, edge3_b133, accumulate_append, edge4_b133, accumulate_append, edge5_b133, accumulate_append, edge6_b133, accumulate_append, edge7_b133, accumulate_append, edge8_b133, accumulate_append, edge9_b133, accumulate_append, edge10_b133, edge11_b133]
    _ = mask 4194304 := lastMask_b133

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage133 (q : ℕ) (lo : 1274148726 ≤ q) (hi : q < 1278343030) :
    Reach weight (range 132) 7 q :=
  certificate 1274148726 4194304 568 input133 witnessValid133 witnessCovered133 q lo hi

private def input134 : ℕ := 0xc1e498b400a599b5138954341226593311c95732106a16b210ca96b0140995af1489d42f13e8d6ae142995ae11ab1f11668d89230684918b22041de1850cf0c186786048bb30c41d9821eecc31674608b3a30259d1862ae8c195746209ba30e49d18a20e8c31a72608d3930269c98832e4c59772638b3931a55c98e28e4c79272604fb83007dc1813ce0c39d70634d3831669c19130e0c8187064cb3830c7db9893cdcc59d6e644d3731e69b99430dcc9186e658bb73285db9952cdcc1a06c6090363107db1893cd8c89c6c648db63226db19434d8ca996c64ccb632e61b19630d8ca186c6091b53028da98046d4c2226a6210b530e85a98b40d4c99f6a644fb532679a9923cd4cb1d6a660e3532c71a99834d4c1236861d13430c89a18544d0c5a1686290b431c81a18c40d0c99f68648fb432679a1923cd0cb1d68654eb433071a19936d0cc1b6860533330a9599834accc0256661d23330891998348ccc124666052333108d998546ccc6226662d13331489998f42ccc7216664503332081998f40cccb9f66654fb332e7999963ccccd1d66664eb333075999a38cccc9c66668db33009d91874cc8c3266460d3323169591894ac8c3a5646192b231691918948c8c424646351b23188d919044c8c7a26463913232485919142c8cb20646550323327d919a3cc8cc1e64670eb233675919b38c8c227626093b13029d89894cc4c4266261933131895898e48c4c6a46263123131691898a48c4c823626391b131a8d899244c4c8a26264113131e89899542c4ca216264d0b132e81899640c4caa0626510313347d89993ec4cd9e62668f31302a1818050c0c327606153b03089d81824ec0c0a7606293303129981884cc0c725606352b031895818e48c0c6a4606451b03208d818e46c0c9a26064913032289819742c0caa16066103032e81819a3ec0ce1e6066cf30300ad798554bcc22a5e60d52f304a9798154bcc3295e6114af302a5798a50bcc4a85e62142f30ca1798c4ebcc5a75e6293af3129d79914cbcc8265e63d32f32695799448bcc9a45e64922f32e8d799546bcca235e66112f32e89799942bccc215e66d02f33281799e3ebcc1ad5c6096ae302b571805ab8c32c5c61562e308b1718358b8c12c5c60562e300b1718a56b8c4ab5c6215ae30ead718656b8c2ab5c63152e316a9718a54b8c7295c6354ae318a5718b52b8c5295c64542e320a1718f50b8c7285c63542e3269d71924eb8c8a75c6413ae32e9971964cb8caa65c65132e3309571974ab8cc245c6691ae3328d719c44b8cda25c66912e33a85719f40b8cf205c62162d30eb1698658b4c2ac5a61162d306b1698258b4c0ac5a62d5ad314ad698956b4c42b5a61d5ad31ca9698d54b4c62a5a62d52d31ca5698d52b4c6295a64942d322a1699050b4c7a85a6513ad3269d69924eb4c8a75a65d32d32c9969954cb4cca55a6612ad33291699848b4cda35a6691ad3328d699c44b4cda25a6750ad33e81699e40b4c6ab586315ac316ad618a56b0c82a5863d52c31ca9618d54b0c8a9586414ac31ea5618e52b0c6a95864d42c324a1619150b0cb27586553ac3289d61934eb0cc26586692ac33295619a48b0cca4586711ac3368d619d44b0ce225867d0ac33c85619f40b0cf205864d52b324a9599154acc82a5663d52b326a5599252acc8a95665d42b32ca1599550acca28566613ab32e9d59964eaccd265666532b33895599b4aaccea45667122b33a8d599c46accfa25667912b32ea5519652a8caa95466142a32ea1519a4ea8cca7546613aa33899519b4ca8cea5546712aa33a91519f46a8cf235467d12a33c8951a042a8cc28526693a93329d499d4ca4ce265266d32933a95499e48a4cea45267d1a933c8d49a042a4ce275066d3a83349d419d4ca0cfa5506792a833e91419e48a0d0225067d32733c9939a0469cd0a24e6811273429531a04a98d0a44c6812263448d31a14698d1244a6852253448d29a24690c33d41cf106bc418f105bc414f104bc410f103bc40cf10b3b42aed0a3b426ed093b422ed083b41eed0cba430e90bba42ce90aba43ae50e39436e50d3943ee10f38440dd10b6440d912b5448d511b5444d512b4448d111b444ccd12b3448cd143244ec91332450c513b1452c1143044ec115af454bd14af45ab9162e458b5033760add8237606dd8137602dd8037618d985b6614d984b6610d983b6624d588b5620d58b3462ad18a34632cd8c33636c98d32638c58db163ac18e30640bd90ae640b9912d642b5922c646b1912c64aad922b646ad92aa648a9942964ea59329674ee5dc3b77

private def chunk0_b134 : List Record := records 48 0x58b5033760add8237606dd8137602dd8037618d985b6614d984b6610d983b6624d588b5620d58b3462ad18a34632cd8c33636c98d32638c58db163ac18e30640bd90ae640b9912d642b5922c646b1912c64aad922b646ad92aa648a9942964ea59329674ee5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b134 : chunk0_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk0_b134 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b134 : accumulate 1278343030 4194304 chunk0_b134 0 = state0_b134 := by
  decide +kernel

private def chunk1_b134 : List Record := records 48 0x10f103bc40cf10b3b42aed0a3b426ed093b422ed083b41eed0cba430e90bba42ce90aba43ae50e39436e50d3943ee10f38440dd10b6440d912b5448d511b5444d512b4448d111b444ccd12b3448cd143244ec91332450c513b1452c1143044ec115af454bd14af45ab9162e4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b134 : chunk1_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk1_b134 state0_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b134 : accumulate 1278343030 4194304 chunk1_b134 state0_b134 = state1_b134 := by
  decide +kernel

private def chunk2_b134 : List Record := records 48 0x1f46a8cf235467d12a33c8951a042a8cc28526693a93329d499d4ca4ce265266d32933a95499e48a4cea45267d1a933c8d49a042a4ce275066d3a83349d419d4ca0cfa5506792a833e91419e48a0d0225067d32733c9939a0469cd0a24e6811273429531a04a98d0a44c6812263448d31a14698d1244a6852253448d29a24690c33d41cf106bc418f105bc414f104bc4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b134 : chunk2_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk2_b134 state1_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b134 : accumulate 1278343030 4194304 chunk2_b134 state1_b134 = state2_b134 := by
  decide +kernel

private def chunk3_b134 : List Record := records 48 0x3491619948b0ce235866d1ac33a89619c44b0cfa1586790ac33e81619e40b0c9aa5664952b322a9599054acc7aa5664d4ab324a5599152accba85665942b32aa1599450accc275665d3ab32c9d599a4caccca6566712ab33695599d48acce24566751ab3388d599f44accf225665d4aa32ca5519552a8cc285465d42a3349d51994ea8cc275467132a33699519d4aa8ce255467522a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b134 : chunk3_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk3_b134 state2_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b134 : accumulate 1278343030 4194304 chunk3_b134 state2_b134 = state3_b134 := by
  decide +kernel

private def chunk4_b134 : List Record := records 48 0x1aa5698c52b4c9285a64542d320a1698f50b4ca275a64d3ad3249d69914eb4cba65a65932d32a9969994ab4cc255a66522d33091699b46b4cd235a6651ad33889699b44b4cea15a67d02d33c81698d56b0c62b5862d5ac314ad619054b0c7aa5863952c31aa9619152b0c8295863d4ac31ca5618d52b0c9a85864942c322a161964eb0caa7586513ac3269d61984cb0cd25586652ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b134 : chunk4_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk4_b134 state3_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b134 : accumulate 1278343030 4194304 chunk4_b134 state3_b134 = state4_b134 := by
  decide +kernel

private def chunk5_b134 : List Record := records 48 0x14a9718e52b8c6a95c6314ae316a5718a52b8c8a85c64142e31ea1718e50b8c6a85c64d3ae3249d71914eb8c8275c65d32e32c9971954cb8ca265c6612ae32e95719848b8cd235c6651ae33889719b44b8cd225c6750ae33e81719e40b8c42c5a61d62d30cb1698558b4c22c5a60d62d304b1698158b4c5ab5a6295ad312ad698856b4c3ab5a63952d31aa9698c54b4c5aa5a6394ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b134 : chunk5_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk5_b134 state4_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b134 : accumulate 1278343030 4194304 chunk5_b134 state4_b134 = state5_b134 := by
  decide +kernel

private def chunk6_b134 : List Record := records 48 0x2a9798652bcc2295e6054af314a1798950bcc4285e61942f3189d798b4ebcc5275e6253af3229979904cbcc7a65e64d2af32891799348bcc9245e65d1af32a8d799446bccc225e65d12f33285799842bccda05e66502f33c7d79835ab8c12d5c6056ae300b5718658b8c2ac5c61162e306b1718258b8c0ac5c60162e314ad718956b8c42b5c61d5ae30cad718556b8c62a5c62d52e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b134 : chunk6_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk6_b134 state5_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b134 : accumulate 1278343030 4194304 chunk6_b134 state5_b134 = state6_b134 := by
  decide +kernel

private def chunk7_b134 : List Record := records 48 0x2489899144c4c8226263d13132a85899442c4c9a16265d03132c81899540c4ca2062668fb13327d899b3cc4cd1e62605430300a181864ec0c2a7606113b03049d81814ec0c5266062533031099818e4ac0c6a5606312b031c91818d48c0c8a3606411b031c8d819344c0c9226064513032e85819542c0cc206065d0303347d819c3cc0cd9e606015af30aa9798454bcc1aa5e60952f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b134 : chunk7_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk7_b134 state6_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b134 : accumulate 1278343030 4194304 chunk7_b134 state6_b134 = state7_b134 := by
  decide +kernel

private def chunk8_b134 : List Record := records 48 0x2c79999a3acccc9d66660eb333471999938cccd1b666013b230e9991864cc8c1a66462d2b23129591874ac8c3256462d23231291918848c8c6a3646311b232089918f44c8c722646490b232285919640c8caa064664fb23347991983cc8ce1d6466ceb23367191844ec4c127626053b13129989884cc4c326626312b131c91898d48c4c6246262d23131491899046c4c723626351b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b134 : chunk8_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk8_b134 state7_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b134 : accumulate 1278343030 4194304 chunk8_b134 state7_b134 = state8_b134 := by
  decide +kernel

private def chunk9_b134 : List Record := records 48 0x1681a9933ed4c89f6a64cf3532479a9963ad4cc1c6a658e3533069a98246d0c3a26861913430a89a18b42d0c5216863903431881a1933ed0c91f6864cf3432479a1963ad0ca9d68660e343326da19836d0c0a6666152b33069599804accc3a46661123330691998248ccc0a4666211b330a8d998c44ccc5a26662913331e85998e42ccc8a06664103331e8199973eccca9f6665cf333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b134 : chunk9_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk9_b134 state8_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b134 : accumulate 1278343030 4194304 chunk9_b134 state8_b134 = state9_b134 := by
  decide +kernel

private def chunk10_b134 : List Record := records 48 0x1441d18634e4c11a72604d3931065c98b2ee4c71672634ab931c51c98f24e4c09f70600fb830279c1873ae0c69a7062cd3832261c19030e0c99670618fb731279b98b3adcc89a6e63cd3732861b99230dccb176e650bb732a59b98340d8c1206c620fb631279b19138d8c91b6c644db632869b19532d8c9996c65cc3632c61b19430d8c1236a6051b53008da98444d4c4216a61d0b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b134 : chunk10_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk10_b134 state9_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b134 : accumulate 1278343030 4194304 chunk10_b134 state9_b134 = state10_b134 := by
  decide +kernel

private def chunk11_b134 : List Record := records 28 0x183c93168014b336a2712a868244cb2662392ae6420d42d6421952d6028132b5e2913a85e27d1ad5c28532b5c23563e22cd1b12460d09231644083bc30a19e1830cf0c0917661883b3043dd9862ce8c11674604b3a30c55d1832ae8c4137461c93a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b134 : chunk11_b134.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b134 : ℕ := eval% accumulate 1278343030 4194304 chunk11_b134 state10_b134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b134 : accumulate 1278343030 4194304 chunk11_b134 state10_b134 = state11_b134 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b134 :
    records 556 input134 = chunk0_b134 ++ (chunk1_b134 ++ (chunk2_b134 ++ (chunk3_b134 ++ (chunk4_b134 ++ (chunk5_b134 ++ (chunk6_b134 ++ (chunk7_b134 ++ (chunk8_b134 ++ (chunk9_b134 ++ (chunk10_b134 ++ (chunk11_b134))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid134 : (records 556 input134).all (valid 7) = true := by
  rw [partition_b134]
  simp only [List.all_append, valid0_b134, valid1_b134, valid2_b134, valid3_b134, valid4_b134, valid5_b134, valid6_b134, valid7_b134, valid8_b134, valid9_b134, valid10_b134, valid11_b134, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b134 : state11_b134 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered134 :
    accumulate 1278343030 4194304 (records 556 input134) 0 = mask 4194304 := by
  calc
    accumulate 1278343030 4194304 (records 556 input134) 0 = state11_b134 := by
      rw [partition_b134, accumulate_append, edge0_b134, accumulate_append, edge1_b134, accumulate_append, edge2_b134, accumulate_append, edge3_b134, accumulate_append, edge4_b134, accumulate_append, edge5_b134, accumulate_append, edge6_b134, accumulate_append, edge7_b134, accumulate_append, edge8_b134, accumulate_append, edge9_b134, accumulate_append, edge10_b134, edge11_b134]
    _ = mask 4194304 := lastMask_b134

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage134 (q : ℕ) (lo : 1278343030 ≤ q) (hi : q < 1282537334) :
    Reach weight (range 132) 7 q :=
  certificate 1278343030 4194304 556 input134 witnessValid134 witnessCovered134 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1265760118≤q) (hi : q<1282537334) :
    Reach weight (range 132) 7 q := by
  by_cases t131 : q<1269954422
  · exact coverage131 q (by omega) t131
  by_cases t132 : q<1274148726
  · exact coverage132 q (by omega) t132
  by_cases t133 : q<1278343030
  · exact coverage133 q (by omega) t133
  exact coverage134 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
