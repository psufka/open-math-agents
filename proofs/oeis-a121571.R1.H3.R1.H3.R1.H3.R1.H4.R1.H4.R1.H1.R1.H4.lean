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

private def caps8 : List (List (Option ℕ)) := [[none,(some 135383546),none,none,none,none,none],[none,(some 135380660),(some 135383607),none,none,none,none],[none,(some 135376931),(some 135380779),(some 135383726),none,none,none],[none,(some 135369470),(some 135377279),(some 135381127),(some 135384074),none,none],[none,(some 135358239),(some 135370013),(some 135377822),(some 135381670),(some 135384617),none],[none,(some 135345160),(some 135359405),(some 135371179),(some 135378988),(some 135382836),(some 135385783)],[none,(some 135327775),(some 135348107),(some 135362352),(some 135374126),(some 135381935),(some 135385783)],[none,(some 135298746),(some 135331623),(some 135351955),(some 135366200),(some 135377974),(some 135385783)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 135256066),(some 135306555),(some 135339432),(some 135359764),(some 135374009),(some 135385783)],[none,(some 135210149),(some 135267840),(some 135318329),(some 135351206),(some 135371538),(some 135385783)],[none,(some 135140431),(some 135224394),(some 135282085),(some 135332574),(some 135365451),(some 135385783)],[none,(some 135054881),(some 135160763),(some 135244726),(some 135302417),(some 135352906),(some 135385783)],[none,(some 134969432),(some 135087758),(some 135193640),(some 135277603),(some 135335294),(some 135385783)],[none,(some 134857629),(some 135019921),(some 135138247),(some 135244129),(some 135328092),(some 135385783)],[none,(some 134717577),(some 134915320),(some 135077612),(some 135195938),(some 135301820),(some 135385783)],[none,(some 134540114),(some 134801540),(some 134999283),(some 135161575),(some 135279901),(some 135385783)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 134277124),(some 134645996),(some 134907422),(some 135105165),(some 135267457),(some 135385783)],[none,(some 133961865),(some 134395450),(some 134764322),(some 135025748),(some 135223491),(some 135385783)],[none,(some 133655195),(some 134124157),(some 134557742),(some 134926614),(some 135188040),(some 135385783)],[none,(some 133306773),(some 133852938),(some 134321900),(some 134755485),(some 135124357),(some 135385783)],[none,(some 132980040),(some 133568199),(some 134114364),(some 134583326),(some 135016911),(some 135385783)],[none,(some 132669548),(some 133348912),(some 133937071),(some 134483236),(some 134952198),(some 135385783)],[none,(some 132019197),(some 133103133),(some 133782497),(some 134370656),(some 134916821),(some 135385783)],[none,(some 131261076),(some 132488159),(some 133572095),(some 134251459),(some 134839618),(some 135385783)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 130339427),(some 131807241),(some 133034324),(some 134118260),(some 134797624),(some 135385783)],[none,(some 129372165),(some 130927586),(some 132395400),(some 133622483),(some 134706419),(some 135385783)],[none,(some 127997844),(some 130051529),(some 131606950),(some 133074764),(some 134301847),(some 135385783)],[none,(some 126915590),(some 129081780),(some 131135465),(some 132690886),(some 134158700),(some 135385783)],[none,(some 125611118),(some 128142673),(some 130308863),(some 132362548),(some 133917969),(some 135385783)],[none,(some 124137633),(some 127078932),(some 129610487),(some 131776677),(some 133830362),(some 135385783)],[none,(some 122452236),(some 125693054),(some 128634353),(some 131165908),(some 133332098),(some 135385783)],[none,(some 120773650),(some 124505921),(some 127746739),(some 130688038),(some 133219593),(some 135385783)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 118662233),(some 122939840),(some 126672111),(some 129912929),(some 132854228),(some 135385783)],[none,(some 116721775),(some 121193788),(some 125471395),(some 129203666),(some 132444484),(some 135385783)],[none,(some 114117810),(some 119663074),(some 124135087),(some 128412694),(some 132144965),(some 135385783)],[none,(some 111577428),(some 117358628),(some 122903892),(some 127375905),(some 131653512),(some 135385783)],[none,(some 109034122),(some 115309699),(some 121090899),(some 126636163),(some 131108176),(some 135385783)],[none,(some 106777399),(some 113311729),(some 119587306),(some 125368506),(some 130913770),(some 135385783)],[none,(some 102990581),(some 111249412),(some 117783742),(some 124059319),(some 129840519),(some 135385783)],[none,(some 98231789),(some 108535845),(some 116794676),(some 123329006),(some 129604583),(some 135385783)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 92949498),(some 104012989),(some 114317045),(some 122575876),(some 129110206),(some 135385783)],[none,(some 87766498),(some 99225075),(some 110288566),(some 120592622),(some 128851453),(some 135385783)],[none,(some 82020430),(some 94300828),(some 105759405),(some 116822896),(some 127126952),(some 135385783)],[none,(some 76684225),(some 90279261),(some 102559659),(some 114018236),(some 125081727),(some 135385783)],[none,(some 72932437),(some 86988281),(some 100583317),(some 112863715),(some 124322292),(some 135385783)],[none,(some 67457903),(some 83995928),(some 98051772),(some 111646808),(some 123927206),(some 135385783)],[none,(some 60739520),(some 78916480),(some 95454505),(some 109510349),(some 123105385),(some 135385783)],[none,(some 53085124),(some 73019918),(some 91196878),(some 107734903),(some 121790747),(some 135385783)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 44863017),(some 66680160),(some 86614954),(some 104791914),(some 121329939),(some 135385783)],[none,(some 36445609),(some 58918861),(some 80736004),(some 100670798),(some 118847758),(some 135385783)],[none,(some 28453053),(some 52983634),(some 75456886),(some 97274029),(some 117208823),(some 135385783)],[none,(some 20651515),(some 46630013),(some 71160594),(some 93633846),(some 115450989),(some 135385783)],[none,(some 13860276),(some 40586309),(some 66564807),(some 91095388),(some 113568640),(some 135385783)],[none,(some 4968874),(some 35677419),(some 62403452),(some 88381950),(some 112912531),(some 135385783)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 27442126),(some 58150671),(some 84876704),(some 110855202),(some 135385783)],[none,none,(some 14960732),(some 51972707),(some 82681252),(some 109407285),(some 135385783)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 1960264),(some 40939230),(some 77951205),(some 108659750),(some 135385783)],[none,none,none,(some 28686297),(some 67665263),(some 104677238),(some 135385783)],[none,none,none,(some 19403488),(some 59394842),(some 98373808),(some 135385783)],[none,none,none,(some 14340300),(some 56415463),(some 96406817),(some 135385783)],[none,none,none,(some 11238545),(some 53319266),(some 95394429),(some 135385783)],[none,none,none,(some 1214846),(some 51229899),(some 93310620),(some 135385783)],[none,none,none,none,(some 43290009),(some 93305062),(some 135385783)],[none,none,none,none,(some 31836494),(some 93305062),(some 135385783)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 4772963),(some 66587478),(some 126997175)],[none,none,none,none,(some 485148),(some 65182660),(some 126997175)],[none,none,none,none,none,(some 62299663),(some 126997175)],[none,none,none,none,none,(some 57787541),(some 126997175)],[none,none,none,none,none,(some 51409147),(some 126997175)],[none,none,none,none,none,(some 41027438),(some 126997175)]]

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
private def input135 : ℕ := 0x30f247c228c2e72234b326c24cab26820d42c6824cbb26623d2ad6428d2a66423d22d622790ae602813aa5e2894295e2792ac5a244b4522686191f41048f228044d53f236a5f10f5af489317249d4b9228cdc11962e08bb36c4619b523cc5a90414f0c18a7860843c30a1de1840cf0c0137660093b30a45d98222ecc110766187bb30c35d98818ecc39674610b3a3164dd18a26e8c592746387ba30871c98338e4c11c72604e3930a6dc98c30e4c697726489b930c75c18838e0c79970634cb831865c19030e0c9977064cb3832855c1873edcc31f6e620f3730c79b99134dcc0216c61103630081b18c3ed8c51f6c640eb631e75b19238d8c79c6c658cb632665b19630d8c1236a61d13530489a98c42d4c4a16a63903531a81a98c40d4c89f6a64cf3532479a9963ad4ca1d6a660e3532e71a99934d4c0256860523430091a18646d0c2236860d1b43008da18744d0c3226861513431881a1943ed0c99f68648fb433075a1963ad0cc9b68664d343029999864accc2a56660d2b331091998748ccc2a46662d1b33108d998746ccc3236663113331689998a44ccc7216664d03331e8199963eccca9f6665cf3332c7999993acccc1d66668e3333271999a36ccc0276461d3323089991834cc8c5a5646252b231891918848c8c723646351b23188d919044c8c7a26463913231a89919242c8c8a1646590323347d91993ec8cc1f64668f3233279919b3ac8c028626153b13089d89834ec4c127626013b131499898a4ac4c7246263523131891898b48c4c8a36263d1b131c8d898d46c4c9226264513132089899742c4ca216265d03132c81899540c4cd1f62664fb133679899c3ac4c1a860605430300a181874ec0c327606153b03069d81824ec0c6266062d3303149981894cc0c426606392b031a95818c4ac0c624606491b03228d819046c0c7a36064913032289819742c0cb21606550b032885819840c0cba060668fb033879819b3cc0c02b5e61552f308a9798354bcc12a5e60552f30ca5798352bcc0a95e62942f312a1798850bcc6a75e6313af3169d798a4ebcc9265e64132f31e9979934abcc9255e65522f32891799348bcc9245e65d1af32a8d799446bccc225e6690af33285799c40bccda05e66902f33c7d79845ab8c12d5c6056ae300b5718758b8c32c5c61562e308b1718358b8c12c5c60562e316ad718a56b8c4ab5c6215ae30ead718e54b8c6aa5c63152e316a9718a54b8c7295c6354ae318a5718b52b8c8a85c64142e31ea1718e50b8c9a75c6493ae3229d71974cb8cb265c65532e33095719948b8cd235c6651ae33889719b44b8cea15c67d02e33c81718858b4c3ac5a61962d30ab1698458b4c5ab5a6295ad312ad698856b4c72a5a63552d318a9698b54b4c7a95a6394ad31aa5698c52b4c9285a64542d320a1698f50b4ca275a64d3ad3249d69984cb4cba65a65932d3329569984ab4cd245a66522d33091699b46b4cd235a67512d33889699b44b4cf215a6750ad33e81699e40b4c72b586355ac318ad618b56b0c52b5864152c31ea9618e54b0c6aa586494ac322a5619052b0c7a9586394ac326a1619250b0c8a85865d3ac32c9d61944eb0cca65866132c3349561994ab0cda45866922c33291619c46b0cda35867512c33889619f42b0cf215867d02c326a9599254acc8aa566514ab326a5599252accba85665942b32aa1599450accc275665d3ab33699599a4caccca6566712ab33695599d48acce245666d22b33a8d599f44accf225665d4aa32ca5519452a8cc285465d42a3349d51994ea8cc275467532a33899519b4ca8cea55467522a33e8d519e46a8cfa2546810aa332a1499850a4cd27526653a933a99499c4ca4cda6526792a933a95499f48a4cf245267d1a933c8d49a042a4ce275066d3a833c99419d4ca0cfa5506792a833e91419e48a0d0225067d32733c9939a1469cd0234e6851273429531a04a98d0a44c6812263448d31a24894d1234a6891a430cf5073c41af1063c416f1053c412f1043c40ef1033c42ced0abb428ed09bb424ed08bb420ed07bb434e90cba430e90bba42ce90aba43ae50e39436e50fb843ce110b7440dd10b6440d912b5448d511b5444d5133444ad11234446d1133344acd1233450c913b2452c5143144ec51530452c1143044ec1162f456bd152f452bd16ae458b9003860cdd82b7608dd81b7604dd80b761ad98636616d98536612d98935622d58bb462cd18ab4628d18cb3630cd8db2634c98e31636c58eb0638c1902f642b9902e644b590ad648b191ac64aad922b646ad92aa648a9942964ea59329674ee5dc3b77

private def chunk0_b135 : List Record := records 48 0x52bd16ae458b9003860cdd82b7608dd81b7604dd80b761ad98636616d98536612d98935622d58bb462cd18ab4628d18cb3630cd8db2634c98e31636c58eb0638c1902f642b9902e644b590ad648b191ac64aad922b646ad92aa648a9942964ea59329674ee5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b135 : chunk0_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk0_b135 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b135 : accumulate 1282537334 4194304 chunk0_b135 0 = state0_b135 := by
  decide +kernel

private def chunk1_b135 : List Record := records 48 0xef1033c42ced0abb428ed09bb424ed08bb420ed07bb434e90cba430e90bba42ce90aba43ae50e39436e50fb843ce110b7440dd10b6440d912b5448d511b5444d5133444ad11234446d1133344acd1233450c913b2452c5143144ec51530452c1143044ec1162f456bd152f4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b135 : chunk1_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk1_b135 state0_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b135 : accumulate 1282537334 4194304 chunk1_b135 state0_b135 = state1_b135 := by
  decide +kernel

private def chunk2_b135 : List Record := records 48 0x3e8d519e46a8cfa2546810aa332a1499850a4cd27526653a933a99499c4ca4cda6526792a933a95499f48a4cf245267d1a933c8d49a042a4ce275066d3a833c99419d4ca0cfa5506792a833e91419e48a0d0225067d32733c9939a1469cd0234e6851273429531a04a98d0a44c6812263448d31a24894d1234a6891a430cf5073c41af1063c416f1053c412f1043c4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b135 : chunk2_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk2_b135 state1_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b135 : accumulate 1282537334 4194304 chunk2_b135 state1_b135 = state2_b135 := by
  decide +kernel

private def chunk3_b135 : List Record := records 48 0x349561994ab0cda45866922c33291619c46b0cda35867512c33889619f42b0cf215867d02c326a9599254acc8aa566514ab326a5599252accba85665942b32aa1599450accc275665d3ab33699599a4caccca6566712ab33695599d48acce245666d22b33a8d599f44accf225665d4aa32ca5519452a8cc285465d42a3349d51994ea8cc275467532a33899519b4ca8cea55467522a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b135 : chunk3_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk3_b135 state2_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b135 : accumulate 1282537334 4194304 chunk3_b135 state2_b135 = state3_b135 := by
  decide +kernel

private def chunk4_b135 : List Record := records 48 0x1aa5698c52b4c9285a64542d320a1698f50b4ca275a64d3ad3249d69984cb4cba65a65932d3329569984ab4cd245a66522d33091699b46b4cd235a67512d33889699b44b4cf215a6750ad33e81699e40b4c72b586355ac318ad618b56b0c52b5864152c31ea9618e54b0c6aa586494ac322a5619052b0c7a9586394ac326a1619250b0c8a85865d3ac32c9d61944eb0cca65866132c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b135 : chunk4_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk4_b135 state3_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b135 : accumulate 1282537334 4194304 chunk4_b135 state3_b135 = state4_b135 := by
  decide +kernel

private def chunk5_b135 : List Record := records 48 0x16ad718a56b8c4ab5c6215ae30ead718e54b8c6aa5c63152e316a9718a54b8c7295c6354ae318a5718b52b8c8a85c64142e31ea1718e50b8c9a75c6493ae3229d71974cb8cb265c65532e33095719948b8cd235c6651ae33889719b44b8cea15c67d02e33c81718858b4c3ac5a61962d30ab1698458b4c5ab5a6295ad312ad698856b4c72a5a63552d318a9698b54b4c7a95a6394ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b135 : chunk5_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk5_b135 state4_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b135 : accumulate 1282537334 4194304 chunk5_b135 state4_b135 = state5_b135 := by
  decide +kernel

private def chunk6_b135 : List Record := records 48 0x3879819b3cc0c02b5e61552f308a9798354bcc12a5e60552f30ca5798352bcc0a95e62942f312a1798850bcc6a75e6313af3169d798a4ebcc9265e64132f31e9979934abcc9255e65522f32891799348bcc9245e65d1af32a8d799446bccc225e6690af33285799c40bccda05e66902f33c7d79845ab8c12d5c6056ae300b5718758b8c32c5c61562e308b1718358b8c12c5c60562e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b135 : chunk6_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk6_b135 state5_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b135 : accumulate 1282537334 4194304 chunk6_b135 state5_b135 = state6_b135 := by
  decide +kernel

private def chunk7_b135 : List Record := records 48 0x1891898b48c4c8a36263d1b131c8d898d46c4c9226264513132089899742c4ca216265d03132c81899540c4cd1f62664fb133679899c3ac4c1a860605430300a181874ec0c327606153b03069d81824ec0c6266062d3303149981894cc0c426606392b031a95818c4ac0c624606491b03228d819046c0c7a36064913032289819742c0cb21606550b032885819840c0cba060668fb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b135 : chunk7_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk7_b135 state6_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b135 : accumulate 1282537334 4194304 chunk7_b135 state6_b135 = state7_b135 := by
  decide +kernel

private def chunk8_b135 : List Record := records 48 0x1689998a44ccc7216664d03331e8199963eccca9f6665cf3332c7999993acccc1d66668e3333271999a36ccc0276461d3323089991834cc8c5a5646252b231891918848c8c723646351b23188d919044c8c7a26463913231a89919242c8c8a1646590323347d91993ec8cc1f64668f3233279919b3ac8c028626153b13089d89834ec4c127626013b131499898a4ac4c724626352313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b135 : chunk8_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk8_b135 state7_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b135 : accumulate 1282537334 4194304 chunk8_b135 state7_b135 = state8_b135 := by
  decide +kernel

private def chunk9_b135 : List Record := records 48 0x2665b19630d8c1236a61d13530489a98c42d4c4a16a63903531a81a98c40d4c89f6a64cf3532479a9963ad4ca1d6a660e3532e71a99934d4c0256860523430091a18646d0c2236860d1b43008da18744d0c3226861513431881a1943ed0c99f68648fb433075a1963ad0cc9b68664d343029999864accc2a56660d2b331091998748ccc2a46662d1b33108d998746ccc323666311333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b135 : chunk9_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk9_b135 state8_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b135 : accumulate 1282537334 4194304 chunk9_b135 state8_b135 = state9_b135 := by
  decide +kernel

private def chunk10_b135 : List Record := records 48 0xa1de1840cf0c0137660093b30a45d98222ecc110766187bb30c35d98818ecc39674610b3a3164dd18a26e8c592746387ba30871c98338e4c11c72604e3930a6dc98c30e4c697726489b930c75c18838e0c79970634cb831865c19030e0c9977064cb3832855c1873edcc31f6e620f3730c79b99134dcc0216c61103630081b18c3ed8c51f6c640eb631e75b19238d8c79c6c658cb63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b135 : chunk10_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk10_b135 state9_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b135 : accumulate 1282537334 4194304 chunk10_b135 state9_b135 = state10_b135 := by
  decide +kernel

private def chunk11_b135 : List Record := records 30 0x30f247c228c2e72234b326c24cab26820d42c6824cbb26623d2ad6428d2a66423d22d622790ae602813aa5e2894295e2792ac5a244b4522686191f41048f228044d53f236a5f10f5af489317249d4b9228cdc11962e08bb36c4619b523cc5a90414f0c18a7860843c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b135 : chunk11_b135.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b135 : ℕ := eval% accumulate 1282537334 4194304 chunk11_b135 state10_b135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b135 : accumulate 1282537334 4194304 chunk11_b135 state10_b135 = state11_b135 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b135 :
    records 558 input135 = chunk0_b135 ++ (chunk1_b135 ++ (chunk2_b135 ++ (chunk3_b135 ++ (chunk4_b135 ++ (chunk5_b135 ++ (chunk6_b135 ++ (chunk7_b135 ++ (chunk8_b135 ++ (chunk9_b135 ++ (chunk10_b135 ++ (chunk11_b135))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid135 : (records 558 input135).all (valid 7) = true := by
  rw [partition_b135]
  simp only [List.all_append, valid0_b135, valid1_b135, valid2_b135, valid3_b135, valid4_b135, valid5_b135, valid6_b135, valid7_b135, valid8_b135, valid9_b135, valid10_b135, valid11_b135, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b135 : state11_b135 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered135 :
    accumulate 1282537334 4194304 (records 558 input135) 0 = mask 4194304 := by
  calc
    accumulate 1282537334 4194304 (records 558 input135) 0 = state11_b135 := by
      rw [partition_b135, accumulate_append, edge0_b135, accumulate_append, edge1_b135, accumulate_append, edge2_b135, accumulate_append, edge3_b135, accumulate_append, edge4_b135, accumulate_append, edge5_b135, accumulate_append, edge6_b135, accumulate_append, edge7_b135, accumulate_append, edge8_b135, accumulate_append, edge9_b135, accumulate_append, edge10_b135, edge11_b135]
    _ = mask 4194304 := lastMask_b135

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage135 (q : ℕ) (lo : 1282537334 ≤ q) (hi : q < 1286731638) :
    Reach weight (range 132) 7 q :=
  certificate 1282537334 4194304 558 input135 witnessValid135 witnessCovered135 q lo hi

private def input136 : ℕ := 0x38fad6e248bb16a260caf6825502e682452ac6824cbb26622d32d66238f3164274f2d6423152b6227d3a9622750af6025d4ac5e22c7c622256291e43048fa67e43563e244a5e10c6cdc912e6e49963624ac199285cc880037a6000bd30829e18214f0c1877861093b30e41d9881aecc58c76610bba3025dd1852ce8c19674618aba3144dd18c24e8c01d72610e3930671c98138e4c29b72620d3930c65c98532e4c59872634bb931c55c98f28e4c7937260cfb83027dc1803ce0c39d70618eb831871c18a38e0c41c70630db83166dc18936e0c81970650ab830a7db9893cdcc41e6e640e3731e6db99530dccb176e654bb730285b18042d8c2206c6090363187db18b3ed8c51f6c62cf3631a75b19238d8c79c6c648db632669b19432d8cb186c60123530a8da98446d4c1a36a6051b53008da98844d4c3a26a61513531285a98e40d4ca1f6a64cfb53227da9943cd4cc1b6a664d3530295a18348d0c1246860523430c8da18546d0c2236860d1b431089a18744d0c3226861513431c85a18c42d0c5216864103431e81a18e40d0cb1f6864cfb432c79a1953cd0c99e68668db43326da19836d0c226666093333029999864accc1a56662523331091998548ccc2246662d1b33148d998846ccc3a36663513331489999142ccc9206664503332c7d99983ccccb9e66668eb333275999a38ccc127646053b23129991864cc8c6256462d2b23149591894ac8c4256463123231491918d46c8c8a26464113231e89918d44c8ca21646490b232c81919540c8cd1f64664fb233279919c3ac8cd9d64609431302a1898050c4c2a7626113b13049d89814ec4c0276262533131c95898d4ac4c625626352313228d899046c4c7a3626391b132689899244c4c8a26265d0b132c85899542c4ca216265d0313347d899c3cc4cd9e62611430306a1818250c0c0a8606014303109d81874ec0c2a76060d3b031899818e4ac0c6256064123031e91818d48c0c8236063d1b032889819244c0cba1606590b032a85819c3ec0cd9f60670f3033679818256bcc0ab5e6015af30ca9798554bcc1aa5e60952f302a9798852bcc3a95e6194af308a5798b50bcc5285e62542f310a1798e4ebcc6a75e6313af3169d79924cbcc8a65e64132f31e9979944abcc9a55e6492af32a91799448bcc9a45e65d1af32c8d799546bcca235e66112f33485799942bcce205e66d02f33c7d79845ab8c1ad5c6096ae302b571805ab8c32c5c61562e308b1718358b8c5ab5c6295ae312ad718856b8c72a5c63552e318a9718b54b8c7295c6354ae318a5719250b8c8a85c64142e31ea171944eb8c9a75c6493ae3229d71974cb8cb265c6652ae33095719948b8cc245c66d1ae3348d719946b8ce225c66d12e33a85719f40b8cf205c62562d310b1698758b4c32c5a61562d308b1698c56b4c5ab5a6295ad312ad698856b4c72a5a63552d318a9699052b4c7a95a6394ad31aa5699250b4c8a85a64142d32c9d69954eb4ca275a64d3ad3309969974cb4cd255a6652ad33095699a48b4cca45a66122d3388d699b46b4cd235a67512d33889699b44b4cfa15a6790ad33e81699e40b4c72b586355ac318ad618b56b0c8aa5864152c31ea9618e54b0c6aa586494ac322a5619052b0c7a95864d42c324a161974eb0cb27586553ac3289d61994cb0cc265866d2ac3349561994ab0cda45866922c33a8d619c46b0cda35867512c33e85619e42b0c9aa5664952b322a9599452acc9a9566494ab32ea1599650accaa85665142b3309d599b4caccca6566752ab33895599b4aaccea45667122b33691599d46accfa25667912b32ea5519652a8caa9546514aa330a1519a4ea8cca75467532a33899519b4ca8cea55467922a33e8d519e46a8d02154665429330a1499b4ea4cd27526653a933a99499c4ca4cf255267d22933c91499f46a4cf23526810a933a9d419c4ea0cda75067d32833c99419f4aa0cf255067d2283408d41a144a0d0225067d32733c9939a0489cd0a34e6811a73428939a14a98d0254c6852263448d31a24894d1234a621ea077a819ea057a811ea037a809ea017a801ea0e78835e20c7882de20a78825e2087881de21776859da1576851da1376849da1176841da1a74865d2187485dd21674875ca1c7286dca1f70879c2216e881ba216c881b2256a891aa236a899a22568891a2236889d9a26668959a286489d9229628a18a27628a98229608a18227608b17a2b5e8a97a2d5c8b1723d502e1803860cdd82b7608dd81b7604dd80b761ad98636616d98536612d989b5624d588b562ed18b3462ad18cb3630cd8db2634c98e3163ac18e30642bd902f642b9912d642b5922c646b192ab648ad92aa650a593a9674ee5dc3b77

private def chunk0_b136 : List Record := records 48 0xb17a2b5e8a97a2d5c8b1723d502e1803860cdd82b7608dd81b7604dd80b761ad98636616d98536612d989b5624d588b562ed18b3462ad18cb3630cd8db2634c98e3163ac18e30642bd902f642b9912d642b5922c646b192ab648ad92aa650a593a9674ee5dc3b77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b136 : chunk0_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk0_b136 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b136 : accumulate 1286731638 4194304 chunk0_b136 0 = state0_b136 := by
  decide +kernel

private def chunk1_b136 : List Record := records 48 0x1af1063c416f1053c412f1043c40ef10bbb42ced0abb428ed09bb424ed08bb420ed0d3a432e90c3a42ee90b3a43ae50e39436e50fb843ce110b7440dd10b6440d912b5448d511b544cd112b4448d111b444ecd133344acd143244ec914b1450c513b1454c114b0450c113b04

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b136 : chunk1_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk1_b136 state0_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b136 : accumulate 1286731638 4194304 chunk1_b136 state0_b136 = state1_b136 := by
  decide +kernel

private def chunk2_b136 : List Record := records 48 0xf23546810aa332a1499850a4cda7526693a93329d499d4ca4ce26526792a933e91499e48a4cfa3526791a934085499d4ea0ce275066d3a833e99419e4ca0cfa5506792a833e9141a046a0d0a25068112833e99399e4c9cd0244e6851a73408d39a1449cd0a54c6812a63429131a24698d1244a6891a5310f503bd40cf502bd408f501bd404f500bd400f5073c4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b136 : chunk2_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk2_b136 state1_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b136 : accumulate 1286731638 4194304 chunk2_b136 state1_b136 = state2_b136 := by
  decide +kernel

private def chunk3_b136 : List Record := records 48 0x329961984cb0cda5586692ac33295619b48b0cd24586751ac3388d619b46b0cea25867d0ac33c85619354acc92a5664552b328a5599352acc9295665d42b32ca1599550acca28566613ab3369959994caccea5566712ab33695599d48acce245666d22b33a8d599f44accf225665d4aa32ca5519552a8ca295466142a3349d51994ea8cea65467132a33699519d4aa8cf245467d1aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b136 : chunk3_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk3_b136 state2_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b136 : accumulate 1286731638 4194304 chunk3_b136 state2_b136 = state3_b136 := by
  decide +kernel

private def chunk4_b136 : List Record := records 48 0x20a5698f52b4c7295a6354ad324a1699150b4c8285a6593ad32a9d69944eb4c9a75a66132d32e99699a4ab4cca55a6612ad33491699948b4cc245a6711ad3368d699a46b4cea25a67112d33689699f42b4cf215a67d02d33c81698e56b0c6ab586315ac316ad619154b0c82a5863d52c31ca9618d54b0c929586454ac320a5618f52b0c9a85864942c32e9d61964eb0caa7586513ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b136 : chunk4_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk4_b136 state3_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b136 : accumulate 1286731638 4194304 chunk4_b136 state3_b136 = state4_b136 := by
  decide +kernel

private def chunk5_b136 : List Record := records 48 0x6b1718b56b8c52b5c6255ae310ad718e54b8c6aa5c63152e316a9718e52b8c6a95c6314ae324a1719150b8c8285c63d42e3289d71934eb8c9275c6453ae32e9971964cb8cca55c6612ae33291719848b8cda35c6691ae3328d719c44b8cda25c6750ae33e81719e40b8c4ac5a62162d30eb1698658b4c2ac5a61162d318ad698b56b4c52b5a6255ad310ad698e54b4c6aa5a63152d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b136 : chunk5_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk5_b136 state4_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b136 : accumulate 1286731638 4194304 chunk5_b136 state4_b136 = state5_b136 := by
  decide +kernel

private def chunk6_b136 : List Record := records 48 0x4ad798156bcc02b5e61952f30aa9798354bcc12a5e60552f310a5798752bcc3295e6114af316a1798a50bcc4a85e62142f31c9d798d4ebcc6275e62d3af3249979914cbcc8265e63d32f3289579934abcc9255e65522f32891799348bccba35e6591af32a8d799446bccc225e6690af33285799c40bccda05e678faf308b571835ab8c12d5c6056ae300b5718658b8c2ac5c61162e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b136 : chunk6_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk6_b136 state5_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b136 : accumulate 1286731638 4194304 chunk6_b136 state5_b136 = state6_b136 := by
  decide +kernel

private def chunk7_b136 : List Record := records 48 0x29d89804ec4c4a6626392b131a95898c4ac4c6a4626451b13208d898f46c4c7236264d13132489899144c4cba1626590b132a85899442c4cba062668fb133879899b3cc4c2286060d430304a1818150c0c028606213b030e9d81854ec0c1a76063133031c95818c4ac0c8246063d23031a91819046c0c7a36065113032489819742c0cb21606550b03387d819b3ec0ce1e6066cf303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b136 : chunk7_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk7_b136 state6_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b136 : accumulate 1286731638 4194304 chunk7_b136 state6_b136 = state7_b136 := by
  decide +kernel

private def chunk8_b136 : List Record := records 48 0xa91998448ccc5a3666291b33108d998746ccc6a26662913332285999240ccc8a066658fb33307999973ccccd1d66664eb33347199824ec8c0a76462533230c99918c4ac8c5a5646292b23129591884ac8c6246462923231a8d919144c8c8226463d13231a89919442c8c9216465903232a81919a3ec8cc9f64664f3233875919b3ac8c12862605431300a189854ec4c227626093b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b136 : chunk8_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk8_b136 state7_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b136 : accumulate 1286731638 4194304 chunk8_b136 state7_b136 = state8_b136 := by
  decide +kernel

private def chunk9_b136 : List Record := records 48 0x88da98346d4c0a36a6011b531089a98744d4c2a26a6250b531c81a9943ed4c99f6a644fb532879a99836d4cc9a6a6052b430691a18248d0c0a4686191b430a8da18446d0c1a36862113430e89a18644d0c2a2686390b431885a18a42d0c8206863d03431c81a1963ed0c99f68658f3432a79a1933cd0cd1b68664db43306da1844cccc1266660533330c9599834accc4a4666212333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b136 : chunk9_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk9_b136 state8_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b136 : accumulate 1286731638 4194304 chunk9_b136 state8_b136 = state9_b136 := by
  decide +kernel

private def chunk10_b136 : List Record := records 48 0x271c98536e4c41a72618cb930a65c98b30e4c69772638ab931e51c98f26e4c19f70604fb830079c1873ae0c31d70630e3831471c18838e0c61b7062cdb83126dc19032e0ca1570614fb731279b9883cdcc81c6e63cdb732a61b9962edcca976e6050b630085b18440d8c1206c630fb63167db18a3ed8c59e6c634eb632471b18f38d8c91b6c64cd3632865b19630d8c0246a6151b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b136 : chunk10_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk10_b136 state9_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b136 : accumulate 1286731638 4194304 chunk10_b136 state9_b136 = state10_b136 := by
  decide +kernel

private def chunk11_b136 : List Record := records 43 0x71f5adc491762d44c195ed04aa05cd048a558d0499764cc45a65acc471e62c84e9e5ac8462a56c44fa752c44ea15ec04ba958bc458f8c444ac523c86091f4cfc86ac7c4894bc218d9b9225cdc932c6c495833250b9910006f4c0017a61053c30429e1830ef0c2127661c83b31035d98b18ecc21774604bba30a59d1832ce8c315746289ba31849d1803ae4c21c7260ce393

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b136 : chunk11_b136.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b136 : ℕ := eval% accumulate 1286731638 4194304 chunk11_b136 state10_b136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b136 : accumulate 1286731638 4194304 chunk11_b136 state10_b136 = state11_b136 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b136 :
    records 571 input136 = chunk0_b136 ++ (chunk1_b136 ++ (chunk2_b136 ++ (chunk3_b136 ++ (chunk4_b136 ++ (chunk5_b136 ++ (chunk6_b136 ++ (chunk7_b136 ++ (chunk8_b136 ++ (chunk9_b136 ++ (chunk10_b136 ++ (chunk11_b136))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid136 : (records 571 input136).all (valid 7) = true := by
  rw [partition_b136]
  simp only [List.all_append, valid0_b136, valid1_b136, valid2_b136, valid3_b136, valid4_b136, valid5_b136, valid6_b136, valid7_b136, valid8_b136, valid9_b136, valid10_b136, valid11_b136, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b136 : state11_b136 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered136 :
    accumulate 1286731638 4194304 (records 571 input136) 0 = mask 4194304 := by
  calc
    accumulate 1286731638 4194304 (records 571 input136) 0 = state11_b136 := by
      rw [partition_b136, accumulate_append, edge0_b136, accumulate_append, edge1_b136, accumulate_append, edge2_b136, accumulate_append, edge3_b136, accumulate_append, edge4_b136, accumulate_append, edge5_b136, accumulate_append, edge6_b136, accumulate_append, edge7_b136, accumulate_append, edge8_b136, accumulate_append, edge9_b136, accumulate_append, edge10_b136, edge11_b136]
    _ = mask 4194304 := lastMask_b136

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage136 (q : ℕ) (lo : 1286731638 ≤ q) (hi : q < 1290925942) :
    Reach weight (range 132) 7 q :=
  certificate 1286731638 4194304 571 input136 witnessValid136 witnessCovered136 q lo hi

private def input137 : ℕ := 0x288a582250e2876274fa57224d0ab702111316824d12d682392306428512a642651af6021952e5e27d12d5c26932c5c2691c1234a1f91e52f490aa74429b38246b5c1126adc8d326e4a173220e25e18412f0c1937660093b31039d98918ecc29774604bba30c59d1842ce8c31574614aba3164dd18926e8c592746347ba3183dd1813ae4c09c72614db931069c98a32e4c79672634ab932251c99028e4c29f7060cfb83027dc1813ce0c39d7062ce3831e69c18f32e0c91870644c3831e61c1942ae0c51f6e628f3731279b99236dcc81b6e63cdb732e61b99630dcc0a16c60d0363147db18e3cd8c69e6c640eb632671b19138d8c81c6c64cdb632c69b19534d8ca1a6c65ccb632865b19730d8c0256a60523530a8da98446d4c1236a6051b530e89a98b42d4c6a06a6310353267da9963cd4ca9e6a660eb532a75a99934d4c1a5686052b430891a18348d0c1246861d1b430a8da18446d0c1a3686091b431089a18744d0c322686390b431885a19040d0c7a06863903432c7da1973cd0cc1d68664e343326da1844cccc1a6666053333009999874accc325666152b33089599834accc4a46662123330e91998548ccc6236662d1b33148d998946ccc4236663913331a89998b44ccc9216663d0b333475999b38ccc1a7646053b23129991874cc8c326646312b231695918a4ac8c6246462d23231491918f46c8c6a36464913232289918f44c8c9a16465d03232c81919540c8cd1f64664fb233875918350c4c12862605431300a189874ec4c327626153b13089d89834ec4c127626313313169989894cc4c426626392b131895898d48c4c923626451b13208d898f46c4c9a26264913132289899742c4cb21626550b132885899840c4cba062668fb133879899b3cc4c02960611430302a1818050c0c4a7606213b030e9d81864ec0c2a7606113b031899818a4cc0c8256063d2b031c95819048c0c7a4606352303268d819146c0c8236063d1b032a89819444c0c9a26065d0b032c85819542c0cca0606610303387d819d3cc0ce1e6066cf30306ad798256bcc0ab5e6015af310a9798754bcc32a5e61552f306a9798254bcc4a95e6214af30ea5798552bcc6285e62942f312a1798850bcc7275e6353af3189d798f4cbccaa55e6512af32695799648bccaa45e65122f32691799746bccaa35e66112f33685799a42bccca15e67102f33681799e3ebcc2ad5c6116ae306b571825ab8c0ad5c6016ae310b1718758b8c32c5c61562e308b1718358b8c62b5c62d5ae314ad718956b8c42b5c63952e31aa9718c54b8c8295c63d4ae31ca5718d52b8c6295c64942e322a1719050b8c7a85c6513ae3269d71924eb8cc265c65d32e32c9971994ab8cc255c66922e33291719848b8cda35c6691ae3328d719d44b8ce225c66d12e33c85719d42b8cfa05c67902e312b1698858b4c3ac5a61962d30ab1698c56b4c5ab5a6255ad320a9698f54b4c72a5a63552d318a9699052b4c7a95a6394ad31aa5699350b4c9285a64542d320a169964eb4caa75a6513ad3269d69984cb4cd255a6652ad33095699a48b4cca45a6711ad3368d699a46b4cea25a67112d33e85699e42b4cfa05a67902d31cad618d56b0c62b5864952c322a9619054b0c7aa5864d4ac324a5619152b0c8295863d4ac32aa1619350b0c9285865d3ac32c9d61954eb0ca275866932c3329961984cb0cda5586692ac33295619c48b0cda45866922c33a8d619c46b0cda35867512c33e85619e42b0ca2a5664d52b324a9599154accb29566554ab328a5599352accba85665942b32aa159984eacce265666d32b33499599d4aacce255666d2ab33a91599c48accf23566751ab33e89599e44accba9546594aa32aa5519950a8cc28546693aa3329d519d4ca8ce265466d32a33c95519d4aa8cfa45467922a33e8d519e46a8d02154669429332a1499850a4cda7526693a93329d499d4ca4ce265267d2a933c95499f48a4cf245267d1a93408949a042a4cea7506713a83369d419f4ca0cf265067d2a833c95419f48a0d0235068512834089419f4c9ccf264e6812a73409139a1469cd0234e6851273429531a14898d1234c689225310f503bd40cf502bd408f501bd404f500bd400f507bc41cf106bc418f105bc414f104bc410f10bbb42ced0abb428ed09bb424ed08bb434e90cba430e90bba43ce50eb9438e50db943ee10f38442dd1037444d910b6440d9133544ad51235446d5133444ad11234446d113b344ccd143244ec91531452c5143144ec51530452c11430458bd15af454bd16ae47aa09c30170c01c3086ec1dbb066ec15bb046ec0dbb0d6cc31b30b6cc29b3096cc51ab136ac49ab1768c59a31568c659b1866c6d931a64c758b1c62c79831d60c7183215ec817b215cc8d6b225ac91632358c955b2456c99532554ca14b2752ce9dcbb87

private def chunk0_b137 : List Record := records 48 0x54bd16ae47aa09c30170c01c3086ec1dbb066ec15bb046ec0dbb0d6cc31b30b6cc29b3096cc51ab136ac49ab1768c59a31568c659b1866c6d931a64c758b1c62c79831d60c7183215ec817b215cc8d6b225ac91632358c955b2456c99532554ca14b2752ce9dcbb87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b137 : chunk0_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk0_b137 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b137 : accumulate 1290925942 4194304 chunk0_b137 0 = state0_b137 := by
  decide +kernel

private def chunk1_b137 : List Record := records 48 0x18f105bc414f104bc410f10bbb42ced0abb428ed09bb424ed08bb434e90cba430e90bba43ce50eb9438e50db943ee10f38442dd1037444d910b6440d9133544ad51235446d5133444ad11234446d113b344ccd143244ec91531452c5143144ec51530452c11430458bd15af4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b137 : chunk1_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk1_b137 state0_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b137 : accumulate 1290925942 4194304 chunk1_b137 state0_b137 = state1_b137 := by
  decide +kernel

private def chunk2_b137 : List Record := records 48 0x32a1499850a4cda7526693a93329d499d4ca4ce265267d2a933c95499f48a4cf245267d1a93408949a042a4cea7506713a83369d419f4ca0cf265067d2a833c95419f48a0d0235068512834089419f4c9ccf264e6812a73409139a1469cd0234e6851273429531a14898d1234c689225310f503bd40cf502bd408f501bd404f500bd400f507bc41cf106bc4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b137 : chunk2_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk2_b137 state1_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b137 : accumulate 1290925942 4194304 chunk2_b137 state1_b137 = state2_b137 := by
  decide +kernel

private def chunk3_b137 : List Record := records 48 0x3a8d619c46b0cda35867512c33e85619e42b0ca2a5664d52b324a9599154accb29566554ab328a5599352accba85665942b32aa159984eacce265666d32b33499599d4aacce255666d2ab33a91599c48accf23566751ab33e89599e44accba9546594aa32aa5519950a8cc28546693aa3329d519d4ca8ce265466d32a33c95519d4aa8cfa45467922a33e8d519e46a8d021546694293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b137 : chunk3_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk3_b137 state2_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b137 : accumulate 1290925942 4194304 chunk3_b137 state2_b137 = state3_b137 := by
  decide +kernel

private def chunk4_b137 : List Record := records 48 0x20a169964eb4caa75a6513ad3269d69984cb4cd255a6652ad33095699a48b4cca45a6711ad3368d699a46b4cea25a67112d33e85699e42b4cfa05a67902d31cad618d56b0c62b5864952c322a9619054b0c7aa5864d4ac324a5619152b0c8295863d4ac32aa1619350b0c9285865d3ac32c9d61954eb0ca275866932c3329961984cb0cda5586692ac33295619c48b0cda45866922c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b137 : chunk4_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk4_b137 state3_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b137 : accumulate 1290925942 4194304 chunk4_b137 state3_b137 = state4_b137 := by
  decide +kernel

private def chunk5_b137 : List Record := records 48 0x1ca5718d52b8c6295c64942e322a1719050b8c7a85c6513ae3269d71924eb8cc265c65d32e32c9971994ab8cc255c66922e33291719848b8cda35c6691ae3328d719d44b8ce225c66d12e33c85719d42b8cfa05c67902e312b1698858b4c3ac5a61962d30ab1698c56b4c5ab5a6255ad320a9698f54b4c72a5a63552d318a9699052b4c7a95a6394ad31aa5699350b4c9285a64542d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b137 : chunk5_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk5_b137 state4_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b137 : accumulate 1290925942 4194304 chunk5_b137 state4_b137 = state5_b137 := by
  decide +kernel

private def chunk6_b137 : List Record := records 48 0xea5798552bcc6285e62942f312a1798850bcc7275e6353af3189d798f4cbccaa55e6512af32695799648bccaa45e65122f32691799746bccaa35e66112f33685799a42bccca15e67102f33681799e3ebcc2ad5c6116ae306b571825ab8c0ad5c6016ae310b1718758b8c32c5c61562e308b1718358b8c62b5c62d5ae314ad718956b8c42b5c63952e31aa9718c54b8c8295c63d4ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b137 : chunk6_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk6_b137 state5_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b137 : accumulate 1290925942 4194304 chunk6_b137 state5_b137 = state6_b137 := by
  decide +kernel

private def chunk7_b137 : List Record := records 48 0x3879899b3cc4c02960611430302a1818050c0c4a7606213b030e9d81864ec0c2a7606113b031899818a4cc0c8256063d2b031c95819048c0c7a4606352303268d819146c0c8236063d1b032a89819444c0c9a26065d0b032c85819542c0cca0606610303387d819d3cc0ce1e6066cf30306ad798256bcc0ab5e6015af310a9798754bcc32a5e61552f306a9798254bcc4a95e6214af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b137 : chunk7_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk7_b137 state6_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b137 : accumulate 1290925942 4194304 chunk7_b137 state6_b137 = state7_b137 := by
  decide +kernel

private def chunk8_b137 : List Record := records 48 0x1695918a4ac8c6246462d23231491918f46c8c6a36464913232289918f44c8c9a16465d03232c81919540c8cd1f64664fb233875918350c4c12862605431300a189874ec4c327626153b13089d89834ec4c127626313313169989894cc4c426626392b131895898d48c4c923626451b13208d898f46c4c9a26264913132289899742c4cb21626550b132885899840c4cba062668fb13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b137 : chunk8_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk8_b137 state7_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b137 : accumulate 1290925942 4194304 chunk8_b137 state7_b137 = state8_b137 := by
  decide +kernel

private def chunk9_b137 : List Record := records 48 0xa8da18446d0c1a3686091b431089a18744d0c322686390b431885a19040d0c7a06863903432c7da1973cd0cc1d68664e343326da1844cccc1a6666053333009999874accc325666152b33089599834accc4a46662123330e91998548ccc6236662d1b33148d998946ccc4236663913331a89998b44ccc9216663d0b333475999b38ccc1a7646053b23129991874cc8c326646312b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b137 : chunk9_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk9_b137 state8_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b137 : accumulate 1290925942 4194304 chunk9_b137 state8_b137 = state9_b137 := by
  decide +kernel

private def chunk10_b137 : List Record := records 48 0x1e61c1942ae0c51f6e628f3731279b99236dcc81b6e63cdb732e61b99630dcc0a16c60d0363147db18e3cd8c69e6c640eb632671b19138d8c81c6c64cdb632c69b19534d8ca1a6c65ccb632865b19730d8c0256a60523530a8da98446d4c1236a6051b530e89a98b42d4c6a06a6310353267da9963cd4ca9e6a660eb532a75a99934d4c1a5686052b430891a18348d0c1246861d1b43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b137 : chunk10_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk10_b137 state9_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b137 : accumulate 1290925942 4194304 chunk10_b137 state9_b137 = state10_b137 := by
  decide +kernel

private def chunk11_b137 : List Record := records 48 0x1952e5e27d12d5c26932c5c2691c1234a1f91e52f490aa74429b38246b5c1126adc8d326e4a173220e25e18412f0c1937660093b31039d98918ecc29774604bba30c59d1842ce8c31574614aba3164dd18926e8c592746347ba3183dd1813ae4c09c72614db931069c98a32e4c79672634ab932251c99028e4c29f7060cfb83027dc1813ce0c39d7062ce3831e69c18f32e0c91870644c383

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b137 : chunk11_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk11_b137 state10_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b137 : accumulate 1290925942 4194304 chunk11_b137 state10_b137 = state11_b137 := by
  decide +kernel

private def chunk12_b137 : List Record := records 9 0x14452c11287143b13a7d2b9126855b8108898b4126896b411c91832142895321328d7b01

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b137 : chunk12_b137.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b137 : ℕ := eval% accumulate 1290925942 4194304 chunk12_b137 state11_b137

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b137 : accumulate 1290925942 4194304 chunk12_b137 state11_b137 = state12_b137 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b137 :
    records 585 input137 = chunk0_b137 ++ (chunk1_b137 ++ (chunk2_b137 ++ (chunk3_b137 ++ (chunk4_b137 ++ (chunk5_b137 ++ (chunk6_b137 ++ (chunk7_b137 ++ (chunk8_b137 ++ (chunk9_b137 ++ (chunk10_b137 ++ (chunk11_b137 ++ (chunk12_b137)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid137 : (records 585 input137).all (valid 7) = true := by
  rw [partition_b137]
  simp only [List.all_append, valid0_b137, valid1_b137, valid2_b137, valid3_b137, valid4_b137, valid5_b137, valid6_b137, valid7_b137, valid8_b137, valid9_b137, valid10_b137, valid11_b137, valid12_b137, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b137 : state12_b137 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered137 :
    accumulate 1290925942 4194304 (records 585 input137) 0 = mask 4194304 := by
  calc
    accumulate 1290925942 4194304 (records 585 input137) 0 = state12_b137 := by
      rw [partition_b137, accumulate_append, edge0_b137, accumulate_append, edge1_b137, accumulate_append, edge2_b137, accumulate_append, edge3_b137, accumulate_append, edge4_b137, accumulate_append, edge5_b137, accumulate_append, edge6_b137, accumulate_append, edge7_b137, accumulate_append, edge8_b137, accumulate_append, edge9_b137, accumulate_append, edge10_b137, accumulate_append, edge11_b137, edge12_b137]
    _ = mask 4194304 := lastMask_b137

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage137 (q : ℕ) (lo : 1290925942 ≤ q) (hi : q < 1295120246) :
    Reach weight (range 132) 7 q :=
  certificate 1290925942 4194304 585 input137 witnessValid137 witnessCovered137 q lo hi

private def input138 : ℕ := 0x7a658d04b215ecc42295acc4f2254cc4ca15cc848a856c8522650c04f255ab8461b8a438fc422a66211747088da18449133d234b1d11f56e8828a786184bc30c1de18326ecc2917662c6bb30461d1862ce8c611746387ba30275c98538e4c11b72628d3931069c98b32e4c39972634bb932059c9902ae4c79472614fb83067dc1823ee0c09f70604f3831675c19132e0c71970640c3832855c18240dcc0a06e6010373167db9873edcc51e6e634eb73246db99136dcc81b6e644d3732665b99730dccb186e6010b630c81b18240d8c61f6c62cfb632275b18f3ad8c99c6c644e363266db19634d8ca9a6c65ccb632c65b19730d8c0256a60923530291a98546d4c1a36a6091b53028da98544d4c5a16a63903531a81a9933ed4cb1e6a650f3533075a9973ad4cd1b6a664d3530695a1804ad0c1a46860923430291a18546d0c5a26862113430e89a18e42d0c6216864103431c81a1973ed0ca9f68650fb432a79a1983ad0cd1c68664e343326da1854cccc1a6666252b33109599854accc2256662123330e91998648ccc4a36663913331a89998c44ccca206666ceb333275999b38ccc227646093b23029d91804ec8c526646253323109991874cc8c3266462d2b231295918d48c8c6246462d23231491919046c8c9226464513232089918f44c8cb216464d0b232e81919640c8caa064668fb23327d919b3cc8cc9e64611431306a1898050c4c4276261d3b13049d898c4cc4c526626312b132091898f48c4c724626352313228d899046c4c7a36265113132689899244c4cba1626590b132a85899c3ec4cd9f62670f3133679898550c0c22860609430300a181884ec0c3a7606193b030a9d818e4cc0c6a6606313303149981904ac0c7a5606392b032291819048c0c7a4606392303228d819644c0caa26064d13033085819742c0cb216066503033081819d3ec0ce1f6066cfb033679818456bcc1ab5e6015af310a9798754bcc32a5e61552f308a9798354bcc4a95e6214af30ea5798652bcc6285e62d42f314a1798950bcc7275e6353af3189d79934cbcc9265e64532f3209979964abccaa55e6512af32695799748bccb245e65522f32891799746bccb235e66512f33089799b42bccd215e67502f3388179865ab8c2ad5c6116ae306b571825ab8c4ac5c62162e30eb1718658b8c2ac5c61162e318ad718b56b8c52b5c6255ae31ea9718e54b8c6aa5c63152e320a5718f52b8c7295c6354ae326a1719250b8c8a85c64142e31ea171954eb8ca275c64d3ae3309971974cb8cd255c6652ae33095719a48b8cca45c6711ae3368d719d44b8ce225c66d12e33e85719e42b8cfa05c67902e314b1698958b4c42c5a61d62d30cb1698d56b4c62b5a6295ad320a9698f54b4c72a5a63552d322a5699052b4c7a95a6394ad31aa5699350b4c9285a64542d32e9d69964eb4caa75a6513ad3309969994ab4cd245a66522d3388d699b46b4cea25a67112d33e85699e42b4cfa05a63d5ac31cad618d56b0c62b5864952c322a9619054b0c7aa5864d4ac324a5619152b0c8295865942c32aa161974eb0cb27586553ac3349961994cb0cc26586712ac33695619a4ab0ce245866d22c33a8d619c46b0cf225867512c33e85619e42b0caaa5665152b326a9599254accb29566554ab328a5599352accba85665942b32aa159994eaccc275667132b33699599a4caccea5566712ab33a91599c48accfa3566791ab33e89599e44acd0215665d4aa32ca5519552a8cca85466142a3369d519a4ea8cca75467532a33899519f4aa8cf255467d22a33c91519f46a8cf23546810aa334a1499950a4cc28526713a93369d499a4ea4cea65267d2a933c95499f48a4cf245268112933a9d419c4ea0cda75067d32833c99419f4aa0d0235068512834089419f4c9cd0254e6812273428d39a0469cd0a24e6852a63429131a24698d1a44a689225312f5043d40ef5033d40af5023d406f5013d402f5003d420f107bc41cf106bc418f105bc414f104bc42eed0b3b42aed0a3b426ed093b422ed0d3a432e90c3a43ee50f3943ae50e39436e50fb843ce110b7440dd1136442d9103644cd512b5448d511b544cd112b4448d113b344ccd143244ec91531452c5143144ec51530452c11430458bd15af45ab91ea8370c09c30170c01c3086ec1dbb066ec15bb046ec0dbb0e6cc35b30c6cc2db30a6cc51ab136ac49ab1768c59a31568c659b1b64c69931d62c718b1f60c79831d60c857b215cc8d6b225ac95632458c8d632556c99532554ca14b2752ce9dcbb87

private def chunk0_b138 : List Record := records 48 0x58bd15af45ab91ea8370c09c30170c01c3086ec1dbb066ec15bb046ec0dbb0e6cc35b30c6cc2db30a6cc51ab136ac49ab1768c59a31568c659b1b64c69931d62c718b1f60c79831d60c857b215cc8d6b225ac95632458c8d632556c99532554ca14b2752ce9dcbb87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b138 : chunk0_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk0_b138 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b138 : accumulate 1295120246 4194304 chunk0_b138 0 = state0_b138 := by
  decide +kernel

private def chunk1_b138 : List Record := records 48 0x20f107bc41cf106bc418f105bc414f104bc42eed0b3b42aed0a3b426ed093b422ed0d3a432e90c3a43ee50f3943ae50e39436e50fb843ce110b7440dd1136442d9103644cd512b5448d511b544cd112b4448d113b344ccd143244ec91531452c5143144ec51530452c114304

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b138 : chunk1_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk1_b138 state0_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b138 : accumulate 1295120246 4194304 chunk1_b138 state0_b138 = state1_b138 := by
  decide +kernel

private def chunk2_b138 : List Record := records 48 0xf255467d22a33c91519f46a8cf23546810aa334a1499950a4cc28526713a93369d499a4ea4cea65267d2a933c95499f48a4cf245268112933a9d419c4ea0cda75067d32833c99419f4aa0d0235068512834089419f4c9cd0254e6812273428d39a0469cd0a24e6852a63429131a24698d1a44a689225312f5043d40ef5033d40af5023d406f5013d402f5003d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b138 : chunk2_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk2_b138 state1_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b138 : accumulate 1295120246 4194304 chunk2_b138 state1_b138 = state2_b138 := by
  decide +kernel

private def chunk3_b138 : List Record := records 48 0x3099619c4ab0cda5586692ac33891619b48b0cea3586711ac33c89619d44b0cfa1586790ac32aa9599454acc9aa5664952b32ca5599552acca295664d4ab32ea1599650accaa8566653ab3309d599c4caccda65666932b33a95599c4aaccea45667122b33e8d599e46accfa25667912b34085599752a8cb29546554aa332a1519850a8cda7546693aa3329d519d4ca8ce265467d2aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b138 : chunk3_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk3_b138 state2_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b138 : accumulate 1295120246 4194304 chunk3_b138 state2_b138 = state3_b138 := by
  decide +kernel

private def chunk4_b138 : List Record := records 48 0x18ad698a56b4c82a5a63d52d31ca9698d54b4c8a95a6414ad31ea5698e52b4c6a95a64d42d324a1699150b4cba75a6593ad32a9d69944eb4cc265a6652ad33491699948b4ce235a66d1ad33a89699c44b4cfa15a6790ad33e81698f56b0c72b586355ac318ad619254b0c8aa5864152c31ea9619352b0c929586454ac320a5619650b0caa85865d3ac32c9d61954eb0cd265866532c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b138 : chunk4_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk4_b138 state3_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b138 : accumulate 1295120246 4194304 chunk4_b138 state3_b138 = state4_b138 := by
  decide +kernel

private def chunk5_b138 : List Record := records 48 0x12b1718858b8c3ac5c61962e30ab1718458b8c62b5c62d5ae314ad718956b8c7aa5c63952e31aa9718c54b8c8295c63d4ae31ca5718d52b8c9a85c64942e322a1719050b8c7a85c6553ae3289d71934eb8cc265c65d32e3349571994ab8cc255c66922e33291719c46b8cda35c67512e33889719b44b8cfa15c6790ae33e81719e40b8c52c5a62562d310b1698758b4c32c5a6355ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b138 : chunk5_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk5_b138 state4_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b138 : accumulate 1295120246 4194304 chunk5_b138 state4_b138 = state5_b138 := by
  decide +kernel

private def chunk6_b138 : List Record := records 48 0x387d819b3ec0cd9e606115af306ad798056bcc42a5e61d52f30ca9798554bcc22a5e60d52f312a5798852bcc3a95e6194af318a1798b50bcc5285e62542f31c9d798d4ebcc6275e64d32f3249979914cbcc8265e6592af32a9579944abcc9a55e65d22f32c91799548bcca245e65d1af32c8d799944bccc225e66d0af33485799d40bcce205e6196ae30ab571845ab8c1ad5c6096ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b138 : chunk6_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk6_b138 state5_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b138 : accumulate 1295120246 4194304 chunk6_b138 state5_b138 = state6_b138 := by
  decide +kernel

private def chunk7_b138 : List Record := records 48 0x1499898c4ac4c8246263d23131c91898d48c4c8a3626411b131e8d899444c4c9a26264913132e85899642c4caa162670fb13367d899c3cc4cd9e62615430308a1818250c0c028606213b030e9d81864ec0c2a76063933031a99818c4cc0c526606412b031e95818e4ac0c8a46064123031e91818e48c0c8a36065913032a89819344c0cc216065d0b032c85819940c0cc2060674fb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b138 : chunk7_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk7_b138 state6_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b138 : accumulate 1295120246 4194304 chunk7_b138 state6_b138 = state7_b138 := by
  decide +kernel

private def chunk8_b138 : List Record := records 48 0x895998848ccc3a4666192333128d998e44ccc6a26663113332881999b3acccc9d6666ce333089d91824ec8c0a7646013b23149991894cc8c4266461d33230c99918b4ac8c4a56463523231891918b48c8c524646411b232489919144c8c8226463d13232c85919342c8cba06465903232a81919a3ec8cc9f6466cf3233279918450c4c1a8626014313109d89874ec4c127626313313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b138 : chunk8_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk8_b138 state7_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b138 : accumulate 1295120246 4194304 chunk8_b138 state7_b138 = state8_b138 := by
  decide +kernel

private def chunk9_b138 : List Record := records 48 0x2a69b19732d8cb196c65cc3630095a98248d4c0a46a6151b53068da98246d4c0a36a61513531685a98e40d4c6a06a64cfb532c79a9943cd4cc1d6a65ceb53346da99934d4c1a5686012b430691a18248d0c0a4686151b431689a18844d0c3a2686390b431885a19040d0c7206865cfb432a7da1943ed0ca9e68660eb433471a19938d0cc9b686153333069999894accc425666152b33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b138 : chunk9_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk9_b138 state8_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b138 : accumulate 1295120246 4194304 chunk9_b138 state8_b138 = state9_b138 := by
  decide +kernel

private def chunk10_b138 : List Record := records 48 0x1845d18e1ee8c09d72614e393046dc98a34e4c41a7262ccb930e65c98d2ee4c81672640ab931e51c9853ee0c19f70608fb83027dc1813ce0c59d70644cb831c65c19030e0ca157060903730281b98040dcc59f6e61cfb731479b98d3adcc91b6e644db73206db99134dcc9996e65cc3732c61b98042d8c3206c6090363187db18b3ed8c89d6c63ceb632671b19138d8c99b6c658d363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b138 : chunk10_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk10_b138 state9_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b138 : accumulate 1295120246 4194304 chunk10_b138 state9_b138 = state10_b138 := by
  decide +kernel

private def chunk11_b138 : List Record := records 24 0x1e9963412c857b3108a56b313c8953313285732122a15b21489943013c956ae1186e290e3f108a998845d1c22368611244cf48d2c7447d5ba20a29e18612f0c3077860c9bb30a45d98b1aecc11874618b3a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b138 : chunk11_b138.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b138 : ℕ := eval% accumulate 1295120246 4194304 chunk11_b138 state10_b138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b138 : accumulate 1295120246 4194304 chunk11_b138 state10_b138 = state11_b138 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b138 :
    records 552 input138 = chunk0_b138 ++ (chunk1_b138 ++ (chunk2_b138 ++ (chunk3_b138 ++ (chunk4_b138 ++ (chunk5_b138 ++ (chunk6_b138 ++ (chunk7_b138 ++ (chunk8_b138 ++ (chunk9_b138 ++ (chunk10_b138 ++ (chunk11_b138))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid138 : (records 552 input138).all (valid 7) = true := by
  rw [partition_b138]
  simp only [List.all_append, valid0_b138, valid1_b138, valid2_b138, valid3_b138, valid4_b138, valid5_b138, valid6_b138, valid7_b138, valid8_b138, valid9_b138, valid10_b138, valid11_b138, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b138 : state11_b138 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered138 :
    accumulate 1295120246 4194304 (records 552 input138) 0 = mask 4194304 := by
  calc
    accumulate 1295120246 4194304 (records 552 input138) 0 = state11_b138 := by
      rw [partition_b138, accumulate_append, edge0_b138, accumulate_append, edge1_b138, accumulate_append, edge2_b138, accumulate_append, edge3_b138, accumulate_append, edge4_b138, accumulate_append, edge5_b138, accumulate_append, edge6_b138, accumulate_append, edge7_b138, accumulate_append, edge8_b138, accumulate_append, edge9_b138, accumulate_append, edge10_b138, edge11_b138]
    _ = mask 4194304 := lastMask_b138

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage138 (q : ℕ) (lo : 1295120246 ≤ q) (hi : q < 1299314550) :
    Reach weight (range 132) 7 q :=
  certificate 1295120246 4194304 552 input138 witnessValid138 witnessCovered138 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1282537334≤q) (hi : q<1299314550) :
    Reach weight (range 132) 7 q := by
  by_cases t135 : q<1286731638
  · exact coverage135 q (by omega) t135
  by_cases t136 : q<1290925942
  · exact coverage136 q (by omega) t136
  by_cases t137 : q<1295120246
  · exact coverage137 q (by omega) t137
  exact coverage138 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
