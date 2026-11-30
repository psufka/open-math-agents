import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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

private def caps8 : List (List (Option ℕ)) := [[none,(some 125394557),none,none,none,none,none],[none,(some 125391671),(some 125394618),none,none,none,none],[none,(some 125387942),(some 125391790),(some 125394737),none,none,none],[none,(some 125380481),(some 125388290),(some 125392138),(some 125395085),none,none],[none,(some 125369250),(some 125381024),(some 125388833),(some 125392681),(some 125395628),none],[none,(some 125356171),(some 125370416),(some 125382190),(some 125389999),(some 125393847),(some 125396794)],[none,(some 125338786),(some 125359118),(some 125373363),(some 125385137),(some 125392946),(some 125396794)],[none,(some 125309757),(some 125342634),(some 125362966),(some 125377211),(some 125388985),(some 125396794)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 125267077),(some 125317566),(some 125350443),(some 125370775),(some 125385020),(some 125396794)],[none,(some 125221160),(some 125278851),(some 125329340),(some 125362217),(some 125382549),(some 125396794)],[none,(some 125151442),(some 125235405),(some 125293096),(some 125343585),(some 125376462),(some 125396794)],[none,(some 125065892),(some 125171774),(some 125255737),(some 125313428),(some 125363917),(some 125396794)],[none,(some 124980443),(some 125098769),(some 125204651),(some 125288614),(some 125346305),(some 125396794)],[none,(some 124868640),(some 125030932),(some 125149258),(some 125255140),(some 125339103),(some 125396794)],[none,(some 124728588),(some 124926331),(some 125088623),(some 125206949),(some 125312831),(some 125396794)],[none,(some 124551125),(some 124812551),(some 125010294),(some 125172586),(some 125290912),(some 125396794)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 124288135),(some 124657007),(some 124918433),(some 125116176),(some 125278468),(some 125396794)],[none,(some 123972876),(some 124406461),(some 124775333),(some 125036759),(some 125234502),(some 125396794)],[none,(some 123666206),(some 124135168),(some 124568753),(some 124937625),(some 125199051),(some 125396794)],[none,(some 123317784),(some 123863949),(some 124332911),(some 124766496),(some 125135368),(some 125396794)],[none,(some 122991051),(some 123579210),(some 124125375),(some 124594337),(some 125027922),(some 125396794)],[none,(some 122680559),(some 123359923),(some 123948082),(some 124494247),(some 124963209),(some 125396794)],[none,(some 122030208),(some 123114144),(some 123793508),(some 124381667),(some 124927832),(some 125396794)],[none,(some 121272087),(some 122499170),(some 123583106),(some 124262470),(some 124850629),(some 125396794)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 120350438),(some 121818252),(some 123045335),(some 124129271),(some 124808635),(some 125396794)],[none,(some 119383176),(some 120938597),(some 122406411),(some 123633494),(some 124717430),(some 125396794)],[none,(some 118008855),(some 120062540),(some 121617961),(some 123085775),(some 124312858),(some 125396794)],[none,(some 116926601),(some 119092791),(some 121146476),(some 122701897),(some 124169711),(some 125396794)],[none,(some 115622129),(some 118153684),(some 120319874),(some 122373559),(some 123928980),(some 125396794)],[none,(some 114148644),(some 117089943),(some 119621498),(some 121787688),(some 123841373),(some 125396794)],[none,(some 112463247),(some 115704065),(some 118645364),(some 121176919),(some 123343109),(some 125396794)],[none,(some 110784661),(some 114516932),(some 117757750),(some 120699049),(some 123230604),(some 125396794)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 108673244),(some 112950851),(some 116683122),(some 119923940),(some 122865239),(some 125396794)],[none,(some 106732786),(some 111204799),(some 115482406),(some 119214677),(some 122455495),(some 125396794)],[none,(some 104128821),(some 109674085),(some 114146098),(some 118423705),(some 122155976),(some 125396794)],[none,(some 101588439),(some 107369639),(some 112914903),(some 117386916),(some 121664523),(some 125396794)],[none,(some 99045133),(some 105320710),(some 111101910),(some 116647174),(some 121119187),(some 125396794)],[none,(some 96788410),(some 103322740),(some 109598317),(some 115379517),(some 120924781),(some 125396794)],[none,(some 93001592),(some 101260423),(some 107794753),(some 114070330),(some 119851530),(some 125396794)],[none,(some 88242800),(some 98546856),(some 106805687),(some 113340017),(some 119615594),(some 125396794)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 82960509),(some 94024000),(some 104328056),(some 112586887),(some 119121217),(some 125396794)],[none,(some 77777509),(some 89236086),(some 100299577),(some 110603633),(some 118862464),(some 125396794)],[none,(some 72031441),(some 84311839),(some 95770416),(some 106833907),(some 117137963),(some 125396794)],[none,(some 66695236),(some 80290272),(some 92570670),(some 104029247),(some 115092738),(some 125396794)],[none,(some 62943448),(some 76999292),(some 90594328),(some 102874726),(some 114333303),(some 125396794)],[none,(some 57468914),(some 74006939),(some 88062783),(some 101657819),(some 113938217),(some 125396794)],[none,(some 50750531),(some 68927491),(some 85465516),(some 99521360),(some 113116396),(some 125396794)],[none,(some 43096135),(some 63030929),(some 81207889),(some 97745914),(some 111801758),(some 125396794)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 34874028),(some 56691171),(some 76625965),(some 94802925),(some 111340950),(some 125396794)],[none,(some 26456620),(some 48929872),(some 70747015),(some 90681809),(some 108858769),(some 125396794)],[none,(some 18464064),(some 42994645),(some 65467897),(some 87285040),(some 107219834),(some 125396794)],[none,(some 10662526),(some 36641024),(some 61171605),(some 83644857),(some 105462000),(some 125396794)],[none,(some 3871287),(some 30597320),(some 56575818),(some 81106399),(some 103579651),(some 125396794)],[none,none,(some 25688430),(some 52414463),(some 78392961),(some 102923542),(some 125396794)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 17453137),(some 48161682),(some 74887715),(some 100866213),(some 125396794)],[none,none,(some 10359144),(some 41983718),(some 72692263),(some 99418296),(some 125396794)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,none,(some 36337642),(some 67962216),(some 98670761),(some 125396794)],[none,none,none,(some 26051700),(some 63063675),(some 94688249),(some 125396794)],[none,none,none,(some 17781279),(some 56760245),(some 93772220),(some 125396794)],[none,none,none,(some 14801900),(some 54793254),(some 93772220),(some 125396794)],[none,none,none,(some 11705703),(some 53780866),(some 93772220),(some 125396794)],[none,none,none,(some 1682004),(some 51697057),(some 93772220),(some 125396794)],[none,none,none,none,(some 43757167),(some 93772220),(some 125396794)],[none,none,none,none,(some 31724869),(some 93772220),(some 125396794)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 3172582),(some 64987097),(some 125396794)],[none,none,none,none,none,(some 63582279),(some 125396794)],[none,none,none,none,none,(some 60699282),(some 125396794)],[none,none,none,none,none,(some 56187160),(some 125396794)],[none,none,none,none,none,(some 49808766),(some 125396794)],[none,none,none,none,none,(some 40585435),(some 125396794)]]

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
private def input95 : ℕ := 0x102289d88b3ab5809c3aa5808d4aa1809936a978944aa5708b46b1689244ad688a3704891980458d3f22291e91048f48d1e7a435735228b1a91a56d488af68465633234b9890314e4c209726084b930a21c9850ce4c1867260c7b830435c18518e0c20c706285b831029c18126dcc3126e60c93730e45b98620dcc48f6e6207373045db1832ad8c0156c6149b631445b18c1ed8c11b6a61ccb530c65a98432d4c0996a624c3531061a98630d4c4976a62cb3531a55a98b2ad4c6946a64493531e45a98338d0c09c68610db43026da18634d0c49968614cb431859a19028d0c9136863c9b432249a1853accc09d66600eb331071998538ccc49b66614db331669998c32ccc69866640bb332659999128ccc19f64600fb230c7991853cc8c21e64604f323007991883ac8c39d64630e3231671918a38c8c51b64638d3232065918f32c8c69964648c3232261919030c8ca9764650bb23265991942ac8c31f62614fb13087d89833ec4c49e62618f3131c71898d38c4c89a62640d3132665899430c4c99862658bb132a5989893ec0c31f6062cf303107981863cc0c71d60640e3031c71818d38c0c89b60640db031c6d819334c0c89a60640d3031e69819332c0c89960658c3032a6181962ec0ca976060112f30c85798542bcc2215e60d0af30485798142bcc0215e62502f31081798740bcc3205e61502f31e7d798e3ebcc61f5e640f2f31e7979913abcca9c5e658daf32a6d799336bcca9a5e660caf32e6579824ab8c0a55c6012ae30691718248b8c0a45c60122e30c8d718546b8c2235c60d1ae3028d718a44b8c4a25c6390ae31a85719040b8c7a05c63902e31a8171943eb8cb9e5c658f2e32a7971943cb8c99e5c664e2e3346d719936b8cc1b5c60d2ad3029569804ab4c2a45a61122d30691698248b4c0a45a60122d3128d698846b4c3a35a6191ad30a8d698b44b4c4a25a62112d30e89698c42b4c8a05a64102d31e81698e40b4cb9f5a658fad32a7d69943eb4cb9e5a658f2d32a7969993ab4cc1d5a668e2d33271699838b4cd1b5a664dad3069961824cb0c0a65860132c30c9561854ab0c1a5586052ac31091618748b0c3245861122c30691618b46b0c523586211ac30e8d618d44b0c6225862d12c31489619142b0c721586350ac32481619140b0cb9f58658fac3307961973cb0cd1d58664eac33671619a38b0cc9c586013ab3109959874cacc3265661532b30699598b4aacc525566252ab3109559874aacc3255662d22b31491598948acc4245661d22b31c8d598d46acc6235662d1ab32089598f44acc6a25664d0ab32485599142accb205665502b32881599340accc9f56660fab3347959993caccc1e56670eab33675599b38acc028546153aa3089d51834ea8c127546053aa3009d518b4ca8c5265462532a30e99518e4aa8c6a5546312aa31695518a4aa8c7245463522a31891518b48a8c8a3546411aa31e8d518e46a8c6a35464d12a32489519144a8c8225463d12a32e85519642a8caa1546510aa32e81519640a8caa05466cfaa3347d51993ea8ce1e5466cf2a33479519c3aa8c1a852609429302a1498050a4c3a7526193a930a9d49844ea4c1a7526093a93029d498c4ca4c5a65262932931299498e4aa4c6a5526312a931e91498e48a4c6a4526312293248d499146a4c8235264d12932489499144a4cba1526590a932a85499442a4cc205265d0293387d499b3ea4cd1f52670f2933679498a4ea0c4a7506213a830e9d41864ea0c726506353283189941924aa0c8a5506412a831e95418e4aa0c9245064522832091418f48a0ca235064d1a83248d419146a0cba25065912832a89419444a0cc215066902833281419840a0ce9f50670fa833a79419c3ca0c9264e64532732099398f4c9cc7264e64d2a73249539914a9cca244e64d227324913997469ccb234e6551a73288d3998449ccba24e659127334853999429ccda04e66902733c7d39974a98cb254c6552a63309131974898cb244c6651a63308d319a4498cca24c6750a633885319b4298cea04c66522533091299a4694cca34a67112533689299d4294cfa04a6790253368d219a4690cca34867512433889219b4490cf21486750a433e81219e4090cea24667d0a333c85198e72835ca0c7282dca0a72825ca087281dca0672815ca1370849c21170841c20f70839c20d7085dba166e855ba146e84dba126e845ba186c85db2166c855b2146c875aa1c6a86daa1a6a865aa1d68871a21b68869a21f668799a1d6687d921e648818a216088182235e8897a215e89972255c89172235c8996a255a8916a265889562285689d5a26568a552285489d52285289d4a0568c11a30368c09a30168c01a30c66c2d9b0a66c259b0866c1d9b1164c41930f64c39931462c4d8b1262c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1b56c71531f52c794b1d52c8543214ec8933214cc912b234ac892b2348cd9dabb47

private def chunk0_b95 : List Record := records 48 0x285289d4a0568c11a30368c09a30168c01a30c66c2d9b0a66c259b0866c1d9b1164c41930f64c39931462c4d8b1262c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1b56c71531f52c794b1d52c8543214ec8933214cc912b234ac892b2348cd9dabb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b95 : chunk0_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk0_b95 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b95 : accumulate 1114765174 4194304 chunk0_b95 0 = state0_b95 := by
  decide +kernel

private def chunk1_b95 : List Record := records 48 0x1ae10bb742cdd0ab7428dd09b7424dd08b7430d90bb642cd90ab6428d90eb5438d50db5434d50cb543ad10e34436d10d3443ecd0f3343acd0fb243cc91031442c11030446bd112f442bd132e44ab9122e446b9132d44ab5122d44cb112ac450ad13ab44cad14aa450a913aa4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b95 : chunk1_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk1_b95 state0_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b95 : accumulate 1114765174 4194304 chunk1_b95 state0_b95 = state1_b95 := by
  decide +kernel

private def chunk2_b95 : List Record := records 48 0x2e9131964898cca34c6611a63348931994498cea14c6710a633685319d4098cca44a6612253348d29994694ce224a66d12533a85299f4094cf204a66d1a43348d21994690cea24867112433689219e4290cea14867d02433c81219d448ccfa1466790a331ce506b9418e505b9414e504b9410e503b940ce502b9426e10938422e1083841ee107384

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b95 : chunk2_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk2_b95 state1_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b95 : accumulate 1114765174 4194304 chunk2_b95 state1_b95 = state2_b95 := by
  decide +kernel

private def chunk3_b95 : List Record := records 48 0x1c95419248a0c8a45064122831e91419446a0c9a3506491a83228d419744a0cb225065512832889419842a0cd205066502833081419d3ea0ce1f50674f283387941924c9cc8a64e64132731e99398e4c9cc9a54e6492a7322953994489cc9a44e64922732e8d3996469ccaa34e6511a7330893997449ccb224e6690a733285399b409ccd204e678fa732e9531964a98caa54c6612263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b95 : chunk3_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk3_b95 state2_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b95 : accumulate 1114765174 4194304 chunk3_b95 state2_b95 = state3_b95 := by
  decide +kernel

private def chunk4_b95 : List Record := records 48 0xa149874ea4c327526153a93089d49834ea4c127526053a931899498b4ca4c5265262532931c95498d4aa4c6255263d22931c91498d48a4c624526491a93228d499046a4c9a25264912932289499742a4cb21526550a932885499840a4cba052670fa93367d499a3ea4ce1e5266cf293149d41894ea0c4275061d3a830c9d418e4ca0c6a6506313283249541914aa0c8255063d2a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b95 : chunk4_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk4_b95 state3_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b95 : accumulate 1114765174 4194304 chunk4_b95 state3_b95 = state4_b95 := by
  decide +kernel

private def chunk5_b95 : List Record := records 48 0x3671598050a8c2a7546113aa3069d51824ea8c0a7546013aa31699518a4ca8c4a65461d32a31c95518d4aa8c6255462d2aa31495518e48a8c6a45463122a31691519146a8c8235463d1aa31c8d518d46a8c9a25464912a32289519044a8c7a25465d0aa32c85519542a8ca215465d02a32c81519540a8cd9f54668faa3327d519c3ca8cd9e54668f2a33875518350a4c128526054293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b95 : chunk5_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk5_b95 state4_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b95 : accumulate 1114765174 4194304 chunk5_b95 state4_b95 = state5_b95 := by
  decide +kernel

private def chunk6_b95 : List Record := records 48 0x228161973eb0cb1f58660f2c32e79619a3ab0cc9d5866ce2c33471619938b0c0275662132b30e9959864cacc2a65660d32b31695598a4aacc4a5566212ab30e9559864aacc5a45662922b31291598848acc3a4566391ab31a8d598c46acc5a35664112b31e89598d44acc9a1566490ab32285599640accaa05665102b3268159993eaccc1f56668f2b3327959983cacce1d5666ceab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b95 : chunk6_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk6_b95 state5_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b95 : accumulate 1114765174 4194304 chunk6_b95 state5_b95 = state6_b95 := by
  decide +kernel

private def chunk7_b95 : List Record := records 48 0x1689698944b4c4225a61d12d31885699140b4c8205a63d02d31c8169973eb4cb1f5a654fad3287d69973cb4cb1e5a654f2d3327569983ab4cd1c5a664e2d33071699a36b4cc9b5a60d32c3049961814cb0c026586192ac30a9561834ab0c0a55862122c30e91618648b0c2245860d22c3168d618a46b0c4235861d1ac31a89618c44b0c5a25862912c32285618e42b0c6a15864902c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b95 : chunk7_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk7_b95 state6_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b95 : accumulate 1114765174 4194304 chunk7_b95 state6_b95 = state7_b95 := by
  decide +kernel

private def chunk8_b95 : List Record := records 48 0x266d799534bccc195e65ccaf3049571814ab8c0255c60d22e30491718148b8c0245c6191ae30a8d718446b8c1a35c6051ae31489718944b8c7215c6350ae32081718f40b8c7205c63502e3287d71973cb8cb1e5c654f2e3287971933cb8cc9c5c668dae3326d719836b8c1a55a6052ad30095698548b4c2245a60d22d30491698148b4c0245a6251ad3108d698746b4c3235a6151ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b95 : chunk8_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk8_b95 state7_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b95 : accumulate 1114765174 4194304 chunk8_b95 state7_b95 = state8_b95 := by
  decide +kernel

private def chunk9_b95 : List Record := records 48 0x2861899330c4cb1762654b313127d81863ec0c59e60620f3030c79818e3ac0c81c60638e3031a71819136c0c81b60638db032669819134c0c81a6063cd3032665819132c0cb1860654c3032c5d81952ec0c0225e6190af30a85798442bcc1a15e6090af30285798042bcc4a05e62102f30e81798640bcc2a05e63cfaf31c7d798c3ebcc81e5e63cf2f32275799538bccb1b5e654daf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b95 : chunk9_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk9_b95 state8_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b95 : accumulate 1114765174 4194304 chunk9_b95 state8_b95 = state9_b95 := by
  decide +kernel

private def chunk10_b95 : List Record := records 48 0xa7599813accc01d66620e3330a71998936ccc29b6662cd3331865998d30ccc8176664cb333225199833ec8c01f64618f3230a7991843cc8c09e64600f323107591873ac8c61c6462ce3231471918a36c8c71a64640cb231e65918d32c8c91864644c323206191952ec8ca176464cb323285591863ec4c29f62610fb13067d89893cc4c31e62638e3131a71899134c4c81a6264ccb13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b95 : chunk10_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk10_b95 state9_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b95 : accumulate 1114765174 4194304 chunk10_b95 state9_b95 = state10_b95 := by
  decide +kernel

private def chunk11_b95 : List Record := records 48 0xa19c9830ce4c18f706086b830a31c18418e0c50b706205383024db98624dcc1926e61c8b730c41b9891edcc40e6e608bb630655b1802ad8c2936c6288b63183db18236d4c3996a618cb530865a98132d4c4986a620c3530c61a9892ed4c5966a634ab531655a98d28d4c8926a63c8b530671a18138d0c21b68604db430c69a18932d0c29968630b3432051a19226d0c793686449343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b95 : chunk11_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk11_b95 state10_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b95 : accumulate 1114765174 4194304 chunk11_b95 state10_b95 = state11_b95 := by
  decide +kernel

private def chunk12_b95 : List Record := records 24 0x204513b116756b0138754b011a954301326d52f128954ae1168d62d124895ad1146e091233008b1a7e44523d22091e91a3cf486ae6a451635234ada9115ed08cac6646973120629c98412e4c109726144393

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b95 : chunk12_b95.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b95 : ℕ := eval% accumulate 1114765174 4194304 chunk12_b95 state11_b95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b95 : accumulate 1114765174 4194304 chunk12_b95 state11_b95 = state12_b95 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b95 :
    records 600 input95 = chunk0_b95 ++ (chunk1_b95 ++ (chunk2_b95 ++ (chunk3_b95 ++ (chunk4_b95 ++ (chunk5_b95 ++ (chunk6_b95 ++ (chunk7_b95 ++ (chunk8_b95 ++ (chunk9_b95 ++ (chunk10_b95 ++ (chunk11_b95 ++ (chunk12_b95)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid95 : (records 600 input95).all (valid 7) = true := by
  rw [partition_b95]
  simp only [List.all_append, valid0_b95, valid1_b95, valid2_b95, valid3_b95, valid4_b95, valid5_b95, valid6_b95, valid7_b95, valid8_b95, valid9_b95, valid10_b95, valid11_b95, valid12_b95, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b95 : state12_b95 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered95 :
    accumulate 1114765174 4194304 (records 600 input95) 0 = mask 4194304 := by
  calc
    accumulate 1114765174 4194304 (records 600 input95) 0 = state12_b95 := by
      rw [partition_b95, accumulate_append, edge0_b95, accumulate_append, edge1_b95, accumulate_append, edge2_b95, accumulate_append, edge3_b95, accumulate_append, edge4_b95, accumulate_append, edge5_b95, accumulate_append, edge6_b95, accumulate_append, edge7_b95, accumulate_append, edge8_b95, accumulate_append, edge9_b95, accumulate_append, edge10_b95, accumulate_append, edge11_b95, edge12_b95]
    _ = mask 4194304 := lastMask_b95

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage95 (q : ℕ) (lo : 1114765174 ≤ q) (hi : q < 1118959478) :
    Reach weight (range 132) 7 q :=
  certificate 1114765174 4194304 600 input95 witnessValid95 witnessCovered95 q lo hi

private def input96 : ℕ := 0x1489da88e26b1a096369da08a48a1909334b978854ea9788050ad609b44a9588b4cf4862d6e495335232b199235ab8808b7260053930425c98112e4c0097260c33930841c1811ee0c30c706205b830251b98422dcc1916e6248373123db98228d8c5906c62883631241b18b1ed8c68e6c6306b63006da98634d4c1996a608cb53145da98d2ad4c6156a63ca3531c51a98d28d4c6146a63c9b532045a98338d0c21b68604db431065a18732d0c6186862cc3431061a18d2cd0c81568640a343244da1853accc19d66604eb331071998738ccc29c66624db331669998d32ccc61866640bb33245999912cccc79666644ab332651999128ccc19f64618f3230879918a3ac8c41d6461ceb231871918b38c8c49c64638db23166d919034c8c71a64634d3232265919032c8c99864644c3232c5d91942ec8ca166461cfb130c7d89893cc4c79b62644d3132a61899430c4cb1762654bb130481818040c0c51f60620fb030e7d81893cc0c39e60638eb031a75818c3ac0c71c60634e303206d819334c0c91a60658c3032a61819430c0c3a15e6090af31281798840bcc3205e640faf31a7d79903cbcc79e5e638f2f3287579923abcc89d5e65cdaf32c6d799536bccc195e65ccaf3069571824ab8c0a55c6012ae30891718348b8c1245c60122e3108d718746b8c3235c6151ae31689718a44b8c4a25c6390ae31a85718c42b8c5a15c63d02e31c8171963eb8cb9e5c658f2e32a7971943cb8cc1d5c664e2e33071719a36b8cc9b5c60132d3029569804ab4c2a45a61122d30691698248b4c0a45a60122d3128d698846b4c3a35a6191ad30a8d698c44b4c5a25a62512d31e85698e42b4c6a15a64902d32281699040b4cb9f5a654fad3287d69973cb4cb1e5a654f2d3287969993ab4cc1d5a668e2d33271699a36b4cc9b5a61132c3069961814cb0c0265861d2ac30c9561854ab0c2255860d2ac30295618848b0c3a45861922c30a91618448b0c5a3586291ac3108d618e44b0c6a25863112c31689618a44b0c921586450ac32085618e42b0c9a05864902c32281619040b0cc1f5865cfac32c7d619a3ab0cc9d5866ce2c3347161824eacc0a7566013ab3129959884cacc3a65661932b30a9959844cacc5a5566292ab3129559884aacc6245662d22b31491598948acc424566391ab31a8d598c46acc8a25664112b31e89598d44acca215664d0ab32485599142accba05665902b32a81599340accd1f56664fab3307d599a3caccc9e56670eab33675598250a8c0a85460142a30c9d51854ea8c2275460d3aa3049d51814ea8c5a65462932a3129951884ca8c6a5546312aa31695518e48a8c6a45463122a3248d519146a8c8235463d1aa32689519244a8c8a25465d0aa32c85519542a8ca215466102a32e81519c3ea8cd9f54668faa33879519b3ca8cd1e54611429306a1498250a4c0a8526014293109d49874ea4c2a7526113a93069d498c4ca4c5a65262932931299498e4aa4c6a5526312a932091498f48a4c724526352293248d499146a4c8235263d1a932889499344a4c9225264512932e85499642a4caa1526610293387d499b3ea4ce1e5266cf293169d418a4ea0c4a7506213a830e9d418f4ca0c726506353283189941924aa0c8a5506412a831e95419348a0c9245064522832091418f48a0caa3506511a83268d419246a0cba25065912832a89419444a0cca1506610a833481419940a0ce9f50670fa833a7941924c9cc8a64e6413273289539934a9cc9254e6452a732a913994489cc9a44e65d1a732c8d3995469cca234e66112732e89399a429cce204e66d02733481399e3e9ccba54c6592a632a9531984898cba44c6691a63328d31984698cda24c66912633289319d4298ce214c66d0a633a81319a4894cca44a6612253368d299a4694cca34a67112533689299d4294cfa04a6790253388d219b4690cd234867512433889219b4490cfa1486790a433e81219e4090cea24667d0a333c85198e72835ca0c7282dca0a72825ca087281dca067284dc21270845c2107083dc20e70835c2176e859ba156e851ba136e849ba116e861b2176c859b2156c851b21d6a871aa1b6a869aa196a875a21c6886da21f668799a1d6687d921e648858a206288582206088d7a225e8857a265c89572245c88d72265a8956a245a89d62265889562285689d5a29548a15227548a14a2752819a30568c11a30368c09a30168c01a30d66c319b0b66c299b0966c45931064c3d930e64c518b1362c498b1660c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1b56c75531c54c814b1f52c794b2150c893b214ec8933214cc912b234acd9dabb47

private def chunk0_b96 : List Record := records 48 0x2752819a30568c11a30368c09a30168c01a30d66c319b0b66c299b0966c45931064c3d930e64c518b1362c498b1660c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1b56c75531c54c814b1f52c794b2150c893b214ec8933214cc912b234acd9dabb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b96 : chunk0_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk0_b96 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b96 : accumulate 1118959478 4194304 chunk0_b96 0 = state0_b96 := by
  decide +kernel

private def chunk1_b96 : List Record := records 48 0x2edd0b3742add0a37426dd0937422dd0c3642ed90b3642ad90a3643ad50e35436d50d35432d50eb4438d10db443ecd0f3343acd0fb243cc910b1440c510b0440c111af444bd10af44cb912ae448b911ae44cb512ad448b513ac44cb112ac450ad13ab452a9142a44ea914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b96 : chunk1_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk1_b96 state0_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b96 : accumulate 1118959478 4194304 chunk1_b96 state0_b96 = state1_b96 := by
  decide +kernel

private def chunk2_b96 : List Record := records 48 0x308d319b4498cd224c66512633a85319c4298cda14c6750263349129994894cc244a66d1a53348d29994694ce224a66d12533a85299f4094cf204a6711a43368d219a4690cea24867112433689219f4290cf214867d02433c81219d448ccfa1466790a331ce506b9418e505b9414e504b9410e503b940ce509b8424e108b8420e107b841ce106b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b96 : chunk2_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk2_b96 state1_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b96 : accumulate 1118959478 4194304 chunk2_b96 state1_b96 = state2_b96 := by
  decide +kernel

private def chunk3_b96 : List Record := records 48 0x2691419248a0c8a45064122831e91419546a0ca235064d1a83248d419744a0cb225065512832889419942a0cc215066902833281419d3ea0ce1f50674f283249939914c9cc8264e6512a73269539924a9cc8a54e655227328913993489ccba34e6591a732a8d3994469ccc224e65d12733485399c409ccda04e66902733c7d39974a98cb254c6552a63309131974898cd234c6651a63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b96 : chunk3_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk3_b96 state2_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b96 : accumulate 1118959478 4194304 chunk3_b96 state2_b96 = state3_b96 := by
  decide +kernel

private def chunk4_b96 : List Record := records 48 0x4a1498150a4c028526213a930e9d49854ea4c2275260d3a931899498b4ca4c5265262532931c95498d4aa4c6255264122931e91498e48a4c6a4526491a93228d499046a4c7a35265112932689499244a4c8a25265d0a932c85499542a4cc2052670fa93367d499c3ca4cd9e5262d3a83149d41894ea0c4275061d3a831e99418e4ca0c6a6506313283249541914aa0c8255063d2a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b96 : chunk4_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk4_b96 state3_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b96 : accumulate 1118959478 4194304 chunk4_b96 state3_b96 = state4_b96 := by
  decide +kernel

private def chunk5_b96 : List Record := records 48 0x2681599a3eaccc9f56660fab3347959993cacce1d5666ceab304a1518150a8c028546193aa30a9d51844ea8c1a7546093aa3029d518b4ca8c5265462532a31099518d4aa8c6255462d2aa31c91518d48a8c624546491aa3228d519046a8c7a35464d12a32489519144a8cba1546590aa32a85519442a8cc205465d02a3387d519b3ea8cd1f54670f2a33679519a3ca8c2285260d4293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b96 : chunk5_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk5_b96 state4_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b96 : accumulate 1118959478 4194304 chunk5_b96 state4_b96 = state5_b96 := by
  decide +kernel

private def chunk6_b96 : List Record := records 48 0x1489619242b0c8a1586410ac31c85619340b0c9205864502c3208161983eb0cb9f58658fac3347561993ab0cd9c58668e2c3049d59814eacc0275662532b3109959874cacc3265661532b30899598b4aacc525566252ab31095598c48acc5a45662922b31291598848acc723566351ab3188d599144acc8225663d12b31a89599442acc9a1566490ab32285599740accb205665502b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b96 : chunk6_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk6_b96 state5_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b96 : accumulate 1118959478 4194304 chunk6_b96 state5_b96 = state6_b96 := by
  decide +kernel

private def chunk7_b96 : List Record := records 48 0x108d698746b4c3235a6151ad31889698b44b4c4a25a63d0ad31c85698d42b4c9205a64502d3208169973eb4ca9f5a650fad32e7969963cb4ca9e5a650f2d3327569983ab4cd1c5a664e2d3346d699936b4c2265860d32c3029961804cb0c3a5586192ac30a9561844ab0c1a5586052ac31091618748b0c3245861522c30891618b46b0c523586211ac31c89618d44b0c6225862d12c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b96 : chunk7_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk7_b96 state6_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b96 : accumulate 1118959478 4194304 chunk7_b96 state6_b96 = state7_b96 := by
  decide +kernel

private def chunk8_b96 : List Record := records 48 0x247579913abccb9b5e658daf32a6d799832bccb995e60d2ae3049571814ab8c0255c61122e30691718248b8c0245c6211ae30e8d718646b8c2a35c62d12e31489718944b8c7215c6350ae31885718b42b8c7a05c63902e32c7d71973cb8cb1e5c654f2e3287971983ab8cc9c5c660e2e3346d719936b8c0265a6052ad30095698548b4c2245a60d22d30491698148b4c0245a6251ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b96 : chunk8_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk8_b96 state7_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b96 : accumulate 1118959478 4194304 chunk8_b96 state7_b96 = state8_b96 := by
  decide +kernel

private def chunk9_b96 : List Record := records 48 0x2069918e34c8c69a64644cb232065919330c8c89864658bb23285d91942cc8c39f62618fb131279898f36c4c89a62654c313286189962ec4ca976260903030081818a3ec0c41f6061cfb03127981873cc0c71d60634eb031875818e38c0c69c60640db032669819234c0cb1860654c3032861818742bcc1215e62502f31081798640bcc81f5e634faf32079798f3cbcc71e5e650eaf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b96 : chunk9_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk9_b96 state8_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b96 : accumulate 1118959478 4194304 chunk9_b96 state8_b96 = state9_b96 := by
  decide +kernel

private def chunk10_b96 : List Record := records 48 0x1a55a98c2ad4c7946a638a3531a51a98c28d4c7936a6408b530671a18436d0c09b68620cb430e65a18c30d0c59868620c3431a59a1902ad0c814686489b430a7599833accc09d66620e3330e71998538ccc49b6662cd3331a65998c30ccc81766648b3332259998f2cccc8956664ca333225199833ec8c31e64610f323147591883ac8c39d64630e3231671918938c8c71b6462cdb23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b96 : chunk10_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk10_b96 state9_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b96 : accumulate 1118959478 4194304 chunk10_b96 state9_b96 = state10_b96 := by
  decide +kernel

private def chunk11_b96 : List Record := records 40 0x2913b511c4d63412c6d3b4114914321266972f10a9d52f100a15ac1368952b11699e90c5adc92a66a465633246b5710116e4c00a726084b930225c98012e4c186726108383023dc18618e0c40b70604a3730845b98322dcc4906e6247b730451b18b20d8c5106c6248363163db18d1cd8c60d6c600db530c69a98332d4c1196a628bb53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b96 : chunk11_b96.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b96 : ℕ := eval% accumulate 1118959478 4194304 chunk11_b96 state10_b96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b96 : accumulate 1118959478 4194304 chunk11_b96 state10_b96 = state11_b96 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b96 :
    records 568 input96 = chunk0_b96 ++ (chunk1_b96 ++ (chunk2_b96 ++ (chunk3_b96 ++ (chunk4_b96 ++ (chunk5_b96 ++ (chunk6_b96 ++ (chunk7_b96 ++ (chunk8_b96 ++ (chunk9_b96 ++ (chunk10_b96 ++ (chunk11_b96))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid96 : (records 568 input96).all (valid 7) = true := by
  rw [partition_b96]
  simp only [List.all_append, valid0_b96, valid1_b96, valid2_b96, valid3_b96, valid4_b96, valid5_b96, valid6_b96, valid7_b96, valid8_b96, valid9_b96, valid10_b96, valid11_b96, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b96 : state11_b96 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered96 :
    accumulate 1118959478 4194304 (records 568 input96) 0 = mask 4194304 := by
  calc
    accumulate 1118959478 4194304 (records 568 input96) 0 = state11_b96 := by
      rw [partition_b96, accumulate_append, edge0_b96, accumulate_append, edge1_b96, accumulate_append, edge2_b96, accumulate_append, edge3_b96, accumulate_append, edge4_b96, accumulate_append, edge5_b96, accumulate_append, edge6_b96, accumulate_append, edge7_b96, accumulate_append, edge8_b96, accumulate_append, edge9_b96, accumulate_append, edge10_b96, edge11_b96]
    _ = mask 4194304 := lastMask_b96

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage96 (q : ℕ) (lo : 1118959478 ≤ q) (hi : q < 1123153782) :
    Reach weight (range 132) 7 q :=
  certificate 1118959478 4194304 568 input96 witnessValid96 witnessCovered96 q lo hi

private def input97 : ℕ := 0x162e9db08f4699a08c4aa1889e4091888e42ad809c40a180854ca9788b3eb5708c4aa97089210c8ea07648d237220b5b12150d88ab0644004b930421c98918e0c40c7061c5b830a4db98026dcc4116e6247b730659b18526d8c4926c6308b631645b18a20d8c60f6c614d3530869a98134d4c3996a620c3531c55a98d2ad4c8146a63ca3531a51a98f24d4c29b6861cd3431465a18732d0c6186862cc3431c5da1902cd0c79668638b3431e55a19128d0c814686449b430c7599833accc41c6662cdb33126d998636ccc61a66634cb331865998b32ccc79866638c333265d99902eccc99666648b3332259999328ccc31f6460cfb23047d91813ec8c39e64618f323087991823cc8c09e6462ceb230e75918b38c8c51c64638db231a6d918d34c8c8996463ccb232661919230c8c89864658bb23285991942ac8c02062620fb130c7d89893cc4c41e62618f3131c75898d3ac4c61d6262ceb131c71898d38c4c79b6264cd3132269899034c4c79a6264ccb132465899132c4cb1862654c3132861899330c4ca97626090303008181883ec0c39f60630f303127981883cc0c71d60634eb031875818f38c0c69c60640db032669819234c0c89a60650cb032665819630c0ca9860650c3030489798842bcc3a15e6150af30885798a40bcc4a05e62102f31e7d798e3ebcc69f5e644f2f3207979943abcc99d5e648eaf32e71799638bcca1c5e64ce2f32e6d799636bcca9b5e650daf33069799734bcc2255c60d2ae3029571804ab8c2245c60922e30291718048b8c4235c6151ae3088d718b44b8c5225c6390ae31a85718c42b8c8a05c64102e31e81718e40b8cb9f5c658fae3287d71973cb8cb1e5c654f2e3327571983ab8cc9c5c668dae3326d71804cb4c2a55a6112ad30295698748b4c3245a61522d30891698348b4c1245a60522d3108d698746b4c3235a6151ad31889698b44b4c5225a62512d32085698f42b4c7215a64902d32281699040b4c7a05a658fad3287d69973cb4cb1e5a654f2d3347569993ab4cc1d5a668e2d3327169844cb0c1a65860932c3029961804cb0c4a5586212ac30e9561864ab0c2a55860d2ac31291618848b0c3a45861922c3188d618b46b0c523586211ac31c89618d44b0c6225862d12c32485619142b0c7a15864902c3228161983eb0cb9f58660f2c3347561993ab0cd9c58668e2c3069d59824eacc0a7566013ab3129959884cacc3a65661932b30899598c4aacc5a5566292ab3129559884aacc6245662d22b31291598e46acc6a35664912b32289599044acc7a25663912b32885599342acc9215665d02b32c81599540acca2056668fab3327d59983eaccd1e56664f2b33875599b3aacc1a85460942a302a1518050a8c3a7546193aa30a9d51844ea8c1a7546093aa3029d518c4ca8c5a65462932a31299518e4aa8c6a5546312aa32091518f48a8c7245463522a31891519246a8c8a3546411aa31e8d519344a8c9225464512a32e85519642a8caa1546510aa33081519740a8ce1f5466cfaa3347d519c3ca8cd9e54611429306a1498250a4c0a8526014293129d49884ea4c3a7526193a930a9d49844ea4c6265262d3293149949904aa4c7a5526392a931a95499048a4c7a45263922931a91499346a4c923526451a93208d499544a4ca225264912932e85499642a4caa1526610293387d499b3ea4ce9e52670f2933679498b4ea0c527506253a83109d41874ea0c8265063d32831c99418d4ca0c925506452a832095418f4aa0c9a45064922832291419048a0cb23506551a83288d419346a0cba25065912832a89419444a0cca1506610a833481419940a0ce9f50674f283269939924c9cc8a64e64132731e9939954a9cca254e64d2a7324953996489ccaa44e651227326913997469ccb234e6551a733089399b429ccd214e6650a733881399b409ccf1f4e6612a632e9531964a98cc244c65d2263348d31994698cc234c66d1263348931994498cea14c6710a633c81319d4098cd244a66522533091299b4694cd234a6651a533a89299c4494cda24a6790a533e81299e4094ce234866d1a43348d219d4490ce224866d12433e85219e4290cfa04867902433a89199f428ccf2146619d20e72835ca0c7282dca0a72825ca087281dca147084dc21270845c2107083dc20e70835c2176e859ba156e851ba136e849ba196c861b2176c859b2156c851b21d6a871aa1b6a869aa1d68871a21b6887d9a1e668759a206487d921e648858a206288582206088d7a225e8857a265c89572245c8996a255a8916a275889962285689d5a29548a15227548a14a0668c15a30468c0da30268c05a30068c359b0c66c2d9b0a66c259b1264c45931064c3d930e64c518b1362c498b1660c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1d54c71532052c7d4b1e52c89432150c893b214ec8d33224cc912b234acd9dabb47

private def chunk0_b97 : List Record := records 48 0x668c15a30468c0da30268c05a30068c359b0c66c2d9b0a66c259b1264c45931064c3d930e64c518b1362c498b1660c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1d54c71532052c7d4b1e52c89432150c893b214ec8d33224cc912b234acd9dabb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b97 : chunk0_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk0_b97 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b97 : accumulate 1123153782 4194304 chunk0_b97 0 = state0_b97 := by
  decide +kernel

private def chunk1_b97 : List Record := records 48 0x1ce106b842edd0b3742add0a37426dd0937432d90c3642ed90b3642ad90a3643ad50e35436d50d3543ad10e34436d10fb343ccd0eb3440c90fb243cc910b1440c510b0440c111af444bd10af44cb912ae448b9132d44ab5122d44eb1132c450ad13ab452a9142a44ea914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b97 : chunk1_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk1_b97 state0_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b97 : accumulate 1123153782 4194304 chunk1_b97 state0_b97 = state1_b97 := by
  decide +kernel

private def chunk2_b97 : List Record := records 48 0x184698cda24c66912633289319d4298ce214c67902633a81319a4894cca44a6612253368d299a4694cca34a67512533889299b4494cf214a67d02533c81299c4690cda3486691a433a89219c4490cda24867d0a433c85219f4090cf204867512333e85199e428cc33a41ce506b9418e505b9414e504b9410e503b9428e109b8424e108b8420e107b84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b97 : chunk2_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk2_b97 state1_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b97 : accumulate 1123153782 4194304 chunk2_b97 state1_b97 = state2_b97 := by
  decide +kernel

private def chunk3_b97 : List Record := records 48 0x2691419248a0c8a45064122832c8d419546a0ca235064d1a832e89419644a0caa25065112833285419842a0cd205066502833a7d419d3ca0c9a64e6493273229939904c9cc7a64e6552a73289539934a9cc9254e65922732a913994489cc9a44e65d1a732c8d3995469ccc224e66d0a7334853999429cce204e66d02733c7d39984a98cba54c6592a63309131974898cd234c6651a63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b97 : chunk3_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk3_b97 state2_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b97 : accumulate 1123153782 4194304 chunk3_b97 state2_b97 = state3_b97 := by
  decide +kernel

private def chunk4_b97 : List Record := records 48 0x2a1498050a4c4a7526213a930e9d49864ea4c2a7526113a931899498b4ca4c526526412a931e95498e4aa4c6a55264122931e91498e48a4c6a45264d1a93248d499146a4c8235265512932889499244a4cba1526590a932a85499840a4ce1f5266cfa933a79499c3ca4cd9e5262d3a83149d41894ea0c4275061d3a832099418f4ca0c726506353283249541914aa0c8255063d2a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b97 : chunk4_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk4_b97 state3_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b97 : accumulate 1123153782 4194304 chunk4_b97 state3_b97 = state4_b97 := by
  decide +kernel

private def chunk5_b97 : List Record := records 48 0x347959993cacce1d5666ceab306a1518250a8c0a85460142a30e9d51864ea8c2a7546113aa3069d51824ea8c0a75463132a31699518a4ca8c4a6546392aa31a95518c4aa8c8245463d22a31c91518d48a8c624546491aa3228d519046a8c7a35464d12a32489519144a8cba1546590aa32a85519442a8cc205465d02a3387d519b3ea8cd1f54670f2a33679518450a4c1a8526094293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b97 : chunk5_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk5_b97 state4_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b97 : accumulate 1123153782 4194304 chunk5_b97 state4_b97 = state5_b97 := by
  decide +kernel

private def chunk6_b97 : List Record := records 48 0x1889618b44b0c921586450ac31e85619240b0c8a058660fac32e7d61983cb0cd1d58664eac33671619a38b0c1a7566093ab3029d59804eacc4a65662132b30e9959864cacc226566312ab31695598a4aacc4a5566212ab31891598b48acc4a4566391ab31a8d599244acc8a25664112b31e89598e44acca215664d0ab32485599740accb205665502b32881599a3eaccc9f56660fab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b97 : chunk6_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk6_b97 state5_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b97 : accumulate 1123153782 4194304 chunk6_b97 state5_b97 = state6_b97 := by
  decide +kernel

private def chunk7_b97 : List Record := records 48 0x491698148b4c4235a61d1ad30c8d698546b4c6225a62d12d31489698944b4c8215a63d0ad31c85699240b4c8a05a64102d31e8169963eb4ca1f5a65cf2d32c7969953cb4cd1d5a664ead33075699a38b4cc9c5a61132c3069961824cb0c0a65860132c3129561884ab0c3a5586192ac30a9561834ab0c4a45862122c30e91618648b0c6235862d1ac3148d618846b0c7225863512c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b97 : chunk7_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk7_b97 state6_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b97 : accumulate 1123153782 4194304 chunk7_b97 state6_b97 = state7_b97 := by
  decide +kernel

private def chunk8_b97 : List Record := records 48 0x2871799338bccb9b5e658daf32a6d799436bccc1a5e65cd2f3089571834ab8c0a55c6012ae30891718248b8c0a45c60122e3108d718546b8c2235c62d12e31489718e42b8c6a15c6310ae32281719040b8c7a05c63902e32e7d71963eb8ca1f5c65cf2e32c7971953cb8cc9d5c660eae33271719a36b8cc9b5c60132d30a9569844ab4c0a55a61d22d30c91698548b4c2245a60d22d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b97 : chunk8_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk8_b97 state7_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b97 : accumulate 1123153782 4194304 chunk8_b97 state7_b97 = state8_b97 := by
  decide +kernel

private def chunk9_b97 : List Record := records 48 0x1e69899332c4c91962644cb132c61899530c4ca186264cc3132a5d898240c0c02060620fb030e7d818c3cc0c49e60620f3031c75818d3ac0c61d6063ce3031a71819036c0c99a60648d3032269819432c0c99960658c3032a61819430c0c1225e6210af30e85798542bcc2215e62902f31281798840bcc79f5e638faf31a7d79913cbcc81e5e650eaf3267579923abccb9c5e658e2f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b97 : chunk9_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk9_b97 state8_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b97 : accumulate 1123153782 4194304 chunk9_b97 state8_b97 = state9_b97 := by
  decide +kernel

private def chunk10_b97 : List Record := records 48 0x1e61998e30ccc99766640bb33265999922cccc8966664ca3330c7d91833ec8c11f64604fb230e7991863cc8c21e64608f3230279918b3ac8c39d6462ce3231471918e36c8c69b64634d3232265918f32c8c99864648c323226191962ec8ca1664650ab23008189883ec4c31f62624f313107989863cc4c71d62634eb131875898b3ac4c71c62634e3131e6d899334c4c89a62640d313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b97 : chunk10_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk10_b97 state9_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b97 : accumulate 1123153782 4194304 chunk10_b97 state9_b97 = state10_b97 := by
  decide +kernel

private def chunk11_b97 : List Record := records 48 0x1031c18716e0c2936e6009b731045b9891edcc1966c6149b631249b18c22d8c5916c6288363183db18534d4c21a6a604d3530e65a98830d4c7156a634ab532051a98f28d4c6946a63c93530a6da18734d0c5196861ccb431861a18b30d0c71768640b3431e59a18e2cd0c79568644a3432051a19126d0c31d6660ceb331071998b36ccc49b66618db331869998d32ccc6196662ccb33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b97 : chunk11_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk11_b97 state10_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b97 : accumulate 1123153782 4194304 chunk11_b97 state10_b97 = state11_b97 := by
  decide +kernel

private def chunk12_b97 : List Record := records 18 0x58ba76c23d1a6682312a862279024622390ab602710286021532a5e22cfad5c2312aa5c22484323a81d92348dc882d6c48543622ac1910012e4c108726246383

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b97 : chunk12_b97.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b97 : ℕ := eval% accumulate 1123153782 4194304 chunk12_b97 state11_b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b97 : accumulate 1123153782 4194304 chunk12_b97 state11_b97 = state12_b97 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b97 :
    records 594 input97 = chunk0_b97 ++ (chunk1_b97 ++ (chunk2_b97 ++ (chunk3_b97 ++ (chunk4_b97 ++ (chunk5_b97 ++ (chunk6_b97 ++ (chunk7_b97 ++ (chunk8_b97 ++ (chunk9_b97 ++ (chunk10_b97 ++ (chunk11_b97 ++ (chunk12_b97)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid97 : (records 594 input97).all (valid 7) = true := by
  rw [partition_b97]
  simp only [List.all_append, valid0_b97, valid1_b97, valid2_b97, valid3_b97, valid4_b97, valid5_b97, valid6_b97, valid7_b97, valid8_b97, valid9_b97, valid10_b97, valid11_b97, valid12_b97, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b97 : state12_b97 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered97 :
    accumulate 1123153782 4194304 (records 594 input97) 0 = mask 4194304 := by
  calc
    accumulate 1123153782 4194304 (records 594 input97) 0 = state12_b97 := by
      rw [partition_b97, accumulate_append, edge0_b97, accumulate_append, edge1_b97, accumulate_append, edge2_b97, accumulate_append, edge3_b97, accumulate_append, edge4_b97, accumulate_append, edge5_b97, accumulate_append, edge6_b97, accumulate_append, edge7_b97, accumulate_append, edge8_b97, accumulate_append, edge9_b97, accumulate_append, edge10_b97, accumulate_append, edge11_b97, edge12_b97]
    _ = mask 4194304 := lastMask_b97

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage97 (q : ℕ) (lo : 1123153782 ≤ q) (hi : q < 1127348086) :
    Reach weight (range 132) 7 q :=
  certificate 1123153782 4194304 594 input97 witnessValid97 witnessCovered97 q lo hi

private def input98 : ℕ := 0x41654e0482356b84c2254b4449e80458bc021691f91936fc87247c4045b930a25c98212e4c2867260c8b830e39c1871ae0c30d706246383005db9802cdcc0956e608a3731245b98a20dcc4906e61c83731839b9832ed8c3166c614b3630655b1822ad8c3946c6289b630c4db18a24d8c50f6c610db53066da98236d4c39a6a60cd3530e65a98b2ed4c6966a640ab531c51a98f26d4c11d68604eb430a71a18438d0c49a68628cb430e65a18f2ed0c71768640b3431c59a1912ad0c79568640a343027d99823cccc09e6661ceb330a75998a38ccc41c6662cdb33126d998c34ccc69866648bb33225d99932cccca1566648ab332255999328ccc39f64618fb230a7d91833ec8c11f64604fb230e7991863cc8c21e64630eb231675918a3ac8c71c64634e3231671918f34c8c91964640cb231e65919330c8c89864658bb230481898a3ec4c41f6261cfb13147989893cc4c71d62630eb132071898f38c4c71c62640db132469899134c4c81a6264ccb132465899530c4c0216061103030481818140c0c02060628fb03127d818c3cc0c49e6063ceb031c75818d3ac0c89c6064cdb032869819334c0c89a60658cb032a65819432c0cb9860658c3032a61819430c0c1a25e60912f30289798044bcc4a15e61d0af30c85798442bcc5a05e62502f3108179913ebcc79f5e648f2f3207979953abcca1d5e64ceaf32e71799638bcca1c5e65cdaf32c6d799536bccc1a5e65cd2f3009971854ab8c2255c60d2ae3049571814ab8c3245c61522e30891718348b8c1245c60122e3128d718846b8c3a35c6191ae31689718944b8c4225c63d0ae31c85718c42b8c9205c64102e31e8171973eb8cb1f5c654fae3287d71973cb8cb1e5c654f2e3327571983ab8cd1c5c664e2e3346d719936b8c0a65a60132d30c9569854ab4c2255a60d2ad30295698848b4c3a45a61922d30a91698348b4c1245a60522d3168d698a46b4c4a35a6211ad30e8d698c44b4c5a25a62912d32085698f42b4c6a15a64902d32281699040b4cb9f5a658fad32a7d69973cb4cb1e5a668ead3327569983ab4cd1c5a664e2d3346d69844cb0c1a65860932c3029961804cb0c4a55861d2ac30c9561854ab0c2255862922c31291618848b0c3a45861922c3168d618a46b0c7225863512c31889619242b0c8a1586410ac31e85619440b0c9a05864902c3228161983eb0cc9e5866ceac3347561993ab0cd9c586113ab3069d59824eacc0a7566013ab3149959894cacc4265661d32b30c9959854cacc625566292ab31295598c48acc5a45662922b31e8d598e46acc6a35664912b32289599044acc7a2566590ab32a85599442acc9a15665d02b32c81599540acca2056668fab3327d599a3caccc9e56670eab33675598450a8c1a85460942a302a1518050a8c4275461d3aa30c9d51854ea8c2275460d3aa3049d518c4ca8c5a65462932a31299518f4aa8c725546352aa31895519048a8c7a45463922a31a91519246a8c8a3546411aa31e8d519444a8c9a25464912a32e85519642a8caa15466102a3387d519b3ea8ce9e54670f2a33679518550a4c2285260d429304a1498150a4c028526253a93109d49874ea4c327526153a93089d498e4ca4c6a65263132931699498a4ca4c8255263d2a931c95498d4aa4c8a45264122931e91498e48a4c6a45264d1a93248d499146a4c8235265912932a89499444a4c9a2526610a932e85499642a4cca05266102933a7d499c3ea4cd9f52674f2933879499b3ca4c6275062d3a83149d41894ea0c8265063d32831c99418d4ca0c9a5506492a83229541904aa0c7a55064d22832491419148a0cb23506551a83288d419346a0cba25065912832a89419a42a0cca1506610a833681419a40a0cca050674fa833a7941934c9cc9264e64532732099398f4c9ccb254e6552a73289539934a9ccba44e65922732a913994489cc9a44e65d1a732c8d3995469ccca24e66112733685399a429ccca14e67102733681399e3e9ccc254c65d2a633091319a4698cca34c67112633689319a4498cea14c6710a633e81319e4098cd244a6652253388d299b4694cd234a67512533889299b4494cfa14a6790a533e81299e4094ce234866d1a433a89219c4490cfa1486790a433e81219e4090cfa24667912333e8519a04288c3ba40ce902ba408e901ba404e900ba400e907b941ce506b9418e505b9414e504b9410e50a38426e10938422e1083841ee10bb742cdd0ab7428dd09b7432d90c3642ed90b3642ad90eb5438d50db543cd10eb4438d10db443ecd0f33440c90fb2442c51031442c11030446bd112f44cb912ae448b9132d44ab5122d44eb1132c450ad13ab452a9142a44ea91429474a19a30568c11a30368c09a30168c359b0c66c2d9b0a66c259b1264c45931064c3d931462c4d8b1262c59831560c5183195ec617b195cc61731b5ac696b1c58c6d631d56c715b1d54c71532052c7d4b1e52c89432150c893b214ec8d33224cc912b234acd9dabb47

private def chunk0_b98 : List Record := records 48 0x74a19a30568c11a30368c09a30168c359b0c66c2d9b0a66c259b1264c45931064c3d931462c4d8b1262c59831560c5183195ec617b195cc61731b5ac696b1c58c6d631d56c715b1d54c71532052c7d4b1e52c89432150c893b214ec8d33224cc912b234acd9dabb47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b98 : chunk0_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk0_b98 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b98 : accumulate 1127348086 4194304 chunk0_b98 0 = state0_b98 := by
  decide +kernel

private def chunk1_b98 : List Record := records 48 0x10e50a38426e10938422e1083841ee10bb742cdd0ab7428dd09b7432d90c3642ed90b3642ad90eb5438d50db543cd10eb4438d10db443ecd0f33440c90fb2442c51031442c11030446bd112f44cb912ae448b9132d44ab5122d44eb1132c450ad13ab452a9142a44ea914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b98 : chunk1_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk1_b98 state0_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b98 : accumulate 1127348086 4194304 chunk1_b98 state0_b98 = state1_b98 := by
  decide +kernel

private def chunk2_b98 : List Record := records 48 0x1a4698cca34c67112633689319a4498cea14c6710a633e81319e4098cd244a6652253388d299b4694cd234a67512533889299b4494cfa14a6790a533e81299e4094ce234866d1a433a89219c4490cfa1486790a433e81219e4090cfa24667912333e8519a04288c3ba40ce902ba408e901ba404e900ba400e907b941ce506b9418e505b9414e504b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b98 : chunk2_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk2_b98 state1_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b98 : accumulate 1127348086 4194304 chunk2_b98 state1_b98 = state2_b98 := by
  decide +kernel

private def chunk3_b98 : List Record := records 48 0x2095418f4aa0c9a45064922832291419646a0caa3506511a83268d419744a0cb225065512833485419942a0cc215066d02833481419940a0ce9f50674f283269939924c9cc8a64e64132731e9939964a9ccaa54e6512a7326953997489ccb244e655227328913993489ccba34e6591a732a8d3999449ccc224e66d0a7334853999429cce204e66d02733c7d39984a98cba54c6612263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b98 : chunk3_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk3_b98 state2_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b98 : accumulate 1127348086 4194304 chunk3_b98 state2_b98 = state3_b98 := by
  decide +kernel

private def chunk4_b98 : List Record := records 48 0xe9d49864ea4c2a7526113a931c99498d4ca4c6265262d3293149949904aa4c7a5526392a931a95499148a4c8245263d22931c91498d48a4c9a3526491a93228d499046a4cb225265512932889499344a4cc215265d0a932c85499940a4cc2052674fa93387d499b3ea4ce9e52670f2933679498c4ea0c5a7506293a83129d41904ca0c7a65063932831a9941934aa0c925506452a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b98 : chunk4_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk4_b98 state3_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b98 : accumulate 1127348086 4194304 chunk4_b98 state3_b98 = state4_b98 := by
  decide +kernel

private def chunk5_b98 : List Record := records 48 0x8a1518350a8c1285460542a300a151884ea8c3a7546193aa30a9d51844ea8c1a7546093aa31899518b4ca8c5265462532a31e95518e4aa8c6a5546312aa32091518f48a8c7245463522a3248d519146a8c8235463d1aa32889519344a8c9225465d0aa32c85519542a8cc2054670faa3367d519d3ca8ce1e5466cf2a30aa1498450a4c1a852609429302a1498050a4c4a7526213a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b98 : chunk5_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk5_b98 state4_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b98 : accumulate 1127348086 4194304 chunk5_b98 state4_b98 = state5_b98 := by
  decide +kernel

private def chunk6_b98 : List Record := records 48 0x2881619340b0c9205864502c3307d61993cb0cd9d58668eac33275619b38b0c2275660d3ab3049d59814eacc0275662932b3129959884cacc3a65661932b30a99598c4aacc525566252ab31891598b48acc5245663d1ab31c8d598d46acc9225664512b32089598f44accb21566550ab32885599342accba05665902b32a81599440accd1f56664fab3347959993cacce1d5666ceab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b98 : chunk6_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk6_b98 state5_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b98 : accumulate 1127348086 4194304 chunk6_b98 state5_b98 = state6_b98 := by
  decide +kernel

private def chunk7_b98 : List Record := records 48 0x148d698946b4c4235a61d1ad31889698b44b4c5225a6410ad31e85698d42b4c9205a64502d3208169973eb4cb1f5a654fad32e7969963cb4cd1d5a664ead33075699a38b4cc9c5a668dad3089961834cb0c1265860532c3009961894ab0c3a5586192ac30a9561844ab0c5245862522c31091618748b0c3245862d1ac3148d618e44b0c6a25863112c32485619142b0c8215863d0ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b98 : chunk7_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk7_b98 state6_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b98 : accumulate 1127348086 4194304 chunk7_b98 state6_b98 = state7_b98 := by
  decide +kernel

private def chunk8_b98 : List Record := records 48 0x295718648b8c2a45c61122e30691718248b8c0245c6251ae3108d718746b8c3235c62d12e31289718844b8c7a15c6390ae31885719240b8c8205c63d02e32e7d71963eb8ca9f5c650fae32e7971963cb8ca9e5c664eae33075719a38b8cc9c5c668dae3326d71814cb4c0265a6192ad30a9569844ab4c1a55a6052ad31091698748b4c3245a61522d30691698248b4c0a45a62d1ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b98 : chunk8_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk8_b98 state7_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b98 : accumulate 1127348086 4194304 chunk8_b98 state7_b98 = state8_b98 := by
  decide +kernel

private def chunk9_b98 : List Record := records 48 0x187981893cc0c79d60638eb031a75819138c0c99b60650d3032669819134c0cb1960654cb032865819730c0cb1860654c3032861818344bcc1225e60512f30089798942bcc3a15e6190af30885798b40bcc4a05e62102f3227d798f3ebcc91e5e640f2f32a7579943abcc99d5e65ce2f32c71799438bccb9b5e658daf32a6d799834bccb9a5e60132e30a9571844ab8c1a55c6092ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b98 : chunk9_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk9_b98 state8_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b98 : accumulate 1127348086 4194304 chunk9_b98 state8_b98 = state9_b98 := by
  decide +kernel

private def chunk10_b98 : List Record := records 48 0x265199873ec8c31f64614fb23067d91823ec8c09f6461cf3230c7991843cc8c61d6462ceb231475918e38c8c69c6462ce3231e69919232c8c8196463ccb232661919130c8cb17646090313147d89883ec4c39f62628f3131279898e3ac4c61d62640e3131e71898e38c4c81b62648d3132269899034c4c99962648cb132a61898042c0c2206060903030281818040c0c51f60624fb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b98 : chunk10_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk10_b98 state9_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b98 : accumulate 1127348086 4194304 chunk10_b98 state9_b98 = state10_b98 := by
  decide +kernel

private def chunk11_b98 : List Record := records 48 0x455b18728d8c5136c6189b631449b18a1ed8c21b6a60cdb53046da98734d4c19a6a61ccb53165da98d2cd4c8156a638a3531e4da9823ad0c09d68614e3430871a18934d0c5196861ccb431e5da18e2ed0c81668638b3432255a18f2ad0c81468604fb33047999813cccc39d66614eb331471998838ccc59b66624db331869998d30ccc91766644bb33265999942accc91566644ab33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b98 : chunk11_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk11_b98 state10_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b98 : accumulate 1127348086 4194304 chunk11_b98 state10_b98 = state11_b98 := by
  decide +kernel

private def chunk12_b98 : List Record := records 30 0x82ca9c09046ad709844a968893d008b178042d23f2326df90e48f8808b726144b930425c9850ce4c1917061c73830e35c1861ae0c48c70600bb730059b9812adcc1146e6248b731441b98920dcc3906e6307373065db1862cd8c2966c60cab63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b98 : chunk12_b98.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b98 : ℕ := eval% accumulate 1127348086 4194304 chunk12_b98 state11_b98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b98 : accumulate 1127348086 4194304 chunk12_b98 state11_b98 = state12_b98 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b98 :
    records 606 input98 = chunk0_b98 ++ (chunk1_b98 ++ (chunk2_b98 ++ (chunk3_b98 ++ (chunk4_b98 ++ (chunk5_b98 ++ (chunk6_b98 ++ (chunk7_b98 ++ (chunk8_b98 ++ (chunk9_b98 ++ (chunk10_b98 ++ (chunk11_b98 ++ (chunk12_b98)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid98 : (records 606 input98).all (valid 7) = true := by
  rw [partition_b98]
  simp only [List.all_append, valid0_b98, valid1_b98, valid2_b98, valid3_b98, valid4_b98, valid5_b98, valid6_b98, valid7_b98, valid8_b98, valid9_b98, valid10_b98, valid11_b98, valid12_b98, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b98 : state12_b98 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered98 :
    accumulate 1127348086 4194304 (records 606 input98) 0 = mask 4194304 := by
  calc
    accumulate 1127348086 4194304 (records 606 input98) 0 = state12_b98 := by
      rw [partition_b98, accumulate_append, edge0_b98, accumulate_append, edge1_b98, accumulate_append, edge2_b98, accumulate_append, edge3_b98, accumulate_append, edge4_b98, accumulate_append, edge5_b98, accumulate_append, edge6_b98, accumulate_append, edge7_b98, accumulate_append, edge8_b98, accumulate_append, edge9_b98, accumulate_append, edge10_b98, accumulate_append, edge11_b98, edge12_b98]
    _ = mask 4194304 := lastMask_b98

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage98 (q : ℕ) (lo : 1127348086 ≤ q) (hi : q < 1131542390) :
    Reach weight (range 132) 7 q :=
  certificate 1127348086 4194304 606 input98 witnessValid98 witnessCovered98 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1114765174≤q) (hi : q<1131542390) :
    Reach weight (range 132) 7 q := by
  by_cases t95 : q<1118959478
  · exact coverage95 q (by omega) t95
  by_cases t96 : q<1123153782
  · exact coverage96 q (by omega) t96
  by_cases t97 : q<1127348086
  · exact coverage97 q (by omega) t97
  exact coverage98 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
