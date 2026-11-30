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

private def caps8 : List (List (Option ℕ)) := [[none,(some 142171773),none,none,none,none,none],[none,(some 142168887),(some 142171834),none,none,none,none],[none,(some 142165158),(some 142169006),(some 142171953),none,none,none],[none,(some 142157697),(some 142165506),(some 142169354),(some 142172301),none,none],[none,(some 142146466),(some 142158240),(some 142166049),(some 142169897),(some 142172844),none],[none,(some 142133387),(some 142147632),(some 142159406),(some 142167215),(some 142171063),(some 142174010)],[none,(some 142116002),(some 142136334),(some 142150579),(some 142162353),(some 142170162),(some 142174010)],[none,(some 142086973),(some 142119850),(some 142140182),(some 142154427),(some 142166201),(some 142174010)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 142044293),(some 142094782),(some 142127659),(some 142147991),(some 142162236),(some 142174010)],[none,(some 141998376),(some 142056067),(some 142106556),(some 142139433),(some 142159765),(some 142174010)],[none,(some 141928658),(some 142012621),(some 142070312),(some 142120801),(some 142153678),(some 142174010)],[none,(some 141843108),(some 141948990),(some 142032953),(some 142090644),(some 142141133),(some 142174010)],[none,(some 141757659),(some 141875985),(some 141981867),(some 142065830),(some 142123521),(some 142174010)],[none,(some 141645856),(some 141808148),(some 141926474),(some 142032356),(some 142116319),(some 142174010)],[none,(some 141505804),(some 141703547),(some 141865839),(some 141984165),(some 142090047),(some 142174010)],[none,(some 141328341),(some 141589767),(some 141787510),(some 141949802),(some 142068128),(some 142174010)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 141065351),(some 141434223),(some 141695649),(some 141893392),(some 142055684),(some 142174010)],[none,(some 140750092),(some 141183677),(some 141552549),(some 141813975),(some 142011718),(some 142174010)],[none,(some 140443422),(some 140912384),(some 141345969),(some 141714841),(some 141976267),(some 142174010)],[none,(some 140095000),(some 140641165),(some 141110127),(some 141543712),(some 141912584),(some 142174010)],[none,(some 139768267),(some 140356426),(some 140902591),(some 141371553),(some 141805138),(some 142174010)],[none,(some 139457775),(some 140137139),(some 140725298),(some 141271463),(some 141740425),(some 142174010)],[none,(some 138807424),(some 139891360),(some 140570724),(some 141158883),(some 141705048),(some 142174010)],[none,(some 138049303),(some 139276386),(some 140360322),(some 141039686),(some 141627845),(some 142174010)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 137127654),(some 138595468),(some 139822551),(some 140906487),(some 141585851),(some 142174010)],[none,(some 136160392),(some 137715813),(some 139183627),(some 140410710),(some 141494646),(some 142174010)],[none,(some 134786071),(some 136839756),(some 138395177),(some 139862991),(some 141090074),(some 142174010)],[none,(some 133703817),(some 135870007),(some 137923692),(some 139479113),(some 140946927),(some 142174010)],[none,(some 132399345),(some 134930900),(some 137097090),(some 139150775),(some 140706196),(some 142174010)],[none,(some 130925860),(some 133867159),(some 136398714),(some 138564904),(some 140618589),(some 142174010)],[none,(some 129240463),(some 132481281),(some 135422580),(some 137954135),(some 140120325),(some 142174010)],[none,(some 127561877),(some 131294148),(some 134534966),(some 137476265),(some 140007820),(some 142174010)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 125450460),(some 129728067),(some 133460338),(some 136701156),(some 139642455),(some 142174010)],[none,(some 123510002),(some 127982015),(some 132259622),(some 135991893),(some 139232711),(some 142174010)],[none,(some 120906037),(some 126451301),(some 130923314),(some 135200921),(some 138933192),(some 142174010)],[none,(some 118365655),(some 124146855),(some 129692119),(some 134164132),(some 138441739),(some 142174010)],[none,(some 115822349),(some 122097926),(some 127879126),(some 133424390),(some 137896403),(some 142174010)],[none,(some 113565626),(some 120099956),(some 126375533),(some 132156733),(some 137701997),(some 142174010)],[none,(some 109778808),(some 118037639),(some 124571969),(some 130847546),(some 136628746),(some 142174010)],[none,(some 105020016),(some 115324072),(some 123582903),(some 130117233),(some 136392810),(some 142174010)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 99737725),(some 110801216),(some 121105272),(some 129364103),(some 135898433),(some 142174010)],[none,(some 94554725),(some 106013302),(some 117076793),(some 127380849),(some 135639680),(some 142174010)],[none,(some 88808657),(some 101089055),(some 112547632),(some 123611123),(some 133915179),(some 142174010)],[none,(some 83472452),(some 97067488),(some 109347886),(some 120806463),(some 131869954),(some 142174010)],[none,(some 79720664),(some 93776508),(some 107371544),(some 119651942),(some 131110519),(some 142174010)],[none,(some 74246130),(some 90784155),(some 104839999),(some 118435035),(some 130715433),(some 142174010)],[none,(some 67527747),(some 85704707),(some 102242732),(some 116298576),(some 129893612),(some 142174010)],[none,(some 59873351),(some 79808145),(some 97985105),(some 114523130),(some 128578974),(some 142174010)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 51651244),(some 73468387),(some 93403181),(some 111580141),(some 128118166),(some 142174010)],[none,(some 43233836),(some 65707088),(some 87524231),(some 107459025),(some 125635985),(some 142174010)],[none,(some 35241280),(some 59771861),(some 82245113),(some 104062256),(some 123997050),(some 142174010)],[none,(some 27439742),(some 53418240),(some 77948821),(some 100422073),(some 122239216),(some 142174010)],[none,(some 20648503),(some 47374536),(some 73353034),(some 97883615),(some 120356867),(some 142174010)],[none,(some 11757101),(some 42465646),(some 69191679),(some 95170177),(some 119700758),(some 142174010)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 34230353),(some 64938898),(some 91664931),(some 117643429),(some 142174010)],[none,none,(some 21748959),(some 58760934),(some 89469479),(some 116195512),(some 142174010)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 8748491),(some 47727457),(some 84739432),(some 115447977),(some 142174010)],[none,none,none,(some 35474524),(some 74453490),(some 111465465),(some 142174010)],[none,none,none,(some 26191715),(some 66183069),(some 105162035),(some 142174010)],[none,none,none,(some 21128527),(some 63203690),(some 103195044),(some 142174010)],[none,none,none,(some 11619700),(some 60107493),(some 102182656),(some 142174010)],[none,none,none,(some 1596001),(some 51611054),(some 100098847),(some 142174010)],[none,none,none,none,(some 43671164),(some 93686217),(some 142174010)],[none,none,none,none,(some 31729217),(some 93686217),(some 142174010)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 41160963),(some 95452156)],[none,none,none,none,none,(some 41160963),(some 95452156)],[none,none,none,none,none,(some 41160963),(some 95452156)],[none,none,none,none,none,(some 41160963),(some 95452156)],[none,none,none,none,none,(some 41160963),(some 95452156)],[none,none,none,none,none,(some 41160963),(some 95452156)]]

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
private def input99 : ℕ := 0x2049634118715b31026d73111a816301269943013a8d3301068572f12a6572f12a954af12a7562e13c894ad1309d42c11891f91640f886a9764691bb224a5d11d44e88f2b6847d6b120631c98614e4c0117061083830041c1841ce0c40d7060cb3730851b98228dcc3936e6208b73123db9881edcc2176c614b3630c51b18b26d8c6116c63483631a3db18b1ed8c21c6a608e353046da98934d4c41a6a61cd3530a69a98832d4c6186a638bb531a5da98f2cd4c7166a634ab532051a98d28d4c8936a60ceb430c71a18238d0c51a6861ccb431c5da18e2cd0c7956860cf333027999873accc31d66614eb330875998a38ccc41c66618e333186d998b36ccc49b66634d3331669998d32ccc61966644c3332061998f30ccc9166664ca3330e7d91863ec8c21f6460cfb23107991853cc8c61d6462ceb231475918e38c8c69c64630e3231671918e36c8c69b64640d3232665919132c8c81964650c3232661919130c8ca1764654b3230481898140c4c59f62620fb130e7d898b3cc4c61d62640e3131e71898d38c4c89b62640db132469899134c4ca9962654c3132861898440c0c1a06060903030081818c3ec0c61e6063ceb031c75818d3ac0c89c60640e303266d819036c0ca9a60650d3032c65819432c0cb9860654c303008d798244bcc0a25e6210af30c85798b40bcc5205e62502f3108179923ebcc89f5e63cfaf3247979903cbcc79e5e654eaf3287579933abccb1c5e654e2f32871799736bccb1b5e654daf33069799832bcc0265c6152ae3089571834ab8c1255c6052ae30c91718448b8c1a45c60922e30291718a46b8c4a35c6211ae30e8d718646b8c6225c62d12e31489718944b8c8215c63d0ae31c85718d42b8c9205c64502e32081718f40b8cb1f5c65cf2e32c7971953cb8cc9d5c668e2e33271719a36b8cc9b5c61132d3049969814cb4c0265a61d2ad30c9569814ab4c4245a61d22d30c91698448b4c1a45a62d1ad3128d698846b4c3a35a63112d31689698a44b4c8a15a6410ad31c85699340b4c9205a64502d3208169983eb4cb9f5a658fad3307969973cb4cd1d5a664ead33671699a38b4c3265861532c3089961834cb0c0a6586292ac3129561884ab0c3a5586192ac30a95618b48b0c5245862522c31091618748b0c324586311ac3168d618a46b0c7a25863912c31a89618c44b0c9a1586490ac32285619042b0c7a15865502c32681619240b0cc9f58660fac3327961983cb0ce1d5866ceac33475619b38b0c028566113ab3069d59824eacc0a7566013ab3149959894cacc4265661d32b30c99598c4aacc5255663522b31891598b48acc524566411ab31e8d598e46acc6a35664912b32289599044acc7a2566590ab32a85599442acc9a15665d02b32c81599540accd1f56664fab33679599a3caccc9e56670eab300a5518550a8c2285460d42a304a1518150a8c028546253aa3109d51874ea8c327546153aa3089d518d4ca8c5a65462932a32095518f4aa8c725546352aa32291519048a8c7a45463922a31a91519346a8c923546451aa3208d518f46a8caa25465112a32689519244a8cba1546590aa32a85519840a8ce9f54670faa3367d519d3ca8ce1e5466cf2a30ca1498550a4c2285260d429304a1498150a4c028526253a93109d49874ea4c327526153a931c99498d4ca4c6265262d3293229549904aa4c7a5526392a931a95499248a4c8a45264122931e91499346a4c923526451a932c89499544a4ca225264d12933085499742a4cd205266502933081499d3ea4ce1f5266cfa933a79499c3ca4c6275062d3a83149d41894ea0c8a65064132831e99418e4ca0c6a65064d2a83249541914aa0ca245064d22832491419148a0cba3506591a832a8d419446a0cc225065d12832c89419544a0cd21506650a833085419b40a0cd205066502833c7d419d3ea0c9a64e6493273229939964a9ccaa54e6512a7326953997489ccb244e655227328913998469ccba34e6591a7332893998449cce214e66d0a733485399d409cce204e66d02733c7d39984a98cca44c6612263348d31994698ce224c66d12633489319d4298cfa04c6790263349129994894ce234a66d1a533a89299c4494cfa14a6790a533e81299e4094cea3486711a43368d219d4490ce224867d0a433c85219f4090cfa2466791233408511887481dd20674815d2047480dd20274805d20074841ca0f72839ca0d72831ca0b72829ca0972859c21570851c21370849c21170841c20f70861ba176e859ba156e851ba136e869b2196c861b2176c859b2156c875aa1c6a86daa1f68879a21d68871a21b6887d9a1e668819221628818a216088182245e88d7a225e89972255c89172275a8996a255a89d6226588a15a27568a55228548a14a3a500d583b460cd182b4608d181b4604d1873361acd8633616cd8533624c988b2620c987b262ac58a31626c5893162ec18b3062ac18a30632bd8c2f632b98dad634b58e2c636b18eab638ad8eaa638a9902963ea58f29644a190a86449d90a76489991a6644999225646959b3b57

private def chunk0_b99 : List Record := records 48 0x3b460cd182b4608d181b4604d1873361acd8633616cd8533624c988b2620c987b262ac58a31626c5893162ec18b3062ac18a30632bd8c2f632b98dad634b58e2c636b18eab638ad8eaa638a9902963ea58f29644a190a86449d90a76489991a6644999225646959b3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b99 : chunk0_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk0_b99 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b99 : accumulate 1131542390 4194304 chunk0_b99 0 = state0_b99 := by
  decide +kernel

private def chunk1_b99 : List Record := records 48 0x45c2107083dc2186e85dba166e855ba146e84dba1a6c865b2186c85db2166c855b21d6a871aa1b6a87da21e68875a21c6886da21f668799a20648858a20628858220608917a235e8897a265c89572245c89d6a265a8956a275889962285689d5a29548a15228528e940356

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b99 : chunk1_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk1_b99 state0_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b99 : accumulate 1131542390 4194304 chunk1_b99 state0_b99 = state1_b99 := by
  decide +kernel

private def chunk2_b99 : List Record := records 48 0xda24c66912633a85319f4098cf204c66922533291299c4694cda34a67512533889299f4294cf214a67d02533c81299d4690ce234866d1a433a89219c4490cfa1486790a433e81219f448ccf22466810a2310e903ba40ce902ba408e901ba404e900ba400e9083941ee5073941ae50639416e50539412e50b3842ae10a38426e109384

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b99 : chunk2_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk2_b99 state1_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b99 : accumulate 1131542390 4194304 chunk2_b99 state1_b99 = state2_b99 := by
  decide +kernel

private def chunk3_b99 : List Record := records 48 0x2691419248a0c8a45065d1a832c8d419546a0ca235066112832e89419644a0caa2506690a833285419842a0cda05066902833281419e3ea0ce9f5064d3273249939914c9ccb254e6552a73289539934a9ccba44e65922732a913994489ccc234e65d1a732c8d3999449ccc224e6710a733685399a429ccea04e67102733681399e3e9ccc254c66522633091319a4698cca34c6711263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b99 : chunk3_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk3_b99 state2_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b99 : accumulate 1131542390 4194304 chunk3_b99 state2_b99 = state3_b99 := by
  decide +kernel

private def chunk4_b99 : List Record := records 48 0x129d49884ea4c3a7526193a930a9d498e4ca4c6a6526313293169949914aa4c8255263d2a931c95498d4aa4c9245264522932091498f48a4c9a3526491a93228d499644a4caa25265112932689499842a4cba15266902933281499840a4ce9f52670fa93367d499d3ca4ce1e526313a83169d418a4ea0c4a75064532832099418f4ca0c726506353283269541924aa0c8a5506512283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b99 : chunk4_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk4_b99 state3_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b99 : accumulate 1131542390 4194304 chunk4_b99 state3_b99 = state4_b99 := by
  decide +kernel

private def chunk5_b99 : List Record := records 48 0x6a1518250a8c0a85460142a3129d51884ea8c3a7546193aa30a9d51844ea8c6a65462d32a3149951904aa8c7a5546392aa31a95519148a8c8245463d22a31c91518d48a8c9a3546491aa3228d519046a8c7a35465512a32889519344a8c9225465d0aa32c85519542a8cc2054674faa3387d519b3ea8ce9e54670f2a33679518650a4c2a852611429306a1498250a4c0a8526014293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b99 : chunk5_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk5_b99 state4_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b99 : accumulate 1131542390 4194304 chunk5_b99 state4_b99 = state5_b99 := by
  decide +kernel

private def chunk6_b99 : List Record := records 48 0x307d61993cb0cc1e58670eac33675619a3ab0cd9c5860142b3089d59834eacc127566053ab3009d598a4cacc4a65662132b30e9959864cacc625566292ab31a91598c48acc5a45662922b3208d598f46acc723566351ab32489599144acc8225663d12b32c85599542acca215664d0ab32e81599640accaa056668fab3327d599b3caccd1e56664f2b33875598052a8c2a85461142a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b99 : chunk6_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk6_b99 state5_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b99 : accumulate 1131542390 4194304 chunk6_b99 state5_b99 = state6_b99 := by
  decide +kernel

private def chunk7_b99 : List Record := records 48 0x2085698e42b4c9a05a64902d32281699040b4cc1f5a65cfad32c7d69983cb4cb9e5a668ead33275699b38b4cd1c5a61932c30a9961844cb0c1a65860532c3149561894ab0c4255861d2ac30c9561854ab0c5a45862922c31291618848b0c3a45861922c3188d618b46b0c5235863d12c31c89618d44b0c6225864d0ac32485619142b0c8215863d0ac32a81619340b0c92058664fac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b99 : chunk7_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk7_b99 state6_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b99 : accumulate 1131542390 4194304 chunk7_b99 state6_b99 = state7_b99 := by
  decide +kernel

private def chunk8_b99 : List Record := records 48 0x491718148b8c5235c6251ae3108d718746b8c3235c63112e31689718a44b8c4a25c6410ae31e85718e42b8c6a15c64902e32281719040b8c7a05c658fae32e7971963cb8ca9e5c664eae33471719938b8cd1b5c664dae3089969824cb4c0a65a60132d30e9569864ab4c0a55a62122d30e91698648b4c2245a60d22d3168d698946b4c4235a61d1ad31889698b44b4c5225a6450ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b99 : chunk8_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk8_b99 state7_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b99 : accumulate 1131542390 4194304 chunk8_b99 state7_b99 = state8_b99 := by
  decide +kernel

private def chunk9_b99 : List Record := records 48 0x1e75818e3ac0c69d60644e3032071819336c0c81b60654d3032869819632c0ca196065cc3032a61818046bcc1225e60512f31085798642bcc5a05e62902f31281798840bcc91f5e644faf31e7d79923cbcc81e5e63cf2f32a7579943abcc99d5e658e2f32a71799438bccb9b5e658daf32a6d799834bccc195e60132e30a9571844ab8c1a55c6092ae30295718648b8c2245c60d22e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b99 : chunk9_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk9_b99 state8_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b99 : accumulate 1131542390 4194304 chunk9_b99 state8_b99 = state9_b99 := by
  decide +kernel

private def chunk10_b99 : List Record := records 48 0x265199873ec8c31f64610fb23067d91883cc8c29e64630eb231675918a3ac8c71c64634e3231871918b38c8c71b64634db232069919332c8c89964640cb232861919330c8c89864650bb232a59918240c4c0a06262cfb13107d89873ec4c59e62630eb132071898f38c4c69c62644db13206d899234c4c89a62654cb132a61899430c4c2206060d03030481818040c0c61f60630f303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b99 : chunk10_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk10_b99 state9_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b99 : accumulate 1131542390 4194304 chunk10_b99 state9_b99 = state10_b99 := by
  decide +kernel

private def chunk11_b99 : List Record := records 48 0x1a41b18d1ed8c58f6c610e3530471a98236d4c49a6a620d3530e69a98534d4c4196a630c3531c5da98d2ed4c7966a638b3531a55a99028d4c6946a6449b530675a18638d0c11c68628d3430e65a18e2ed0c7166863cab43067999813cccc39d66618eb330a7599843accc51c66620e3330c71998c36ccc59b66624db331a69998b34ccc69966630cb332261999030ccc79866648b333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b99 : chunk11_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk11_b99 state10_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b99 : accumulate 1131542390 4194304 chunk11_b99 state10_b99 = state11_b99 := by
  decide +kernel

private def chunk12_b99 : List Record := records 39 0x1024b1a08c38ad988136b9888d40b180934ca1809d4699808342b9789532b978954aa578953ab1709e44a568984ea1608c48fc8b207c4354bb2348dd91252e88ea2744795b423eb5890318e4c30a726008b830841c18020e0c20e706206b830659b98428dcc1146e61c9b731045b9891edcc40f6e610bb630a59b18628d8c5936c6308b63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b99 : chunk12_b99.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b99 : ℕ := eval% accumulate 1131542390 4194304 chunk12_b99 state11_b99

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b99 : accumulate 1131542390 4194304 chunk12_b99 state11_b99 = state12_b99 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b99 :
    records 615 input99 = chunk0_b99 ++ (chunk1_b99 ++ (chunk2_b99 ++ (chunk3_b99 ++ (chunk4_b99 ++ (chunk5_b99 ++ (chunk6_b99 ++ (chunk7_b99 ++ (chunk8_b99 ++ (chunk9_b99 ++ (chunk10_b99 ++ (chunk11_b99 ++ (chunk12_b99)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid99 : (records 615 input99).all (valid 7) = true := by
  rw [partition_b99]
  simp only [List.all_append, valid0_b99, valid1_b99, valid2_b99, valid3_b99, valid4_b99, valid5_b99, valid6_b99, valid7_b99, valid8_b99, valid9_b99, valid10_b99, valid11_b99, valid12_b99, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b99 : state12_b99 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered99 :
    accumulate 1131542390 4194304 (records 615 input99) 0 = mask 4194304 := by
  calc
    accumulate 1131542390 4194304 (records 615 input99) 0 = state12_b99 := by
      rw [partition_b99, accumulate_append, edge0_b99, accumulate_append, edge1_b99, accumulate_append, edge2_b99, accumulate_append, edge3_b99, accumulate_append, edge4_b99, accumulate_append, edge5_b99, accumulate_append, edge6_b99, accumulate_append, edge7_b99, accumulate_append, edge8_b99, accumulate_append, edge9_b99, accumulate_append, edge10_b99, accumulate_append, edge11_b99, edge12_b99]
    _ = mask 4194304 := lastMask_b99

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage99 (q : ℕ) (lo : 1131542390 ≤ q) (hi : q < 1135736694) :
    Reach weight (range 132) 7 q :=
  certificate 1131542390 4194304 615 input99 witnessValid99 witnessCovered99 q lo hi

private def input100 : ℕ := 0x4d0a56a22c7af6824ca2d6423cd2d6221cfaf602691a95e26d1a85e21122d5c248ead5c26d1295c24513f22495e91248f485af6e45583323cb5892854bc80837460013a30a29c98114e4c1137061c83831239c18b18e0c0976e60cb3730055b98624dcc2926e6248b731045b98c20dcc60f6e62c6b730e59b1842ad8c4146c62c9b631649b18a24d8c60f6c614e3530271a98636d4c29b6a610db531069a98734d4c29a6a618cb531861a98d2ed4c8166a644ab532055a98d2ad4c9146a63ca353204da9843ad0c09d6861ce3430c71a18338d0c11c68604e343106da18a34d0c41a68630cb431665a18932d0c41968638c3431a61a18f2ed0c91668640b3431c59a1902ad0c99468644a3432051a19226d0c89368604fb33087999833cccc09e66600f333127599883accc39d66618eb331671998938ccc41c66630db33146d998d34ccc61a6663ccb33226199932eccca9666650b333245999942accc9956664ca3330c7d91853cc8c61d6462ceb231a71919036c8c79b64634db231e69919332c8c81964654c323286191962ec8c1a06260903130281898040c4c59f62628fb13107d89873ec4c61e62628f3132075898f3ac4c71d6263ce313226d899434c4c89a62654cb132c61899430c4c0a1606010b030881818240c0c0a0606010303187d818a3ec0c61e6062cf3032275818f3ac0c91c60644e3032071819336c0c91b60654d3032869819732c0ca9960650cb032e61819630c0ca98606011af30a89798444bcc1a25e60912f31485798942bcc4215e63102f31681798a40bcc4a05e644faf3207d798f3ebcc99e5e640f2f32675799738bccb1c5e654e2f3306d799736bccb1b5e664d2f33069799832bcc1a65c60932e3029971804cb8c3255c6152ae3069571824ab8c0a55c62122e30e91718648b8c2a45c61122e30691718248b8c5a35c6291ae3128d718846b8c3a35c6191ae31889718a44b8c8215c63d0ae31c85718d42b8c9a05c64902e32281719040b8c7a05c65cfae32c7d71983cb8cb9e5c658f2e3347571993ab8cd9c5c668e2e33271719a36b8c2265a60d32d3029969804cb4c4255a61d2ad30c9569844ab4c4a45a62122d30e91698648b4c2a45a62d1ad3148d698946b4c4235a61d1ad31c89698d44b4c6225a62d12d32485699142b4c8215a63d0ad32681699240b4c8a05a660fad32e7d69983cb4cb9e5a668ead33671699a38b4c0275861d32c30c9961854cb0c1a65860932c30299618b4ab0c525586252ac3109561864ab0c5a45862922c31291618848b0c3a4586391ac31a8d618c46b0c5a3586291ac32089618f44b0c7225863512c32685619242b0c8a15865902c32a81619340b0cc9f58660fac3327961983cb0ce1d5866ceac33475619b38b0c028566153ab3089d59834eacc127566053ab3009d598b4cacc5265662532b3109959874cacc725566352ab31895598b4aacc5255663922b31a91598c48acc5a4566451ab3208d598f46acc723566351ab32689599244acc8a25664112b31e89599742accb21566550ab32885599740accb205665502b3367d599a3eaccc9f5666cf2b33479599c3aacc0295461542a308a1518350a8c1285460542a300a151894ea8c4275461d3aa30c9d51854ea8c7265463532a31899518b4ca8c526546412aa31e95518e4aa8c6a55464522a32091518f48a8c7245463522a3268d519246a8c8a3546411aa32c89519544a8ca225464d12a33085519742a8cc2054674faa3387d519b3ea8ce9e54670f2a33679518750a4c32852615429308a1498350a4c128526054293169d498a4ea4c4a7526213a930e9d49864ea4c726526353293189949924aa4c8a5526412a931e95498e4aa4c9245264522932091498f48a4ca235264d1a93248d499146a4cba25265912932a89499444a4cc215266902933281499840a4ce9f52670fa933a79499c3ca4c6a7506313a83169d418a4ea0c9265064532832099418f4ca0c9a5506492a832295419448a0c9a45064922832e8d419646a0caa3506511a833089419744a0cd21506650a833881419b40a0cd2050678fa83289939934c9cc9264e64532732e9539964a9ccaa54e6512a732e913996489ccaa44e6512273308d3997469ccd224e66512733089399c429ccda14e6690a733a81399c409ccda04e678fa73329531984a98cca44c6612263368d319a4698cca34c67112633689319d4298cfa04c67902633691299a4894cca44a6711a53368d299d4494ce224a67d0a533c85299f4094cea3486711a43368d219d4490cfa1486790a433e89199e448cd02144625d2087481dd20674815d2047480dd20274805d20074841ca0f72839ca0d72831ca0b72829ca1670855c2147084dc21270845c2107083dc2186e85dba166e855ba146e869b2196c861b2176c859b21e6a875aa1c6a86daa1f68879a21d68871a21f668799a20648858a20628858220608917a235e8897a265c89572245c89d6a265a8956a27588996229568a15a27568a55228548a14a3a502d58035610d183b460cd182b4608d181b461ecd873361acd8633616cd8932622c98ab1628c589b162ec18b3062ac18caf630bd8dad634b58e2c636b18eab638ad8eaa638a9902963ea59128642a191276489991a6644999225646959b3b57

private def chunk0_b100 : List Record := records 48 0x27568a55228548a14a3a502d58035610d183b460cd182b4608d181b461ecd873361acd8633616cd8932622c98ab1628c589b162ec18b3062ac18caf630bd8dad634b58e2c636b18eab638ad8eaa638a9902963ea59128642a191276489991a6644999225646959b3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b100 : chunk0_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk0_b100 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b100 : accumulate 1135736694 4194304 chunk0_b100 0 = state0_b100 := by
  decide +kernel

private def chunk1_b100 : List Record := records 48 0x16e5053942ce10ab8428e109b8424e108b8420e107b8430dd0bb742cdd0ab7428dd0d36432d90c3642ed90b3643cd50eb5438d50db543ed10f3443ad10e3443ecd0f33440c910b1440c510b0440c1122f446bd112f44cb912ae448b913ad44cb512ad44eb1132c452ad142b4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b100 : chunk1_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk1_b100 state0_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b100 : accumulate 1135736694 4194304 chunk1_b100 state0_b100 = state1_b100 := by
  decide +kernel

private def chunk2_b100 : List Record := records 48 0x1b409ccf1f4e6652a63309531994898cc244c66d1a63348d31994698ce224c66d12633a85319f4098cf204c66d2253349129994894ce234a66d1a533a89299c4494cfa14a6790a533e81299d4690ce234866d1a433a89219f4290cf214867d12333c8919a04288c4ba410e903ba40ce902ba408e901ba404e900ba400e9083941ee5073941ae506394

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b100 : chunk2_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk2_b100 state1_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b100 : accumulate 1135736694 4194304 chunk2_b100 state1_b100 = state2_b100 := by
  decide +kernel

private def chunk3_b100 : List Record := records 48 0x1a9d418c4ea0c5a7506293a83249941914ca0c8265063d3283269541924aa0c8a55065122832691419248a0cba3506591a832a8d419446a0cc225065d12833485419942a0ce205066d02833481419e3ea0ca264e64d3273249939914c9ccba54e6592a732a9539944a9ccba44e65922732a913994489ccc234e65d1a7334893999449ccc224e6710a733685399a429ccea04e6710273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b100 : chunk3_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk3_b100 state2_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b100 : accumulate 1135736694 4194304 chunk3_b100 state2_b100 = state3_b100 := by
  decide +kernel

private def chunk4_b100 : List Record := records 48 0x3081519d3ea8ce1f5466cfaa33a79519c3ca8cd9e5461d42930ca1498550a4c2285260d429304a1498150a4c5a7526293a93129d49884ea4c3a7526193a931c99498d4ca4c626526492a93229549904aa4c7a5526392a932491499148a4c8245263d2293288d499346a4c923526451a932e89499644a4caa25265112933085499a40a4cca05266102933a7d499c3ea4ce9e52670f293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b100 : chunk4_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk4_b100 state3_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b100 : accumulate 1135736694 4194304 chunk4_b100 state3_b100 = state4_b100 := by
  decide +kernel

private def chunk5_b100 : List Record := records 48 0x2c85599542acca215665d02b32c81599540accd9f56668fab3327d599b3caccd1e56670eab300a5518550a8c2285460d42a304a1518150a8c028546253aa3109d51874ea8c327546153aa31c99518d4ca8c6265462d32a3149951904aa8c7a5546392aa31a95519148a8c8245463d22a31c91518d48a8c9a3546491aa3228d519046a8cb225465512a32889519344a8cc215465d0aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b100 : chunk5_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk5_b100 state4_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b100 : accumulate 1135736694 4194304 chunk5_b100 state4_b100 = state5_b100 := by
  decide +kernel

private def chunk6_b100 : List Record := records 48 0x1c89618d44b0c9a1586490ac32285619640b0caa05864d02c3327d61983eb0cc9e58660f2c33875619b3ab0cd1d5866ce2c300a159854eacc2275660d3ab3049d59814eacc0275662d32b3149959894cacc4265661d32b31c95598d4aacc6255662d2ab31495598e48acc6a45663122b31691599146acc8235663d1ab31c8d598d46acc9a25664912b32289599044acc7a25665d0ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b100 : chunk6_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk6_b100 state5_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b100 : accumulate 1135736694 4194304 chunk6_b100 state5_b100 = state6_b100 := by
  decide +kernel

private def chunk7_b100 : List Record := records 48 0xa91698b46b4c5235a6251ad3108d698746b4c7225a63512d31889698b44b4c9215a6450ad32085698f42b4c9a05a64902d3228169983eb4cb9f5a660f2d32e79699a3ab4cd9c5a668e2d3009d61874cb0c3265861532c3069961824cb0c0a65862d2ac3149561894ab0c425586192ac31691618a48b0c4a45862122c30e91618e46b0c6a3586311ac3168d618a46b0c8225863d12c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b100 : chunk7_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk7_b100 state6_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b100 : accumulate 1135736694 4194304 chunk7_b100 state6_b100 = state7_b100 := by
  decide +kernel

private def chunk8_b100 : List Record := records 48 0x295718848b8c3a45c61922e30a91718448b8c1a45c60922e3168d718a46b8c4a35c6211ae30e8d718646b8c6225c62912e32085718f42b8c7215c6350ae32681719240b8c8a05c64102e31e8171973eb8cb1f5c660f2e32e7971963cb8cd1d5c664eae33671719a38b8cc9c5c668dae3089969834cb4c0a65a60132d3109569874ab4c3255a6112ad31291698848b4c3a45a61922d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b100 : chunk8_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk8_b100 state7_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b100 : accumulate 1135736694 4194304 chunk8_b100 state7_b100 = state8_b100 := by
  decide +kernel

private def chunk9_b100 : List Record := records 48 0x2471819138c0c81c6064cdb03246d819534c0ca1a6065ccb032a65819432c0cb9860658c3032a61818046bcc2a25e61112f30689798244bcc5215e6250af31085798c40bcc5a05e62902f3128179913ebcc81f5e63cfaf3267979903cbcc99d5e65ce2f32c71799538bccc1b5e65cdaf32c6d799934bccc1a5e660caf3069971824cb8c0a65c60132e30c9571854ab8c1a55c6092ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b100 : chunk9_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk9_b100 state8_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b100 : accumulate 1135736694 4194304 chunk9_b100 state8_b100 = state9_b100 := by
  decide +kernel

private def chunk10_b100 : List Record := records 48 0x2655999328ccc31f64614f3231875918b3ac8c69c64640db231e6d918d36c8c79a6464ccb232065919530c8ca1864658bb230681898240c4c0a0626010313167d898a3ec4c41f6261cfb131879898a3cc4c81d6263ceb131c75898f38c4c89b62650d3132269899532c4cb1862650c3130285818042c0c2206060903030281818040c0c61f60628fb031879818b3cc0c89d6063ceb03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b100 : chunk10_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk10_b100 state9_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b100 : accumulate 1135736694 4194304 chunk10_b100 state9_b100 = state10_b100 := by
  decide +kernel

private def chunk11_b100 : List Record := records 48 0x275a18738d0c31c6860ce3430471a18138d0c41b68628d3431069a18c32d0c59968624cb431065a18e30d0c6986863cbb432459a1902cd0c71668640ab432651a19128d0c814686489b43224da1813eccc21e6660cf333027999803cccc49d66620eb330e7599863accc59c66624e3331071998c36ccc51b66634d3331869998f32ccc8986664cbb332a5999942cccc91666650ab33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b100 : chunk11_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk11_b100 state10_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b100 : accumulate 1135736694 4194304 chunk11_b100 state10_b100 = state11_b100 := by
  decide +kernel

private def chunk12_b100 : List Record := records 48 0x16bdb91560cc8f2d624a152f2020dd18004e8c28a726045393044dc18720e0c48e7062c6383025db9832cdcc0156e61893730a49b98922dcc4116e6308373183db98b1adcc3966c610ab631051b18b26d8c5926c6289363183db18538d4c09c6a618db530a6da98436d4c41a6a61cd3530a69a98632d4c6186a634bb532059a9912ad4c8156a634ab532451a98f28d4c8136a610eb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b100 : chunk12_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk12_b100 state11_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b100 : accumulate 1135736694 4194304 chunk12_b100 state11_b100 = state12_b100 := by
  decide +kernel

private def chunk13_b100 : List Record := records 13 0x134295a88b1ebda09328b5908f34b588873ebd809a46a5789b46a1788448b570923ab5709b44a5709144fc89257a44923d2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b100 : chunk13_b100.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b100 : ℕ := eval% accumulate 1135736694 4194304 chunk13_b100 state12_b100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b100 : accumulate 1135736694 4194304 chunk13_b100 state12_b100 = state13_b100 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b100 :
    records 637 input100 = chunk0_b100 ++ (chunk1_b100 ++ (chunk2_b100 ++ (chunk3_b100 ++ (chunk4_b100 ++ (chunk5_b100 ++ (chunk6_b100 ++ (chunk7_b100 ++ (chunk8_b100 ++ (chunk9_b100 ++ (chunk10_b100 ++ (chunk11_b100 ++ (chunk12_b100 ++ (chunk13_b100))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid100 : (records 637 input100).all (valid 7) = true := by
  rw [partition_b100]
  simp only [List.all_append, valid0_b100, valid1_b100, valid2_b100, valid3_b100, valid4_b100, valid5_b100, valid6_b100, valid7_b100, valid8_b100, valid9_b100, valid10_b100, valid11_b100, valid12_b100, valid13_b100, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b100 : state13_b100 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered100 :
    accumulate 1135736694 4194304 (records 637 input100) 0 = mask 4194304 := by
  calc
    accumulate 1135736694 4194304 (records 637 input100) 0 = state13_b100 := by
      rw [partition_b100, accumulate_append, edge0_b100, accumulate_append, edge1_b100, accumulate_append, edge2_b100, accumulate_append, edge3_b100, accumulate_append, edge4_b100, accumulate_append, edge5_b100, accumulate_append, edge6_b100, accumulate_append, edge7_b100, accumulate_append, edge8_b100, accumulate_append, edge9_b100, accumulate_append, edge10_b100, accumulate_append, edge11_b100, accumulate_append, edge12_b100, edge13_b100]
    _ = mask 4194304 := lastMask_b100

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage100 (q : ℕ) (lo : 1135736694 ≤ q) (hi : q < 1139930998) :
    Reach weight (range 132) 7 q :=
  certificate 1135736694 4194304 637 input100 witnessValid100 witnessCovered100 q lo hi

private def input101 : ℕ := 0x188d3b4106994331126d6b113a8923112c755b012e6172f1346d62e10c9d5ae1307962d13a815ac1448d3ac12c5e011a3afc8c207c42d3bd21a99e91052ec86ae6e431737218c9990118e4c30b7261453930229c98412e4c014706188b830241c18a1ce0c50d706186b830659b9822cdcc0166e62893730e49b98722dcc6106e6306b730261b1872ed8c2976c610bb630a55b18a28d8c7116c6288b631a41b18c1ed8c29c6a60ce353086da98734d4c4996a620cb531661a98a30d4c8176a63cbb532255a9902ad4c7956a648a3532051a98638d0c11c68604e343086da18b34d0c41a68630cb431665a18a32d0c71868630c3432459a1902cd0c7966863cab432251a19226d0c21f66604fb330a7999843cccc01e66620eb330c75998b38ccc51b66638d3331a69999032ccc79966638cb33285d99942accc995666010323107d91863ec8c29f64624f323107991873cc8c31e64634eb231875918b3ac8c51d64640e3231e71918e38c8c81b6463cdb231a6d919334c8c91a64644d3231e69919332c8cb1864654c3232c5d91952ec8c0216260d03130081898c3ec4c61e62640eb131e75898e3ac4c91c62644e3131e71899336c4c91b6264cd3132a65899730c4cb18626090b030285818042c0c3206060d03030281818040c0c61f6062cfb03147d818c3cc0c59e60644eb032671819138c0c81c6063ce303266d819136c0ca9a60650d3032669819732c0cb1960654cb032e61819630c0c1235e60d12f30489798b42bcc4a15e6190af3148179923ebcc89f5e640faf31e7d79933cbcc91e5e640f2f32a75799738bcca9c5e65cdaf33269799834bccc195e61132e3069971824cb8c0a65c61d2ae30c9571854ab8c2255c60d2ae3049571814ab8c3a45c61922e30a91718448b8c5a35c6291ae3128d718846b8c6a25c63112e31689718a44b8c8a15c6410ae31e85718d42b8c9a05c64902e3208171983eb8cb9f5c658fae3307971973cb8cd1d5c664eae33671719a38b8c2a65a61132d3049969814cb4c0265a6252ad3109569864ab4c2255a62522d31091698748b4c3245a61522d3188d698b46b4c5235a6251ad31c89698d44b4c6225a6490ad32285699042b4c7a15a65102d32681699240b4c8a05a660fad32e7d699b3ab4cd1d5a664ead3367169814eb0c0275862132c30e9961864cb0c2a65861132c30699618b4ab0c525586252ac30e95618c48b0c5a45862922c31291618848b0c723586351ac3188d618b46b0c8225863d12c31c89618d44b0c921586450ac32c81619540b0ca2058668fac3327d61983eb0cd1e58664f2c33079619c3ab0cd9d5860942b302a159864eacc2a7566113ab3069d59824eacc0a75662d32b3149959894cacc426566392ab31a95598c4aacc5a55663522b31891599146acc8235663d1ab31c8d599344acc9225664512b32e85599642accaa1566510ab33081599740accb205666cfab3347d599c3caccd9e56668f2b304a5518152a8c0295461942a30aa1518450a8c1a85460942a302a1518050a8c527546253aa3109d51874ea8c327546153aa31c99518d4ca8c5a6546412aa31e95518e4aa8c6a55464922a32291519048a8c7a45464d1aa3248d519146a8cba25465912a32a89519444a8c9a2546610aa32e85519a40a8cca05466102a33a7d519c3ea8cd9f54674f2a33879518850a4c3a85261942930aa1498450a4c1a85262d3a93129d49884ea4c3a75263d32931c99498d4ca4c626526492a93229549904aa4c7a55264d22932491499148a4c7a4526551a93288d499346a4c9235265d12932c89499544a4ca22526650a933085499a40a4cca05266102933a7d499c3ea4ce9e526393a831a9d418c4ea0c5a7506293a83249941914ca0c8265063d3283289541934aa0c9255065922832a91419448a0c9a45064922832e8d419646a0caa3506511a833089419744a0cd21506650a833881419b40a0cd2050678fa83289939934c9cc9264e65d2a732c9539954a9cca254e65d22732c913995489cca244e6611a7334893999449ccc224e6710a733685399d409cce204e678fa73329531984a98cd244c66522633091319b4698cd234c6651a633a89319c4498cda24c6790a633a85319f4098cf204c66d2253349129994894cea34a6711a53368d299d4494cfa14a6790a533a8d219c4690cda34867512433e85219e4290cfa24667912334085118974821d20774819d20574811d20374809d20174801d21172841ca0f72839ca0d72831ca0b72829ca1770859c21570851c21370849c21170841c20f70861ba176e859ba156e851ba1a6c865b2186c85db21e6a875aa1c6a86daa1f68879a21d68871a21f668799a21648819221628818a22608858220608957a245e88d7a225e89d72265c89572275a8996a285889d6229568a15a27568a55228548a14a3a504d580b5600d5843460ed1833460ad18234620cd87b361ccd86b3618cd85b3626c98932622c98b3162ac58a31626c58bb062cc18ab0632bd8d2e636b58d2d638b18dac63aad8e2b63ca98eaa638a9902963ea59128642a191a76449d9226646999126648959b3b57

private def chunk0_b101 : List Record := records 48 0x3a504d580b5600d5843460ed1833460ad18234620cd87b361ccd86b3618cd85b3626c98932622c98b3162ac58a31626c58bb062cc18ab0632bd8d2e636b58d2d638b18dac63aad8e2b63ca98eaa638a9902963ea59128642a191a76449d9226646999126648959b3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b101 : chunk0_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk0_b101 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b101 : accumulate 1139930998 4194304 chunk0_b101 0 = state0_b101 := by
  decide +kernel

private def chunk1_b101 : List Record := records 48 0x26e10938422e1083841ee10c3742edd0b3742add0a37434d90cb6430d90bb643cd50eb5438d50db543ed10f3443ad10e3443ecd0f33442c91032442c51031444c110b0440c112af448bd11af444bd13ae44cb912ae44eb5132d450b113ac452ad142b44ead14aa450a914294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b101 : chunk1_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk1_b101 state0_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b101 : accumulate 1139930998 4194304 chunk1_b101 state0_b101 = state1_b101 := by
  decide +kernel

private def chunk2_b101 : List Record := records 48 0xca34c67512633889319b4498cf214c6750a633e81319e4098cda44a66922533291299d4694ce234a66d1a533a89299f4294cf214a6751a43388d219b4690cea24867d0a433c85219f448ccf22466810a2312e9043a40ee9033a40ae9023a406e9013a402e9003a422e5083941ee5073941ae50639416e5053942ee10b3842ae10a384

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b101 : chunk2_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk2_b101 state1_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b101 : accumulate 1139930998 4194304 chunk2_b101 state1_b101 = state2_b101 := by
  decide +kernel

private def chunk3_b101 : List Record := records 48 0x1e9941944aa0c9a5506492a832c91419548a0ca245064d22832491419746a0cb23506551a83288d419844a0cba2506690a833285419c40a0cda05066902833c7d41944c9cc9a64e64932732e9539964a9ccaa54e6512a732e913996489ccaa44e6512273308d399a449ccca24e66112733885399b429ccea04e67102733c7d39994a98cc254c6692263329131984898cda34c6691a63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b101 : chunk3_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk3_b101 state2_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b101 : accumulate 1139930998 4194304 chunk3_b101 state2_b101 = state3_b101 := by
  decide +kernel

private def chunk4_b101 : List Record := records 48 0x3a79519c3ca8c4285261d42930ca1498550a4c2285260d4293169d49894ea4c4275261d3a931e99498e4ca4c6a6526313293249549914aa4c8255263d2a932691499248a4c8a45263d22932a8d499446a4c9a3526491a932e89499644a4caa25265112933285499842a4cd205266502933081499d3ea4ce1f52674f2931c9d418d4ea0c6275062d3a83149d41924ca0c8a6506413283

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b101 : chunk4_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk4_b101 state3_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b101 : accumulate 1139930998 4194304 chunk4_b101 state3_b101 = state4_b101 := by
  decide +kernel

private def chunk5_b101 : List Record := records 48 0x367d599a3eacce1e5666cf2b33479598252a8c0a9546014aa30ca1518550a8c2285460d42a304a1518150a8c028546293aa3129d51884ea8c3a7546193aa30a9d518e4ca8c6a65462d32a32095518f4aa8c725546352aa32491519148a8c8245463d22a3268d519246a8c8a35465d12a32c89519544a8ca225464d12a33085519742a8cd205466502a33081519d3ea8ce1f5466cfaa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b101 : chunk5_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk5_b101 state4_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b101 : accumulate 1139930998 4194304 chunk5_b101 state4_b101 = state5_b101 := by
  decide +kernel

private def chunk6_b101 : List Record := records 48 0x1e89618e44b0c6a2586490ac32285619640b0caa05865102c3347d61993eb0cc1f58668f2c3327961983cb0ce1d5866ceac304a1598150acc327566153ab3089d59834eacc127566053ab31699598a4cacc4a65662132b31c95598d4aacc6255662d2ab31a91598c48acc8a3566411ab31e8d598e46acc9a25664912b32289599742accb21566550ab32885599840accba05665902b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b101 : chunk6_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk6_b101 state5_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b101 : accumulate 1139930998 4194304 chunk6_b101 state5_b101 = state6_b101 := by
  decide +kernel

private def chunk7_b101 : List Record := records 48 0x1291698848b4c3a45a61922d30a91698c46b4c5a35a6291ad3128d698e44b4c6a25a63112d32485699142b4c8215a63d0ad32881699340b4c9205a64502d3307d69973eb4cd9d5a668ead33275699b38b4c0a7586013ac3109961874cb0c3265861532c3089961834cb0c5a5586292ac3129561874ab0c6245862d22c31491618948b0c424586391ac31a8d618c46b0c5a35864112c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b101 : chunk7_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk7_b101 state6_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b101 : accumulate 1139930998 4194304 chunk7_b101 state6_b101 = state7_b101 := by
  decide +kernel

private def chunk8_b101 : List Record := records 48 0x89971834cb8c1265c60532e30e9571864ab8c2a55c6112ae3069571824ab8c0a55c61d22e30c91718548b8c2245c62d1ae3148d718946b8c4235c63512e31889718b44b8c5225c6450ae32085718f42b8c6a15c64d02e32481719040b8cc1f5c65cfae32c7d71983cb8cb9e5c668eae33275719b38b8cd1c5c61532d3089969824cb4c0a65a60132d3129569884ab4c3255a6112ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b101 : chunk8_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk8_b101 state7_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b101 : accumulate 1139930998 4194304 chunk8_b101 state7_b101 = state8_b101 := by
  decide +kernel

private def chunk9_b101 : List Record := records 48 0x485818142c0c0216061903030681818140c0c02060630fb03167d818a3ec0c61e6062cf3032275819338c0c89c60640e3031e71819336c0c89b60654d3032869819334c0cb9960658cb032a65819730c0cb18606091af30689798244bcc5a15e6250af30c85798a40bcc91f5e644faf3207d798f3ebcc99e5e648f2f3207979953abccb9c5e654e2f32e6d799934bccc1a5e660caf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b101 : chunk9_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk9_b101 state8_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b101 : accumulate 1139930998 4194304 chunk9_b101 state8_b101 = state9_b101 := by
  decide +kernel

private def chunk10_b101 : List Record := records 48 0x1c6599942eccca156664cab33008191883ec8c31f64614fb23127991883cc8c39e64618f3231a75918c3ac8c59d64628eb232071918f38c8c71c64640db231e6d918d36c8c99a64648d3232269918f34c8c99964658c3232a6191962ec8ca97646010b130681898040c4c61f62630f3132075898f3ac4c71d62648e3132271898f38c4c99b62648db132669899532c4cb9862658c313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b101 : chunk10_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk10_b101 state9_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b101 : accumulate 1139930998 4194304 chunk10_b101 state9_b101 = state10_b101 := by
  decide +kernel

private def chunk11_b101 : List Record := records 48 0x1445b18d20d8c60f6c614e3530671a98436d4c39a6a624cb531065a98b30d4c5186a640bb531e5da9912ad4c8156a63cab532451a99028d4c31c68608e3430271a18436d0c59a68620d3431865a18b32d0c51968638c3431861a1922cd0c8166863cb3431e55a19128d0c91368610fb33027d99853cccc21e66600f333107599863accc59c66628db331c69998d34ccc8196663ccb33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b101 : chunk11_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk11_b101 state10_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b101 : accumulate 1139930998 4194304 chunk11_b101 state10_b101 = state11_b101 := by
  decide +kernel

private def chunk12_b101 : List Record := records 46 0xc469da0834ca1988936b5889d449188963aad809730b9789a36b170864ead70983cb1689d40ad60a2469d60962f008d1d7e46103e2169de90d4cf4882976435737218b9b90c64cc808c726185b930a29c98114e4c20972600a3830c45c18120e0c50e706286b830c35c1832cdcc1166e600b3731449b98724dcc3916e63083731835b98130d8c3976c614bb63085db1852ad8c5146c6388b63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b101 : chunk12_b101.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b101 : ℕ := eval% accumulate 1139930998 4194304 chunk12_b101 state11_b101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b101 : accumulate 1139930998 4194304 chunk12_b101 state11_b101 = state12_b101 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b101 :
    records 622 input101 = chunk0_b101 ++ (chunk1_b101 ++ (chunk2_b101 ++ (chunk3_b101 ++ (chunk4_b101 ++ (chunk5_b101 ++ (chunk6_b101 ++ (chunk7_b101 ++ (chunk8_b101 ++ (chunk9_b101 ++ (chunk10_b101 ++ (chunk11_b101 ++ (chunk12_b101)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid101 : (records 622 input101).all (valid 7) = true := by
  rw [partition_b101]
  simp only [List.all_append, valid0_b101, valid1_b101, valid2_b101, valid3_b101, valid4_b101, valid5_b101, valid6_b101, valid7_b101, valid8_b101, valid9_b101, valid10_b101, valid11_b101, valid12_b101, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b101 : state12_b101 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered101 :
    accumulate 1139930998 4194304 (records 622 input101) 0 = mask 4194304 := by
  calc
    accumulate 1139930998 4194304 (records 622 input101) 0 = state12_b101 := by
      rw [partition_b101, accumulate_append, edge0_b101, accumulate_append, edge1_b101, accumulate_append, edge2_b101, accumulate_append, edge3_b101, accumulate_append, edge4_b101, accumulate_append, edge5_b101, accumulate_append, edge6_b101, accumulate_append, edge7_b101, accumulate_append, edge8_b101, accumulate_append, edge9_b101, accumulate_append, edge10_b101, accumulate_append, edge11_b101, edge12_b101]
    _ = mask 4194304 := lastMask_b101

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage101 (q : ℕ) (lo : 1139930998 ≤ q) (hi : q < 1144125302) :
    Reach weight (range 132) 7 q :=
  certificate 1139930998 4194304 622 input101 witnessValid101 witnessCovered101 q lo hi

private def input102 : ℕ := 0x4cc1c7a2390267024cf29682204b2662492a664250b2d622211ac602352aa602493a96026d0296025d1a86020d22d5c24d2aa5823c8432186a110e410086a57e4392be23085f11b3ef48728784553bc222a5d90d5ee08d2a7046d5b6234b1a91660cc8caf6440023a30039c98218e4c08c726185b930c29c98326e0c3127060c93830a45c18720e0c40f7061c7b830a3dc18a1ae0c58c7060ca3731249b98b22dcc2176c61cb3631651b18928d8c4146c6309b63164db18a26d8c6916c6347b630675a9813ad4c11c6a604e3531469a98834d4c31a6a62ccb531c61a98d30d4c5986a628c353205da98d2ed4c7166a644ab532051a98f28d4c01e68618eb430675a1813ad0c41c6861ce3430a71a18836d0c51a6862ccb431465a18c30d0c91768648b3432251a1823eccc09f66614f333087999833cccc11e6662ceb33147599883accc31d66630e3331671998d36ccc59b66628db332069998f34ccc71a66634d3331a65999330ccc81866654bb33285d99932eccca9666650ab330081918a3ec8c41f64618fb230a7d918b3cc8c49e64638eb231a75918c3ac8c59d64640e3231e71918d38c8c81b64638db232669919134c8c81a6464ccb232265919730c8cb1864654c3232861919330c8cb17646050b130085898440c4c1a06260903130281898040c4c61f62628fb131c75899138c4c79c6264cdb13246d899534c4ca1a6264cd3132e65899432c4cb98626110b030285818042c0c2206060d03030281818d3ec0c61f6062cfb031c7981923ac0c89d60640eb031e75819338c0c89c60650db03266d819236c0cb9a60654d3032869819632c0ca196065cc303068d798246bcc0a35e6011af30c89798544bcc2225e60912f30289798b42bcc4a15e61d0af31881798b40bcc5205e64cfaf3227d79903ebcc99e5e644f2f32c7579953abcca1d5e664d2f3306979844cb8c1a65c60532e3009971884ab8c3a55c6152ae3089571834ab8c4a45c61d22e30a91718448b8c5a35c6291ae3128d718846b8c7225c63512e31889718b44b8c8a15c6410ae31e85719340b8c9205c64502e33079719a3ab8cc9d5c66ce2e3347171864cb4c2a65a61132d3069969824cb4c0a65a60132d3129569884ab4c3a55a6192ad30a95698a48b4c4a45a62122d30e91698648b4c5a35a6291ad31c89698d44b4c6225a64d0ad32485699142b4c8215a63d0ad32881699340b4c9205a660fad3327969983cb4cd9d5a668ead33275699b38b4c127586053ac3129961884cb0c3a65861932c30a9961844cb0c6255862d2ac3149561894ab0c4255863122c31691618a48b0c4a4586351ac3188d619144b0c8225863d12c31a89619442b0c9a1586490ac32e81619640b0caa05865102c3347d61993eb0cc1f58668f2c33279619c3ab0cd9d5860d42b304a1598150acc0285661d3ab30c9d59854eacc2275660d3ab3049d59814eacc6265662d32b3149959894cacc426566392ab31a95598c4aacc7a45663522b31891599246acc8a3566411ab31e8d599344acc9225664512b32e85599642accaa1566510ab33081599740acce1f5666cfab3347d599c3caccd9e5660d4aa304a5518152a8c0295461d42a30ca1518550a8c2285460d42a304a1518150a8c5a7546293aa3129d51884ea8c3a7546193aa31c99518d4ca8c626546492aa3229551904aa8c7a5546392aa32491519148a8c8245463d22a3288d519346a8c923546451aa32e89519644a8caa25465112a33085519a40a8cca05466102a33a7d519c3ea8ce9e54670f2a312a1498850a4c3a85261942930aa1498450a4c6275262d3a93149d49894ea4c4275261d3a932099498f4ca4c726526353293249549914aa4c8255263d2a932691499248a4c8a45264122931e91499646a4caa3526511a93268d499744a4cb225265512932889499942a4cc215266902933281499d3ea4ce9e526393a831a9d418c4ea0c5a75064d3283249941914ca0c8265063d32832a9541944aa0c9a5506492a832c91419548a0ca245064d22832e8d419646a0caa35066112833685419a42a0cca15067102833681419e3ea0cb264e6553273289939934c9cc9264e65d2a732c9539954a9cca254e65d22732c913995489ccca34e6611a7334893999449ccea14e6710a733685399d409cce204e6692a63329531984a98cd244c66522633091319c4698cda34c6691a633a89319c4498cda24c67d0a633c85319f4098cf204c67122533691299a4894cea34a6711a53368d299d4494cfa14a6790a533a8d219c4690cf224867512433e85219e4290cfa24667912334085118a74825d2087481dd20674815d2047480dd20274805d20074849ca1172841ca0f72839ca0d72831ca0b7285dc21670855c2147084dc21270845c2196e861ba176e859ba156e851ba1a6c865b2186c87daa1e6a875aa1c6a87da21e68875a21f668799a21648819221628818a22608858220608957a245e88d7a225e89d72265c89572275a8996a285889d622a568a55a285689d5a29548a1523a506d58135602d58035610d183b460cd182b4608d188b3620cd87b361ccd86b3618cd89b2624c98b3162ac58a31626c58bb062cc18ab0632bd8d2e636b58d2d638b18eab638ad8faa63ca98eaa640a591a8644a192276469d91276489991a6648959b3b57

private def chunk0_b102 : List Record := records 48 0x29548a1523a506d58135602d58035610d183b460cd182b4608d188b3620cd87b361ccd86b3618cd89b2624c98b3162ac58a31626c58bb062cc18ab0632bd8d2e636b58d2d638b18eab638ad8faa63ca98eaa640a591a8644a192276469d91276489991a6648959b3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b102 : chunk0_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk0_b102 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b102 : accumulate 1144125302 4194304 chunk0_b102 0 = state0_b102 := by
  decide +kernel

private def chunk1_b102 : List Record := records 48 0x16e50bb842ce10ab8428e109b8424e108b8432dd0c3742edd0b3742add0a37434d90cb6430d90fb543cd50eb5438d50fb443cd10eb443ecd0f33442c91032442c51031444c110b0440c112af448bd11af444bd13ae44cb912ae44eb5132d450b113ac454ad14ab450ad13ab4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b102 : chunk1_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk1_b102 state0_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b102 : accumulate 1144125302 4194304 chunk1_b102 state0_b102 = state1_b102 := by
  decide +kernel

private def chunk2_b102 : List Record := records 48 0xca44c6612263388d319b4698cd234c67512633889319b4498cfa14c6790a633e81319e4098ce244a66d22533491299d4694ce234a66d1a533a89299f4294cf214a6751a43388d219e4490cea24867d0a433c85219f448ccf22466810a2314e904ba410e903ba40ce902ba408e901ba404e900ba400e90939422e5083941ee5073941ae506394

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b102 : chunk2_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk2_b102 state1_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b102 : accumulate 1144125302 4194304 chunk2_b102 state1_b102 = state2_b102 := by
  decide +kernel

private def chunk3_b102 : List Record := records 48 0x269941924ca0c8a65064132831e9941954aa0ca255064d2a832495419648a0caa45065122832691419746a0cb23506551a833089419b42a0cd21506650a833881419b40a0cf1f5065932732a9939944c9cc9a64e64932732e9539964a9ccaa54e6512a732e913996489ccaa44e6651a73308d399a449ccca24e6750a733885399b429ccea04e6710273349531994a98cc254c6692263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b102 : chunk3_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk3_b102 state2_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b102 : accumulate 1144125302 4194304 chunk3_b102 state2_b102 = state3_b102 := by
  decide +kernel

private def chunk4_b102 : List Record := records 48 0x3081519d3ea8ce1f54674f2a33879518950a4c4285261d42930ca1498550a4c228526313a93169d498a4ea4c4a7526213a930e9d49904ca4c7a65263932931a9949924aa4c8a5526412a931e95499348a4c9245264522932091498f48a4cb23526551a93288d499346a4cba25265912932a89499444a4cca1526610a933481499940a4ce9f52674f2931c9d418d4ea0c6275062d3a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b102 : chunk4_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk4_b102 state3_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b102 : accumulate 1144125302 4194304 chunk4_b102 state3_b102 = state4_b102 := by
  decide +kernel

private def chunk5_b102 : List Record := records 48 0x2885599840accba056670fab3367d599a3eacce1e5666cf2b306a5518252a8c0a9546014aa30ea1518650a8c2a85461142a306a1518250a8c0a85462d3aa3149d51894ea8c4275461d3aa30c9d518e4ca8c6a65463132a3249551914aa8c8255463d2aa31c95519248a8c8a45464122a31e91519446a8c9a3546491aa3228d519744a8cb225465512a32889519842a8cd205466502a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b102 : chunk5_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk5_b102 state4_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b102 : accumulate 1144125302 4194304 chunk5_b102 state4_b102 = state5_b102 := by
  decide +kernel

private def chunk6_b102 : List Record := records 48 0x1e89618d44b0ca215864d0ac32485619740b0cb205865502c32881619a3eb0cc9f58660fac3347961993cb0ce1d5866ceac306a1598250acc0a85660142b30e9d59864eacc2a7566113ab3069d59824eacc0a75663132b31699598a4cacc4a65662132b31c95598d4aacc6255663d22b31a91598c48acc923566451ab3208d598f46acc9a25664912b32289599742accb21566550ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b102 : chunk6_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk6_b102 state5_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b102 : accumulate 1144125302 4194304 chunk6_b102 state5_b102 = state6_b102 := by
  decide +kernel

private def chunk7_b102 : List Record := records 48 0xc9569854ab4c5245a62522d31091698748b4c3245a62d1ad3148d698e44b4c6a25a63112d32685699242b4c8a15a6410ad31e85699440b4c9a05a64902d3307d69993cb4cc1e5a66cead3347569993ab4cd9c5a6093ac3029d61894cb0c4265861d32c30c9961854cb0c226586312ac31695618a4ab0c4a5586212ac31891618b48b0c5245862522c31a8d618c46b0c8a25864112c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b102 : chunk7_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk7_b102 state6_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b102 : accumulate 1144125302 4194304 chunk7_b102 state6_b102 = state7_b102 := by
  decide +kernel

private def chunk8_b102 : List Record := records 48 0x227979963abcca9d5e650eaf33269799834bcc2265c60d32e3029971804cb8c4255c61d2ae30a9571844ab8c1a55c62522e30e91718548b8c2245c62d1ae3148d718946b8c4235c63912e31a89718c44b8c5a25c6450ae32085718f42b8c9a05c64902e3228171983cb8cd1d5c664eae33671719a38b8c3265a61532d3089969834cb4c1265a60532d3009969894ab4c4255a61d2ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b102 : chunk8_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk8_b102 state7_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b102 : accumulate 1144125302 4194304 chunk8_b102 state7_b102 = state8_b102 := by
  decide +kernel

private def chunk9_b102 : List Record := records 48 0x2669899732c4ca196265cc3130885818142c0c0216061103030681818140c0c69f60630fb03167d818e3cc0c91d60644eb032075818f3ac0c99c60644e303286d819336c0c91b6065cd3032a69819434c0cb1960650cb032e61818346bcc1235e6051af3008d798644bcc2a25e61112f30489798144bcc5a15e6250af30e85798c40bcc5a05e62902f3267d79913ebcc81f5e64cf2f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b102 : chunk9_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk9_b102 state8_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b102 : accumulate 1144125302 4194304 chunk9_b102 state8_b102 = state9_b102 := by
  decide +kernel

private def chunk10_b102 : List Record := records 48 0x2a5d99942eccc99766654b3332855998040c8c51f64620fb230c7d91853ec8c59e64624f3231c75918d3ac8c61d6462ceb232071918f38c8c69c64640db231c6d919334c8c89a64640d3232665919132c8cb9864658c3232a61919430c8c99864658bb230285898042c4c2206260d03130481898140c4c02062630fb13147d898e3ac4c89c6263ce313266d899236c4ca9a62650d313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b102 : chunk10_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk10_b102 state9_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b102 : accumulate 1144125302 4194304 chunk10_b102 state9_b102 = state10_b102 := by
  decide +kernel

private def chunk11_b102 : List Record := records 48 0x1665a98e30d4c6986a62cc3531461a9902ed4c6976a638b3532255a99028d4c7946a600f3430c75a1833ad0c09d68620e3430e71a18538d0c41b68628d3431665a18a32d0c61868648bb432459a19128d0c11f66604fb330a7999843cccc19e66608f3331675998a3accc41d66618eb331871998b38ccc69b6662cdb33146d999034ccc79a66638d3331a69998d32ccc99866640c333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b102 : chunk11_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk11_b102 state10_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b102 : accumulate 1144125302 4194304 chunk11_b102 state10_b102 = state11_b102 := by
  decide +kernel

private def chunk12_b102 : List Record := records 48 0x1c95f11842f88d9f7a43943c22a9de11152ec86af70469538236adb11a58d48b30664657b220011d1801ce4c10c7260463930c2dc98614e4c1937061893830649c18522e0c390706207b830e3dc1851ee0c50d7062c63830651b98924dcc5916e610bb630e59b18b28d8c4946c620a363184db18b26d8c5136c6348b631a3db1833ad4c09d6a608e3530271a98a34d4c41a6a618d353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b102 : chunk12_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk12_b102 state11_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b102 : accumulate 1144125302 4194304 chunk12_b102 state11_b102 = state12_b102 := by
  decide +kernel

private def chunk13_b102 : List Record := records 17 0x2660e3d11c81338126794b41102593312495332128596b11108d63011a955301249d4b0136814b012e8d430106916ae1269552c11e42190c35088720804352bf2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b102 : chunk13_b102.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b102 : ℕ := eval% accumulate 1144125302 4194304 chunk13_b102 state12_b102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b102 : accumulate 1144125302 4194304 chunk13_b102 state12_b102 = state13_b102 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b102 :
    records 641 input102 = chunk0_b102 ++ (chunk1_b102 ++ (chunk2_b102 ++ (chunk3_b102 ++ (chunk4_b102 ++ (chunk5_b102 ++ (chunk6_b102 ++ (chunk7_b102 ++ (chunk8_b102 ++ (chunk9_b102 ++ (chunk10_b102 ++ (chunk11_b102 ++ (chunk12_b102 ++ (chunk13_b102))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid102 : (records 641 input102).all (valid 7) = true := by
  rw [partition_b102]
  simp only [List.all_append, valid0_b102, valid1_b102, valid2_b102, valid3_b102, valid4_b102, valid5_b102, valid6_b102, valid7_b102, valid8_b102, valid9_b102, valid10_b102, valid11_b102, valid12_b102, valid13_b102, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b102 : state13_b102 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered102 :
    accumulate 1144125302 4194304 (records 641 input102) 0 = mask 4194304 := by
  calc
    accumulate 1144125302 4194304 (records 641 input102) 0 = state13_b102 := by
      rw [partition_b102, accumulate_append, edge0_b102, accumulate_append, edge1_b102, accumulate_append, edge2_b102, accumulate_append, edge3_b102, accumulate_append, edge4_b102, accumulate_append, edge5_b102, accumulate_append, edge6_b102, accumulate_append, edge7_b102, accumulate_append, edge8_b102, accumulate_append, edge9_b102, accumulate_append, edge10_b102, accumulate_append, edge11_b102, accumulate_append, edge12_b102, edge13_b102]
    _ = mask 4194304 := lastMask_b102

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage102 (q : ℕ) (lo : 1144125302 ≤ q) (hi : q < 1148319606) :
    Reach weight (range 132) 7 q :=
  certificate 1144125302 4194304 641 input102 witnessValid102 witnessCovered102 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1131542390≤q) (hi : q<1148319606) :
    Reach weight (range 132) 7 q := by
  by_cases t99 : q<1135736694
  · exact coverage99 q (by omega) t99
  by_cases t100 : q<1139930998
  · exact coverage100 q (by omega) t100
  by_cases t101 : q<1144125302
  · exact coverage101 q (by omega) t101
  exact coverage102 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
