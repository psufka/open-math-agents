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

private def caps8 : List (List (Option ℕ)) := [[none,(some 150560381),none,none,none,none,none],[none,(some 150557495),(some 150560442),none,none,none,none],[none,(some 150553766),(some 150557614),(some 150560561),none,none,none],[none,(some 150546305),(some 150554114),(some 150557962),(some 150560909),none,none],[none,(some 150535074),(some 150546848),(some 150554657),(some 150558505),(some 150561452),none],[none,(some 150521995),(some 150536240),(some 150548014),(some 150555823),(some 150559671),(some 150562618)],[none,(some 150504610),(some 150524942),(some 150539187),(some 150550961),(some 150558770),(some 150562618)],[none,(some 150475581),(some 150508458),(some 150528790),(some 150543035),(some 150554809),(some 150562618)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 150432901),(some 150483390),(some 150516267),(some 150536599),(some 150550844),(some 150562618)],[none,(some 150386984),(some 150444675),(some 150495164),(some 150528041),(some 150548373),(some 150562618)],[none,(some 150317266),(some 150401229),(some 150458920),(some 150509409),(some 150542286),(some 150562618)],[none,(some 150231716),(some 150337598),(some 150421561),(some 150479252),(some 150529741),(some 150562618)],[none,(some 150146267),(some 150264593),(some 150370475),(some 150454438),(some 150512129),(some 150562618)],[none,(some 150034464),(some 150196756),(some 150315082),(some 150420964),(some 150504927),(some 150562618)],[none,(some 149894412),(some 150092155),(some 150254447),(some 150372773),(some 150478655),(some 150562618)],[none,(some 149716949),(some 149978375),(some 150176118),(some 150338410),(some 150456736),(some 150562618)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 149453959),(some 149822831),(some 150084257),(some 150282000),(some 150444292),(some 150562618)],[none,(some 149138700),(some 149572285),(some 149941157),(some 150202583),(some 150400326),(some 150562618)],[none,(some 148832030),(some 149300992),(some 149734577),(some 150103449),(some 150364875),(some 150562618)],[none,(some 148483608),(some 149029773),(some 149498735),(some 149932320),(some 150301192),(some 150562618)],[none,(some 148156875),(some 148745034),(some 149291199),(some 149760161),(some 150193746),(some 150562618)],[none,(some 147846383),(some 148525747),(some 149113906),(some 149660071),(some 150129033),(some 150562618)],[none,(some 147196032),(some 148279968),(some 148959332),(some 149547491),(some 150093656),(some 150562618)],[none,(some 146437911),(some 147664994),(some 148748930),(some 149428294),(some 150016453),(some 150562618)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 145516262),(some 146984076),(some 148211159),(some 149295095),(some 149974459),(some 150562618)],[none,(some 144549000),(some 146104421),(some 147572235),(some 148799318),(some 149883254),(some 150562618)],[none,(some 143174679),(some 145228364),(some 146783785),(some 148251599),(some 149478682),(some 150562618)],[none,(some 142092425),(some 144258615),(some 146312300),(some 147867721),(some 149335535),(some 150562618)],[none,(some 140787953),(some 143319508),(some 145485698),(some 147539383),(some 149094804),(some 150562618)],[none,(some 139314468),(some 142255767),(some 144787322),(some 146953512),(some 149007197),(some 150562618)],[none,(some 137629071),(some 140869889),(some 143811188),(some 146342743),(some 148508933),(some 150562618)],[none,(some 135950485),(some 139682756),(some 142923574),(some 145864873),(some 148396428),(some 150562618)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 133839068),(some 138116675),(some 141848946),(some 145089764),(some 148031063),(some 150562618)],[none,(some 131898610),(some 136370623),(some 140648230),(some 144380501),(some 147621319),(some 150562618)],[none,(some 129294645),(some 134839909),(some 139311922),(some 143589529),(some 147321800),(some 150562618)],[none,(some 126754263),(some 132535463),(some 138080727),(some 142552740),(some 146830347),(some 150562618)],[none,(some 124210957),(some 130486534),(some 136267734),(some 141812998),(some 146285011),(some 150562618)],[none,(some 121954234),(some 128488564),(some 134764141),(some 140545341),(some 146090605),(some 150562618)],[none,(some 118167416),(some 126426247),(some 132960577),(some 139236154),(some 145017354),(some 150562618)],[none,(some 113408624),(some 123712680),(some 131971511),(some 138505841),(some 144781418),(some 150562618)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 108126333),(some 119189824),(some 129493880),(some 137752711),(some 144287041),(some 150562618)],[none,(some 102943333),(some 114401910),(some 125465401),(some 135769457),(some 144028288),(some 150562618)],[none,(some 97197265),(some 109477663),(some 120936240),(some 131999731),(some 142303787),(some 150562618)],[none,(some 91861060),(some 105456096),(some 117736494),(some 129195071),(some 140258562),(some 150562618)],[none,(some 88109272),(some 102165116),(some 115760152),(some 128040550),(some 139499127),(some 150562618)],[none,(some 82634738),(some 99172763),(some 113228607),(some 126823643),(some 139104041),(some 150562618)],[none,(some 75916355),(some 94093315),(some 110631340),(some 124687184),(some 138282220),(some 150562618)],[none,(some 68261959),(some 88196753),(some 106373713),(some 122911738),(some 136967582),(some 150562618)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 60039852),(some 81856995),(some 101791789),(some 119968749),(some 136506774),(some 150562618)],[none,(some 51622444),(some 74095696),(some 95912839),(some 115847633),(some 134024593),(some 150562618)],[none,(some 43629888),(some 68160469),(some 90633721),(some 112450864),(some 132385658),(some 150562618)],[none,(some 35828350),(some 61806848),(some 86337429),(some 108810681),(some 130627824),(some 150562618)],[none,(some 29037111),(some 55763144),(some 81741642),(some 106272223),(some 128745475),(some 150562618)],[none,(some 20145709),(some 50854254),(some 77580287),(some 103558785),(some 128089366),(some 150562618)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,(some 5606986),(some 42618961),(some 73327506),(some 100053539),(some 126032037),(some 150562618)],[none,none,(some 30137567),(some 67149542),(some 97858087),(some 124584120),(some 150562618)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 17137099),(some 56116065),(some 93128040),(some 123836585),(some 150562618)],[none,none,(some 3871778),(some 43863132),(some 82842098),(some 119854073),(some 150562618)],[none,none,none,(some 34580323),(some 74571677),(some 113550643),(some 150562618)],[none,none,none,(some 29517135),(some 71592298),(some 111583652),(some 150562618)],[none,none,none,(some 18481048),(some 68496101),(some 110571264),(some 150562618)],[none,none,none,(some 1577103),(some 58472402),(some 108487455),(some 150562618)],[none,none,none,none,(some 43652266),(some 100547565),(some 150562618)],[none,none,none,none,(some 31760623),(some 93667319),(some 150562618)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,none,(some 51819675),(some 112229372)],[none,none,none,none,none,(some 50414857),(some 112229372)],[none,none,none,none,none,(some 47531860),(some 112229372)],[none,none,none,none,none,(some 43019738),(some 112229372)],[none,none,none,none,none,(some 40344742),(some 112229372)],[none,none,none,none,none,(some 40344742),(some 112229372)]]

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
private def input103 : ℕ := 0xb9d4ed444264ed043a752c84c1a54c44fa050c0499e5abc491e5ab847a358b8469586440d4122a6a01173cfc8aa27c4317b8230bda1030ce8c0867460473930e2dc98616e4c30a7261093830249c18222e0c3166e614b3730255b98626dcc4126e6248b73183db98132d8c2986c604c3630e5db18a2cd8c4966c61cb3631055b18a28d8c4946c620a3630e51b18c26d8c5936c63893631a49b18c22d8c70f6c61ce3530c71a98338d4c09c6a624db530a6da98834d4c6196a62ccb531465a98c30d4c7976a638bb531e59a99328d4c9146a644a3532051a99226d4c01f68618eb430675a1813ad0c31c68614e343126da18836d0c31b68634cb431865a19030d0c69868648bb432459a1912cd0c99568644a3430c7d99853eccc21f6661cf3330c7999853cccc21e66608f3331675998a3accc49d66630e3331671998a38ccc71b66634db332069998f34ccc79966648c3332261999030cccb1766654bb33285d99932eccca1666650ab330481918040c8c59f64628fb23107d91873ec8c31f6462cf323147991893cc8c39e64630eb232071918f38c8c69c64648db23226d918f36c8c89a64650cb232665919730c8ca18646090b130085898340c4c1206260503130081898c3ec4c59f62628fb131c79898c3cc4c89d62640eb131e75899338c4c89c62640e313246d899136c4ca9a62650d3132669899732c4ca196265cc3130885818242c0c0216062103030e81818640c0c2a06061103031a7d818c3ec0c61e60644eb032075818f3ac0c99c6064cdb032c69819534c0ca1a6065ccb032c65818048bcc2235e60d1af3048d798146bcc0235e61912f30a89798344bcc1225e62d0af31485798942bcc4215e63102f31681798a40bcc99f5e644faf3287979923cbccb9d5e660e2f32e71799934bccc1a5e61532e3089971834cb8c0a65c60132e3109571874ab8c3255c6152ae30895718a48b8c4a45c62122e30e91718648b8c2a45c6311ae3168d718946b8c7225c63512e32485719142b8c8215c63d0ae32681719240b8c8a05c660fae32e7d71983cb8cd9d5c668eae33275719b38b8c3265a61532d3089969824cb4c0a65a6292ad3109569874ab4c3255a62d22d31491698948b4c4245a61d22d31a8d698c46b4c5235a63d12d31c89698d44b4c9a15a6490ad32285699042b4caa05a65102d3268169993eb4cc1f5a664f2d33079699c3ab4cd1d5a66ce2d3069d61824eb0c0a7586013ac3129961884cb0c3a65861932c30a99618c4ab0c5a5586292ac31295618c48b0c5a45862922c31e8d618e46b0c6a3586311ac32489619144b0c8225863d12c32a85619442b0c9a1586490ac32e81619640b0caa05865102c3347d61993eb0cd1e58664f2c33875619b3ab0c2285660d42b304a1598150acc028566213ab30e9d59864eacc2a7566113ab3069d59824eacc0a75663132b31699598a4cacc4a6566392ab31a95598c4aacc8245663d22b31c91598d48acc923566451ab3208d598f46acca225664d12b32489599742accb21566550ab33081599c3eaccd9f56674f2b33879599b3cacc2295460d4aa304a5518152a8c0295462142a30ea1518650a8c2285462d3aa3149d51894ea8c4275461d3aa32099518f4ca8c7265463532a3189951924aa8c8a5546412aa31e95519348a8c9245464522a32091518f48a8caa3546511aa3268d519246a8cba25465912a32a89519444a8cca1546610aa33481519940a8ce9f54670faa33a79518950a4c4285261d42930ca1498550a4c6275262d3a93149d49894ea4c8265263d32931c99498d4ca4c9a5526492a93229549904aa4c7a55264d22932491499148a4cb23526511a93268d499744a4cb225265512933485499942a4cc215266d02933481499940a4ce9f52674f2931c9d418d4ea0c6275064d3283249941914ca0c8265063d32832c9541954aa0ca255064d2a832e91419648a0caa45065122832e8d419646a0caa35066512833089419b42a0cd21506650a833a81419c40a0cda050678fa832c9939954c9cca264e64d32732e9539964a9ccaa54e66122732e913996489ccca34e6611a7334893999449ccea14e6710a733685399d409ccd254c6652a633095319a4898cca44c6711a63368d319a4698cea24c67112633689319f4298cf214c67d02633c81319c4894cda44a66922533a8d299c4694cf224a67512533e85299e4294cea3486711a433e89219e4490cfa14867d12333c8919a0428cd0214462dd20a74825d2087481dd20674815d2047480dd20274805d20074849ca1172841ca0f72839ca0d72831ca1770859c21570851c21370849c21170865ba186e85dba166e855ba1b6c869b2196c861b21f6a879aa1d6a871aa1f68879a21d688819a1f668799a21648819222628858a206288982216088182255e8917a235e8897a275c89972275a8996a285889d622a568a55a285689d5a29548a1523a506d58135602d58035612d1843460ed1833460ad188b3620cd87b361ccd86b3628c989b2624c98b3162ac58a3162ec18b3062ac18d2f634b98dad634b58eac638b18f2b63aad8e2b63ea98f2a63aa99029646a191286489d91a76449d9226646999b3b57

private def chunk0_b103 : List Record := records 48 0x29548a1523a506d58135602d58035612d1843460ed1833460ad188b3620cd87b361ccd86b3628c989b2624c98b3162ac58a3162ec18b3062ac18d2f634b98dad634b58eac638b18f2b63aad8e2b63ea98f2a63aa99029646a191286489d91a76449d9226646999b3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b103 : chunk0_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk0_b103 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b103 : accumulate 1148319606 4194304 chunk0_b103 0 = state0_b103 := by
  decide +kernel

private def chunk1_b103 : List Record := records 48 0x2ee10b3842ae10a38426e10938422e10cb7430dd0bb742cdd0ab7436d90d36432d90c3643ed50f3543ad50e3543ed10f3443ad1103343ecd0f33442c91032444c510b1440c51130442c1103044abd122f446bd112f44eb9132e44eb5132d450b113ac454ad14ab450ad13ab4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b103 : chunk1_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk1_b103 state0_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b103 : accumulate 1148319606 4194304 chunk1_b103 state0_b103 = state1_b103 := by
  decide +kernel

private def chunk2_b103 : List Record := records 48 0x194898ce234c66d1a63348d319d4498ce224c66d12633e85319e4298cfa04c67902633891299b4894cd244a6751a53388d299e4494cea24a67d0a533c85299d4690ce234867d12433c89219f4290cfa2466791233408519a04288c5ba414e904ba410e903ba40ce902ba408e901ba404e900ba400e90939422e5083941ee5073941ae506394

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b103 : chunk2_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk2_b103 state1_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b103 : accumulate 1148319606 4194304 chunk2_b103 state1_b103 = state2_b103 := by
  decide +kernel

private def chunk3_b103 : List Record := records 48 0x189d41934ca0c9265064532832099418f4ca0cb25506552a83289541934aa0cba45065922832a91419448a0cba3506591a832a8d419944a0cc225066d0a833485419942a0cea05067102833681419e3ea0cb264e6553273289939934c9ccba54e6592a732a953998489ccba44e6592273328d3998469ccd224e66512733a85399c429ccda14e6750273349531994a98cc254c6692263

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b103 : chunk3_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk3_b103 state2_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b103 : accumulate 1148319606 4194304 chunk3_b103 state2_b103 = state3_b103 := by
  decide +kernel

private def chunk4_b103 : List Record := records 48 0x2e89519644a8caa25465112a33285519842a8cd205466502a33a7d519c3ea8ce9e54625429310a1498750a4c328526154293189d498b4ea4c527526253a932099498f4ca4c726526353293269549924aa4c8a5526412a931e95499348a4c9245264522932c8d499446a4c9a35265d12932c89499544a4cd21526650a933085499b40a4cd205266502933a7d499d3ca4c727506353a83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b103 : chunk4_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk4_b103 state3_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b103 : accumulate 1148319606 4194304 chunk4_b103 state3_b103 = state4_b103 := by
  decide +kernel

private def chunk5_b103 : List Record := records 48 0x248d599146acc8235663d1ab32889599344acc9225665d0ab32c85599542accc2056670fab3367d599d3cacce1e5666cf2b308a5518352a8c129546054aa300a5518850a8c3a85461942a308a1518b4ea8c527546253aa3109d51874ea8c8265463d32a31c99518d4ca8c626546492aa3229551904aa8c7a55464d22a32491519148a8c8245463d22a32a8d519446a8c9a3546491aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b103 : chunk5_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk5_b103 state4_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b103 : accumulate 1148319606 4194304 chunk5_b103 state4_b103 = state5_b103 := by
  decide +kernel

private def chunk6_b103 : List Record := records 48 0x1691618a48b0c7a3586391ac31a8d618c46b0c9225864512c32089618f44b0caa1586510ac32685619242b0cba05865902c32a81619440b0cd1f58664fac3347961993cb0ce1d5866ceac308a1598350acc1285660542b300a159884eacc3a7566193ab30a9d59844eacc1a7566093ab3029d598c4cacc5a65662932b31299598e4aacc6a5566312ab32091598f48acc7245663522b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b103 : chunk6_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk6_b103 state5_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b103 : accumulate 1148319606 4194304 chunk6_b103 state5_b103 = state6_b103 := by
  decide +kernel

private def chunk7_b103 : List Record := records 48 0xc9969854cb4c2265a60932d30299698a4ab4c4255a61d2ad30c95698b48b4c5245a62522d31091698748b4c6a35a6311ad3148d698f44b4c7225a63512d32685699242b4c8a15a6410ad32a81699440b4c9a05a664fad3307d69993cb4cc1e5a670ead33475699b38b4c1a7586093ac3029d61804eb0c4a65862132c30e9961864cb0c2a6586312ac31695618a4ab0c4a55863122c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b103 : chunk7_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk7_b103 state6_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b103 : accumulate 1148319606 4194304 chunk7_b103 state6_b103 = state7_b103 := by
  decide +kernel

private def chunk8_b103 : List Record := records 48 0x1085798c40bcc5a05e62902f3267d79913ebcca1e5e648f2f32e75799838bccb9c5e664d2f3306979854cb8c2265c60d32e3029971804cb8c4255c61d2ae30c9571854ab8c2255c62922e31291718848b8c3a45c61922e30a91718c46b8c5a35c6251ae31c89718d44b8c9215c6450ae32085718f42b8c9a05c64902e3228171983eb8cb9f5c660f2e33675719a3ab8cc9d5c66ce2e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b103 : chunk8_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk8_b103 state7_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b103 : accumulate 1148319606 4194304 chunk8_b103 state7_b103 = state8_b103 := by
  decide +kernel

private def chunk9_b103 : List Record := records 48 0x227589903ac4c79d6264ce3132271899038c4c91b62644db132a69899434c4c99a6265ccb132865899730c4c221606090b030085818840c0c3a06061903030a81818440c0c69f60630fb03187981913ac0c81d6063ceb032671819336c0cb1a60654d3032869819732c0cb196060122f3088d798346bcc1235e6051af3008d798644bcc2a25e60d12f30489798b42bcc5215e6250af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b103 : chunk9_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk9_b103 state8_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b103 : accumulate 1148319606 4194304 chunk9_b103 state8_b103 = state9_b103 := by
  decide +kernel

private def chunk10_b103 : List Record := records 48 0x1c6d998d36ccc81a6663cd3331e65999230ccc89866640c3332c5d99952eccca176664cbb33285999942accc120646010323167d918a3ec8c41f6461cfb230c7d918b3cc8c51e64624f3230e79918c3ac8c81c6463ce3231a71919236c8c89b6463cdb232269919432c8c9996465cc3232861918242c4c0216260d03130481898140c4c02062630fb13167d898a3ec4c71e62630f313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b103 : chunk10_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk10_b103 state9_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b103 : accumulate 1148319606 4194304 chunk10_b103 state9_b103 = state10_b103 := by
  decide +kernel

private def chunk11_b103 : List Record := records 48 0x271a98936d4c29b6a620d3531865a98b32d4c5196a630c3531e5da98e2ed4c7966a64ca3532451a99128d4c8146a6489b53007da1863ad0c19d68604eb430c71a18538d0c49b68620db430c6da18d32d0c61968640c3431a61a1922ed0c91668644b3432655a19128d0c31f66614fb33087d99873cccc31e66614f333087999823cccc59d66628eb331275998c38ccc59c66628e333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b103 : chunk11_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk11_b103 state10_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b103 : accumulate 1148319606 4194304 chunk11_b103 state10_b103 = state11_b103 := by
  decide +kernel

private def chunk12_b103 : List Record := records 48 0x3e81430126796af124796ae11e8d62e11a56191035048a9a8045cf3f22a89f10c5ee08c2f6840c33a30219d1811ce4c38b726185b930c29c98424e0c092706088b830c59b9852cdcc0956e6189b731049b98922dcc60f6e604cb630a61b18130d8c3976c628b3631259b1872cd8c4156c628a3631251b18828d8c3946c6309b63164db18e24d8c6926c6308b631c3db18738d4c31c6a60ce353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b103 : chunk12_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk12_b103 state11_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b103 : accumulate 1148319606 4194304 chunk12_b103 state11_b103 = state12_b103 := by
  decide +kernel

private def chunk13_b103 : List Record := records 4 0x2e753b5110993b410e9d4b2130695311

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b103 : chunk13_b103.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b103 : ℕ := eval% accumulate 1148319606 4194304 chunk13_b103 state12_b103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b103 : accumulate 1148319606 4194304 chunk13_b103 state12_b103 = state13_b103 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b103 :
    records 628 input103 = chunk0_b103 ++ (chunk1_b103 ++ (chunk2_b103 ++ (chunk3_b103 ++ (chunk4_b103 ++ (chunk5_b103 ++ (chunk6_b103 ++ (chunk7_b103 ++ (chunk8_b103 ++ (chunk9_b103 ++ (chunk10_b103 ++ (chunk11_b103 ++ (chunk12_b103 ++ (chunk13_b103))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid103 : (records 628 input103).all (valid 7) = true := by
  rw [partition_b103]
  simp only [List.all_append, valid0_b103, valid1_b103, valid2_b103, valid3_b103, valid4_b103, valid5_b103, valid6_b103, valid7_b103, valid8_b103, valid9_b103, valid10_b103, valid11_b103, valid12_b103, valid13_b103, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b103 : state13_b103 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered103 :
    accumulate 1148319606 4194304 (records 628 input103) 0 = mask 4194304 := by
  calc
    accumulate 1148319606 4194304 (records 628 input103) 0 = state13_b103 := by
      rw [partition_b103, accumulate_append, edge0_b103, accumulate_append, edge1_b103, accumulate_append, edge2_b103, accumulate_append, edge3_b103, accumulate_append, edge4_b103, accumulate_append, edge5_b103, accumulate_append, edge6_b103, accumulate_append, edge7_b103, accumulate_append, edge8_b103, accumulate_append, edge9_b103, accumulate_append, edge10_b103, accumulate_append, edge11_b103, accumulate_append, edge12_b103, edge13_b103]
    _ = mask 4194304 := lastMask_b103

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage103 (q : ℕ) (lo : 1148319606 ≤ q) (hi : q < 1152513910) :
    Reach weight (range 132) 7 q :=
  certificate 1148319606 4194304 628 input103 witnessValid103 witnessCovered103 q lo hi

private def input104 : ℕ := 0x286d436104597b51207153410c99433102816321166d6b1128756b0140912b011e8572f1109562f11a5219123b0088a37e468f3f2347df11052f08aac6e47d5b5224c5992750cc8fae624184b930055c18328e0c1147060c93831045c18030dcc3966e610b3730659b98428dcc6126e6387b731a3db98332d8c0996c610c363125db1852ed8c4166c628ab631055b1872ad8c7136c62c9b630275a98838d4c39c6a624db530e6da98c34d4c59a6a628d3531865a98b32d4c7976a644b3532255a99328d4c9146a600fb430c75a1853ad0c09d68624e3430a71a18b36d0c41b68630d3431669a18a34d0c69968630cb431c61a1932ed0c91768640bb432659a1922cd0c8966864cab430c7d99853eccc21f6660cfb33027d99843cccc19e6662ceb331275998c38ccc59c66638db332069998f34ccc69a66648cb331e65999230cccb1766650bb332855998340c8c0206462cfb23147d91893ec8c41f6461cfb231679918a3cc8c49e64640eb231c75918d3ac8c61d64644e3232071918f38c8c91b6463cdb232869919334c8c89a64654cb232e61919630c8c221626090b130085898740c4c3206261103130481898e3ec4c61f6262cfb13147d898e3cc4c69e62630f313167989923ac4c89d6263ceb132671899238c4ca1b6264cdb132a69899434c4cb9962658cb132a65899432c4cb98626110b030685818242c0c0a1606010b031281818840c0c3a06061903030a81818440c0c71f6063cf3031c79818d3cc0c99d60648eb03227581903ac0ca1c6064ce3032471819636c0ca9b6064cdb032c69819434c0cb9960658cb032a65818048bcc2a35e6111af3068d798246bcc0a35e62112f30e89798644bcc2a25e61112f31885798942bcc7205e650faf3227d79923cbccb1d5e654eaf33071799936bccc9a5e61932e30a9971844cb8c1a65c60932e3029971804cb8c4a55c6212ae30e9571864ab8c2a55c62d22e31491718948b8c4245c61d22e30c91718c46b8c5235c6251ae31c89718d44b8c6225c64d0ae32485719142b8c8215c63d0ae32881719340b8cc1f5c664f2e33079719b3ab8cd1d5c664eae3367171804eb4c4265a61d32d30c9969854cb4c1a65a62d2ad3149569894ab4c4255a61d2ad30c95698b48b4c5245a62522d31091698748b4c7235a6351ad3188d698b46b4c5235a64112d31e89698e44b4c6a25a64d0ad32485699142b4cb205a65502d32881699340b4cc9f5a660fad3347969993cb4cc1e5a670ead33675699b38b4c2275860d3ac3049d61814eb0c0275862932c3129961884cb0c3a65861932c30a99618c4ab0c5a5586292ac31295618e48b0c6a45863122c31691618a48b0c7a3586391ac31a8d619244b0c8a25864112c31e89619642b0caa1586510ac32685619640b0caa05865102c3347d61993eb0cd9e58668f2c33279619c3ab0cd9d586014ab308a1598350acc1285660542b300a159894eacc4275661d3ab30a9d59844eacc6265662932b32095598e4aacc6a55664122b31e91598e48acc6a45664d1ab3248d599146acc8235663d1ab32a89599444acc9a25664912b32e85599642accaa15666102b3387d599b3eacce9e56670f2b33679598552a8c2295460d4aa304a5518152a8c0295462542a310a1518750a8c3285461542a308a1518c4ea8c5a7546293aa3129d51884ea8c8265463d32a31c99518d4ca8c9a5546492aa3229551904aa8c7a55464d22a32491519148a8c824546591aa32a8d519446a8c9a35465d12a32c89519544a8ca22546650aa33085519a40a8cca054674faa33a79518a50a4c4a85262142930ea1498650a4c6275262d3a93149d49894ea4c8a65264132931e99498e4ca4c6a65264d2a93249549914aa4c8255265122932691499248a4c8a45265d1a932c8d499546a4ca235265d12932c89499544a4cd21526650a933085499b40a4cd205266502933c7d499d3ea4c8275063d3a831c9d418d4ea0c6275064d3283249941914ca0cba5506592a832a9541944aa0c9a55065d22832c91419548a0ca24506611a832e8d419646a0cca25066112833885419b42a0cd215067502833881419b40a0cf1f5065d32732c9939954c9cca264e64d32732e9539964a9ccaa54e66122732e91399a469ccca34e6611a733689399a449ccca24e6750a733885399b429ccea04e6692a633295319a4898cca44c6711a63368d319d4498ce224c67d0a633c85319f4098cf204c67122533691299d4694ce234a67d12533c89299f4294cea34867d12433c89219f448ccf22466810a334085118b74829d20974821d20774819d20574811d20374809d2017484dca1272845ca107283dca0e72835ca0c7285dc21670855c2147084dc21270869ba196e861ba176e859ba156e86db21a6c865b2186c87daa1e6a875aa1f68879a21d688819a1f668799a21648819222628858a20628898221608957a245e88d7a275c89972285a89d6a265a8a16227588a95a29568a15a29548e94235606d58135602d58035614d184b4610d183b460cd188b3620cd87b361ccd86b3628c989b2624c98bb162cc58ab1628c58bb062cc18d2f634b98dad63ab18e2c63ead8f2b63aad8faa63ca98eaa642a59029648a191a8644a192276469d912764a999226646999b3b57

private def chunk0_b104 : List Record := records 48 0x235606d58135602d58035614d184b4610d183b460cd188b3620cd87b361ccd86b3628c989b2624c98bb162cc58ab1628c58bb062cc18d2f634b98dad63ab18e2c63ead8f2b63aad8faa63ca98eaa642a59029648a191a8644a192276469d912764a999226646999b3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b104 : chunk0_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk0_b104 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b104 : accumulate 1152513910 4194304 chunk0_b104 0 = state0_b104 := by
  decide +kernel

private def chunk1_b104 : List Record := records 48 0x31ca1770859c21570851c21370849c21a6e865ba186e85dba166e855ba1b6c869b2196c861b21f6a879aa1d6a87da21e68875a2206687d9a1e668859220648898a21628818a226088582255e8917a235e89d72265c8a16a275a8996a285889d622a568a55a28568a5523a5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b104 : chunk1_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk1_b104 state0_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b104 : accumulate 1152513910 4194304 chunk1_b104 state0_b104 = state1_b104 := by
  decide +kernel

private def chunk2_b104 : List Record := records 48 0xea14e6710a733685399d409ccd254c6652a63349131994898ce234c66d1a633a89319c4498cfa14c6790a633e81319e4098ce244a66d22533a8d299c4694cfa24a67912533e85299d4690cfa24867912433e89199e448cd021466810a2316e9053a412e9043a40ee9033a40ae9023a406e9013a402e909b9424e508b9420e507b941ce506b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b104 : chunk2_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk2_b104 state1_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b104 : accumulate 1152513910 4194304 chunk2_b104 state1_b104 = state2_b104 := by
  decide +kernel

private def chunk3_b104 : List Record := records 48 0x3281499e3ea4ce9f526413a831e9d418e4ea0c6a7506313a83269941924ca0c8a65065d2a832c9541954aa0ca255064d2a832e91419648a0caa4506512283308d419746a0cb235066512833089419c42a0cda1506690a833a81419c40a0cda050678fa832e9939964c9ccaa64e6513273269939974a9ccb254e6552a7330913997489ccd234e6651a73308d399b449ccd224e6651273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b104 : chunk3_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk3_b104 state2_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b104 : accumulate 1152513910 4194304 chunk3_b104 state2_b104 = state3_b104 := by
  decide +kernel

private def chunk4_b104 : List Record := records 48 0x2c8d519546a8ca235464d1aa32e89519644a8caa25465112a33285519842a8cd205466502a33a7d519d3ca8c52852625429310a1498750a4c328526313a93169d498a4ea4c4a75264532932099498f4ca4c726526353293269549924aa4c8a5526412a932891499348a4c9245264522932e8d499646a4caa3526511a932e89499644a4caa2526690a933285499842a4cda0526690293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b104 : chunk4_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk4_b104 state3_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b104 : accumulate 1152513910 4194304 chunk4_b104 state3_b104 = state4_b104 := by
  decide +kernel

private def chunk5_b104 : List Record := records 48 0x268d599246acc8a3566411ab31e8d599544acca225664d12b32489599742accb21566550ab33081599c3eaccd9f56674f2b33879599b3cacc2a9546114aa306a5518252a8c0a9546014aa312a1518850a8c3a85461942a30aa1518450a8c6275462d3aa3149d51894ea8c4275464132a31e99518e4ca8c6a65464d2aa3249551914aa8c8255463d2aa32691519248a8c8a45464122a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b104 : chunk5_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk5_b104 state4_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b104 : accumulate 1152513910 4194304 chunk5_b104 state4_b104 = state5_b104 := by
  decide +kernel

private def chunk6_b104 : List Record := records 48 0x149561894ab0c7245863522c31891618b48b0c5245863d1ac31c8d618d46b0c9225864512c32089618f44b0cb21586550ac32885619342b0cb205865502c32881619a3eb0cc9f5866cf2c3347961993cb0ce1d5866ceac300a5598450acc1a85660942b302a1598050acc4a7566213ab30e9d59854eacc2275663132b3149959904aacc725566352ab32091598f48acc7245663522b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b104 : chunk6_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk6_b104 state5_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b104 : accumulate 1152513910 4194304 chunk6_b104 state5_b104 = state6_b104 := by
  decide +kernel

private def chunk7_b104 : List Record := records 48 0x1695698a4ab4c4a55a6212ad30e9569864ab4c5a45a62922d31291698848b4c3a45a6391ad31a8d698c46b4c5a35a6291ad32089698f44b4c7225a63512d32685699242b4c8a15a65902d32a81699440b4c9a05a664fad3307d699a3cb4cc9e5a660f2d33875699b3ab4cd9c5a6113ac3069d61824eb0c0a7586013ac3149961894cb0c4265861d32c30c9961854cb0c6255862d2ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b104 : chunk7_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk7_b104 state6_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b104 : accumulate 1152513910 4194304 chunk7_b104 state6_b104 = state7_b104 := by
  decide +kernel

private def chunk8_b104 : List Record := records 48 0x2a75799838bccc9b5e664d2f30c9971854cb8c2265c60d32e3049971814cb8c0265c6252ae3109571874ab8c3255c6152ae31691718a48b8c4a45c62122e30e91718648b8c6235c6291ae3128d718e44b8c6a25c63112e32685719242b8c8a15c6410ae31e85719440b8c9a05c660fae3327971983cb8cd9d5c668eae33275719b38b8c0275a62132d30e9969864cb4c2a65a60d32d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b104 : chunk8_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk8_b104 state7_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b104 : accumulate 1152513910 4194304 chunk8_b104 state7_b104 = state8_b104 := by
  decide +kernel

private def chunk9_b104 : List Record := records 48 0x885818342c0c121606050b030085818940c0c4206061d03030c81818540c0c22060638fb031e79818e3cc0c69e6064ceb03247581913ac0c81d60650e3032671819238c0cb1b60654db03266d819634c0ca1a6065ccb032c65819532c0c0245e6151af3088d798346bcc1235e6051af31089798744bcc3225e61512f30889798c42bcc4a15e63902f3287d79913ebcc91e5e658eaf3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b104 : chunk9_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk9_b104 state8_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b104 : accumulate 1152513910 4194304 chunk9_b104 state8_b104 = state9_b104 := by
  decide +kernel

private def chunk10_b104 : List Record := records 48 0xe7d918b3cc8c51e64624f3232075918e3ac8c69d64630eb232271919038c8c79c64648db231e6d919434c8c99a64644d3232a65919730c8cb18646110b130485898042c4c3a06261903130881898240c4c71f62630fb13167d898a3ec4c71e62634f3131879898b3cc4c91d62644eb131e75899338c4c91c62650db13266d899534c4ca1a6265ccb132c65899532c4ca196265cc313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b104 : chunk10_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk10_b104 state9_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b104 : accumulate 1152513910 4194304 chunk10_b104 state9_b104 = state10_b104 := by
  decide +kernel

private def chunk11_b104 : List Record := records 48 0x7da1863ad0c29d68604eb431271a18538d0c59b68620db431869a18b34d0c51a68634cb431865a18e30d0c99768648bb43205da1932cd0c91668644b3432655a1863eccc29f66610fb33067d99813eccc21e6660cf333167599893accc61c6662ce3331c6d999034ccc79a66634d3332465998f32ccc91866658bb33285d99942accc1a0646010323167d918a3ec8c49f64620fb23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b104 : chunk11_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk11_b104 state10_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b104 : accumulate 1152513910 4194304 chunk11_b104 state10_b104 = state11_b104 := by
  decide +kernel

private def chunk12_b104 : List Record := records 48 0x3479f91a3ef888297845563723eada91262cc93a86647d73120c25c9802ae0c19470608a3830649c18822e0c0186e61cb3730859b9832cdcc2146e63093731c3db98d1edcc1996c604cb630861b1892ed8c2976c620b3631455b1882ad8c3956c6389b63164db1813ad4c41c6a61ce353126da98736d4c61a6a62cd3531469a98c32d4c5996a63cbb532259a9912ad4c9946a648a353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b104 : chunk12_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk12_b104 state11_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b104 : accumulate 1152513910 4194304 chunk12_b104 state11_b104 = state12_b104 := by
  decide +kernel

private def chunk13_b104 : List Record := records 13 0x1436a1b0822cbda89038a9a0864ca1988140b1908b36b588943ab580a04895808f42b978884ab1788d290c891d804451bf2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b104 : chunk13_b104.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b104 : ℕ := eval% accumulate 1152513910 4194304 chunk13_b104 state12_b104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b104 : accumulate 1152513910 4194304 chunk13_b104 state12_b104 = state13_b104 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b104 :
    records 637 input104 = chunk0_b104 ++ (chunk1_b104 ++ (chunk2_b104 ++ (chunk3_b104 ++ (chunk4_b104 ++ (chunk5_b104 ++ (chunk6_b104 ++ (chunk7_b104 ++ (chunk8_b104 ++ (chunk9_b104 ++ (chunk10_b104 ++ (chunk11_b104 ++ (chunk12_b104 ++ (chunk13_b104))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid104 : (records 637 input104).all (valid 7) = true := by
  rw [partition_b104]
  simp only [List.all_append, valid0_b104, valid1_b104, valid2_b104, valid3_b104, valid4_b104, valid5_b104, valid6_b104, valid7_b104, valid8_b104, valid9_b104, valid10_b104, valid11_b104, valid12_b104, valid13_b104, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b104 : state13_b104 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered104 :
    accumulate 1152513910 4194304 (records 637 input104) 0 = mask 4194304 := by
  calc
    accumulate 1152513910 4194304 (records 637 input104) 0 = state13_b104 := by
      rw [partition_b104, accumulate_append, edge0_b104, accumulate_append, edge1_b104, accumulate_append, edge2_b104, accumulate_append, edge3_b104, accumulate_append, edge4_b104, accumulate_append, edge5_b104, accumulate_append, edge6_b104, accumulate_append, edge7_b104, accumulate_append, edge8_b104, accumulate_append, edge9_b104, accumulate_append, edge10_b104, accumulate_append, edge11_b104, accumulate_append, edge12_b104, edge13_b104]
    _ = mask 4194304 := lastMask_b104

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage104 (q : ℕ) (lo : 1152513910 ≤ q) (hi : q < 1156708214) :
    Reach weight (range 132) 7 q :=
  certificate 1152513910 4194304 637 input104 witnessValid104 witnessCovered104 q lo hi

private def input105 : ℕ := 0x10d64d048a154c84c9f50c8479a5cc44ba34ec4489b5cc0412854b84da554ac4fa254ac459c84440bc222872011248fc8a267a45d23d23c81e91052f084ac724556b6236b5a1195ecc8d30644a553024eb171010ce8c2057461473930435c98718e4c28c7261c5393005dc1822ae0c0947061c8b831439c18b1ae0c0186e608bb730e59b9842cdcc3156e62493731845b98d1cdcc09a6c610cb630665b18132d8c3186c608c363105db1872ed8c5966c628a3631c4db18e24d8c6926c6408b631e45b1853ad4c21d6a608eb530275a98738d4c29c6a628db53126da98836d4c49a6a634cb531665a98f30d4c6986a648bb531e5da9912cd4c9956a64ca3532451a99128d4c09f68600fb430279a1803cd0c31d6862ce3431471a18b36d0c51b68634d3431869a18b34d0c69868640bb432459a1942ad0c9956864ca343107d99873eccc31f66614fb33067d99813eccc49e66620f3330c7999853cccc21e6660cf3331275998e38ccc69c66630e3331671998e36ccc69b66630db332269999034ccc8996663ccb332861999330ccc91866644c3332c5d99942cccc0216461103230681918240c8c02064630fb23167d918a3ec8c59e64628f323127991903ac8c79d64648e3232071919336c8c81b64650d3232469919632c8ca196464ccb232e61919530c8ca18646110b130485898142c4c0216261d03130a81898240c4c71f62634fb13187d898e3cc4c61e62648eb132275898f3ac4c99c62648e3132271899536c4ca1b6264cdb13246d899734c4ca9a62650d3130089818642c0c221606090b030085818940c0c4206061d03030881818f3ec0c71f60634fb03187d818f3cc0c71e60648eb032275819538c0c91c6065cdb032c6d819536c0ca1b6064cdb032e69819634c0ca9a60660cb032e6581804abcc1245e60522f30c8d798546bcc2235e60d1af3048d798146bcc0235e62512f31089798744bcc2a25e61112f31a81798c40bcca1f5e648faf32c7979953cbcca1e5e660eaf32e7579963abccc1c5e664daf3306d799934bcc0275c61932e30a9971844cb8c1a65c60932e30299718a4ab8c4a55c6212ae30e9571864ab8c2a55c62d22e31491718948b8c4245c61d22e31a8d718b46b8c5235c63d12e31c89718d44b8c9a15c6490ae32285719042b8cb205c65502e32881719340b8cc9f5c664f2e33875719b3ab8cd1d5c66ce2e3009d69884cb4c3265a61532d3089969834cb4c5a55a6292ad3129569884ab4c3a55a63122d31691698a48b4c4245a6391ad31a8d698c46b4c8a25a64112d31e89698e44b4c6a25a6510ad32685699242b4c8a15a65d02d32c81699540b4ca205a64d02d3347d69993eb4cc1f5a668f2d33279699c3ab4c028586153ac3089d61834eb0c127586053ac3009d618b4cb0c5265862532c3109961874cb0c326586352ac31895618b4ab0c7245863522c31891618b48b0c8235863d1ac31c8d618d46b0c9a25864912c32289619044b0c7a25865d0ac32c85619542b0ca215865d02c32c81619540b0cd9f58668fac3327d619b3cb0cd1e58664f2c33875618052acc2a85661142b306a1598250acc0a85660142b3129d59884eacc3a7566193ab30a9d598e4cacc6265662d32b3149959904aacc7a5566392ab31a95599148acc8245663d22b31c91598d48acc9a3566491ab3228d599046accb225665512b32889599344accc215665d0ab32c85599940accc2056674fab3387d599b3eacce9e56670f2b33679598652a8c2a9546114aa306a5518252a8c0a9546014aa312a1518850a8c3a85461942a30aa1518c4ea8c5a7546293aa3129d51914ca8c8265463d32a31c99518d4ca8c9a5546492aa3229551904aa8c7a55464d22a32491519148a8cb23546551aa3288d519346a8cba25465912a32a89519a42a8cca1546610aa33681519a40a8cca054674faa33a79518b50a4c52852625429310a1498750a4c328526313a93169d498a4ea4c9265264532932099498f4ca4c7265264d2a93249549914aa4ca245264d22932491499746a4cb23526551a93288d499844a4cba2526690a933285499c40a4cda05266902933c7d49904ea0c7a7506393a831a9d41944ca0c9a6506493283229941974aa0cb25506552a832895419748a0cb245065522832891419846a0cba35066912833289419844a0ce215066d0a833485419d40a0ce205066d02833c7d41974c9ccb264e6553273289939984a9ccba54e66122732e91399a469ccca34e6611a733689399a449ccca24e6750a733885399e409ccea04e6692a633295319b4898cd244c66522633a8d319c4698cda34c67512633889319f4298cf214c67d02633a91299c4894cda44a6751a533e89299e4494cea34867d12433c89219f448cd021466810a2318e905ba414e904ba410e903ba40ce902ba408e901ba404e909b9424e508b9420e507b941ce506b942ee10b3842ae10a38426e10d37432dd0c3742edd0e36436d90d36432d90c3643ed50f3543ad50fb443cd1103343ecd10b2440c91131442c51031446c11130442c1132f44abd122f446bd13ae44cb9142d44eb5142c44eb1152b452ad142b452a902b5608d581b5604d580b5600d58534612d1843460ed18334622cd883361ecd8733628c989b2624c98bb162cc58ab162ec18b30634bd8dae634b98e2d636b58eac638b18fab63cad8eab63ea98f2a63aa990a9640a59228646a191286489d91a764a999226646999b3b57

private def chunk0_b105 : List Record := records 48 0x2b5608d581b5604d580b5600d58534612d1843460ed18334622cd883361ecd8733628c989b2624c98bb162cc58ab162ec18b30634bd8dae634b98e2d636b58eac638b18fab63cad8eab63ea98f2a63aa990a9640a59228646a191286489d91a764a999226646999b3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b105 : chunk0_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk0_b105 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b105 : accumulate 1156708214 4194304 chunk0_b105 0 = state0_b105 := by
  decide +kernel

private def chunk1_b105 : List Record := records 48 0x22e5083941ee5073941ae50bb842ce10ab8428e109b8434dd0cb7430dd0bb7438d90db6434d90cb6430d90fb543cd50eb543ed10f34440cd0fb3442c91032444c510b1440c511b0444c110b044cbd12af448bd11af44eb9132e450b513ad450b113ac454ad14ab450ad14aa4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b105 : chunk1_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk1_b105 state0_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b105 : accumulate 1156708214 4194304 chunk1_b105 state0_b105 = state1_b105 := by
  decide +kernel

private def chunk2_b105 : List Record := records 48 0x691a73328d3998469ccda24e66912733289399d429cce214e67902733a81399a4a98cca54c66d2263349131994898cea34c6711a63368d319d4498ce224c67d0a633c85319f4098cea44a67122533691299d4694cfa24a67912533a8d219f4490cf224867d1233408519a04288c63a416e9053a412e9043a40ee9033a40ae9023a406e9013a426e509394

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b105 : chunk2_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk2_b105 state1_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b105 : accumulate 1156708214 4194304 chunk2_b105 state1_b105 = state2_b105 := by
  decide +kernel

private def chunk3_b105 : List Record := records 48 0x2e8d499646a4caa3526511a933089499744a4cd21526650a933881499b40a4cd2052678fa93209d418f4ea0c727506353a83289941934ca0c9265064532832e9541964aa0caa5506512a832e91419648a0caa4506512283308d419746a0cd225066512833089419c42a0cda1506690a833a81419c40a0cda050678fa832e9939964c9ccaa64e6513273309539974a9ccc244e65d2273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b105 : chunk3_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk3_b105 state2_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b105 : accumulate 1156708214 4194304 chunk3_b105 state2_b105 = state3_b105 := by
  decide +kernel

private def chunk4_b105 : List Record := records 48 0x229951904ca8c7a65463932a31a9951934aa8c925546452aa32095518f4aa8c9a45464922a32291519646a8caa3546511aa3268d519744a8cb225465512a33485519942a8cc215466d02a33481519940a8ce9f54674f2a316a1498a50a4c4a85262142930ea1498650a4c6275262d3a93149d49924ca4c8a65264132931e99498e4ca4c9a5526492a932295499448a4c9a4526492293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b105 : chunk4_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk4_b105 state3_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b105 : accumulate 1156708214 4194304 chunk4_b105 state3_b105 = state4_b105 := by
  decide +kernel

private def chunk5_b105 : List Record := records 48 0x1c99598c4cacc5a65662932b32095598f4aacc725566352ab32291599048acc7a45663922b31a91599346acc923566451ab3208d599644accaa25665112b32689599842accba1566590ab33281599840acce9f56670fab3367d599d3cacce1e5666cf2b30ca5518552a8c2295460d4aa304a5518152a8c0295462542a310a1518750a8c3285461542a3189d518b4ea8c527546253aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b105 : chunk5_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk5_b105 state4_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b105 : accumulate 1156708214 4194304 chunk5_b105 state4_b105 = state5_b105 := by
  decide +kernel

private def chunk6_b105 : List Record := records 48 0x1699618a4cb0c4a65862132c30e9961864cb0c6a5586312ac31695618e48b0c6a45863122c31691619046b0c7a3586391ac31a8d619344b0c9225864512c32089618f44b0cba1586590ac32a85619442b0cba05865902c32a81619b3eb0cd1f58664fac33679619a3cb0cc9e58670eac300a5598550acc2285660d42b304a1598150acc028566253ab3109d59874eacc327566153ab3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b105 : chunk6_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk6_b105 state5_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b105 : accumulate 1156708214 4194304 chunk6_b105 state5_b105 = state6_b105 := by
  decide +kernel

private def chunk7_b105 : List Record := records 48 0x3675719a3ab8cd9c5c6013ad3109969864cb4c2a65a61132d30699698b4ab4c5255a6252ad3109569874ab4c6245a62d22d31491698848b4c7235a6351ad3188d699144b4c8225a63d12d31c89698d44b4ca215a64d0ad32485699142b4cba05a65902d32a81699440b4c9a05a668fad3327d69983eb4cd1e5a664f2d33875698050b0c2a7586113ac3069d61824eb0c0a7586013ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b105 : chunk7_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk7_b105 state6_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b105 : accumulate 1156708214 4194304 chunk7_b105 state6_b105 = state7_b105 := by
  decide +kernel

private def chunk8_b105 : List Record := records 48 0x188179943ebcc91f5e658f2f32a7979943cbccc1d5e65ceaf32c75799838bccc9b5e660daf3326979804eb8c3265c61532e3089971834cb8c1265c60532e3149571894ab8c4255c61d2ae30c9571854ab8c5a45c62922e31291718848b8c3a45c6351ae3168d718a46b8c7a25c63912e31a89719342b8c9215c6450ae32085719640b8caa05c65102e3268171993eb8cc9e5c670eae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b105 : chunk8_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk8_b105 state7_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b105 : accumulate 1156708214 4194304 chunk8_b105 state7_b105 = state8_b105 := by
  decide +kernel

private def chunk9_b105 : List Record := records 48 0x2e69899534c4ca1a6260113030c85818442c0c121606010b031281818840c0c3a06061103031e7d818e3ec0c69f60630fb031e79818e3cc0c91d60644eb032a71819238c0cb9b60658db032a6d819436c0c99b6065cd3032c69819534c0cc196065ccb030095798248bcc0a45e6191af30a8d798446bcc1a35e6091af3028d798046bcc4a25e62112f30e89798544bcc2225e63502f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b105 : chunk9_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk9_b105 state8_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b105 : accumulate 1156708214 4194304 chunk9_b105 state8_b105 = state9_b105 := by
  decide +kernel

private def chunk10_b105 : List Record := records 48 0x2859998042c8c2206460d03230481918040c8c61f6462cfb23147d918b3cc8c51e64624f3232075918f3ac8c91c64640e323266d919036c8ca1a64648d3232c65919432c8c9996465cc3232a61919430c8c221626090b130285898042c4c3a06261503130481898e3ec4c69f62630fb131c79898c3cc4c91d62644eb131e75899338c4c91c62644e3132a6d899436c4c99b62648db13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b105 : chunk10_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk10_b105 state9_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b105 : accumulate 1156708214 4194304 chunk10_b105 state9_b105 = state10_b105 := by
  decide +kernel

private def chunk11_b105 : List Record := records 48 0x2251a9813ed0c01f68604f3430079a1863ad0c59c68628e343166da18a36d0c69a68630d3431669a18d30d0c81768648b3432855a1932ad0c99468620fb330e7d99863eccc29f6660cfb33027d99893cccc41e66618f3330a7999843cccc19e66624eb331c71998d38ccc61c6662ce3331c6d998d36ccc61b66644d3332069999132ccc79966650c3332661999230ccc89866658bb33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b105 : chunk11_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk11_b105 state10_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b105 : accumulate 1156708214 4194304 chunk11_b105 state10_b105 = state11_b105 := by
  decide +kernel

private def chunk12_b105 : List Record := records 48 0x455c18128e0c3917062873831635c18030dcc1176e61cb3730859b9862adcc4926e6308b731a39b98134d8c2196c60ccb630265b18630d8c1186c620bb630e5db18b2cd8c5146c6389b631c49b18d24d8c8116c63c8b630a75a9843ad4c11d6a604eb530e71a98538d4c51b6a624db53106da98934d4c6996a62ccb531e61a98d30d4c9176a63cbb532259a9932ad4c9946a648a353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b105 : chunk12_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk12_b105 state11_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b105 : accumulate 1156708214 4194304 chunk12_b105 state11_b105 = state12_b105 := by
  decide +kernel

private def chunk13_b105 : List Record := records 32 0x21ac9a09142a990993ea1908f34b98897469d889136b9808250a9709b4aa9589f44a9588b3908881784450e4022491f9144cf48ba47a47903d220a5e10958e48aad6c46d6b4232bd991a60c894aa6049d62e20219d1840ae8c28e726086b930e31c98518e4c38a72600bb83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b105 : chunk13_b105.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b105 : ℕ := eval% accumulate 1156708214 4194304 chunk13_b105 state12_b105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b105 : accumulate 1156708214 4194304 chunk13_b105 state12_b105 = state13_b105 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b105 :
    records 656 input105 = chunk0_b105 ++ (chunk1_b105 ++ (chunk2_b105 ++ (chunk3_b105 ++ (chunk4_b105 ++ (chunk5_b105 ++ (chunk6_b105 ++ (chunk7_b105 ++ (chunk8_b105 ++ (chunk9_b105 ++ (chunk10_b105 ++ (chunk11_b105 ++ (chunk12_b105 ++ (chunk13_b105))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid105 : (records 656 input105).all (valid 7) = true := by
  rw [partition_b105]
  simp only [List.all_append, valid0_b105, valid1_b105, valid2_b105, valid3_b105, valid4_b105, valid5_b105, valid6_b105, valid7_b105, valid8_b105, valid9_b105, valid10_b105, valid11_b105, valid12_b105, valid13_b105, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b105 : state13_b105 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered105 :
    accumulate 1156708214 4194304 (records 656 input105) 0 = mask 4194304 := by
  calc
    accumulate 1156708214 4194304 (records 656 input105) 0 = state13_b105 := by
      rw [partition_b105, accumulate_append, edge0_b105, accumulate_append, edge1_b105, accumulate_append, edge2_b105, accumulate_append, edge3_b105, accumulate_append, edge4_b105, accumulate_append, edge5_b105, accumulate_append, edge6_b105, accumulate_append, edge7_b105, accumulate_append, edge8_b105, accumulate_append, edge9_b105, accumulate_append, edge10_b105, accumulate_append, edge11_b105, accumulate_append, edge12_b105, edge13_b105]
    _ = mask 4194304 := lastMask_b105

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage105 (q : ℕ) (lo : 1156708214 ≤ q) (hi : q < 1160902518) :
    Reach weight (range 132) 7 q :=
  certificate 1156708214 4194304 656 input105 witnessValid105 witnessCovered105 q lo hi

private def input106 : ℕ := 0x1f58d046a054d0411562c8441e5ac8442552c8479860c449185ec4441a5cc44d9c54c049205abc51234abc432956b84f244cb851234cb447a180468f3f23475f9164ef085aa7647133a22ab9b1145cd88caf68481633250a981265abc82867460433a30615d18308e8c1907261473930639c9821ce4c28d7260c6b931031c98518e4c50b726185b93005dc1812ce0c4927061893830e41c1871ee0c60e7062873830861b98030dcc4176e610bb731259b9852cdcc2166e624a3731051b98628dcc6136e6388b731c41b98234d8c2996c60ccb630465b18132d8c2986c60cc3630261b18b2ed8c3976c62cb3631459b18c2ad8c5956c630a3631651b18a28d8c6936c6309b632045b1803cd4c31d6a614eb530675a98838d4c29c6a628db53126da98636d4c61a6a62cd3531469a98c32d4c5996a640c3531a61a9922ed4c8976a640bb531e5da9932cd4c9956a644ab532651a99228d4c19f68604fb430879a1823cd0c09e68620eb430c75a18b38d0c49c68630db43146da18936d0c71a68634d3431869a19130d0c91668650ab432655a1922ad0c41f6661cfb330c7d99853eccc49e66614f3331875998b3accc51d66634e3331e6d998e36ccc69b66648d3332269999034ccc99966648cb332861999330ccc91866658bb33285d998142c8c0216461503230481918140c8c61f6462cfb23147d91893ec8c59e64628f3232075918f3ac8c71d64648e3232271918f38c8c99b64648db232a69919334c8cb1964654cb232865919332c8cb9864654c3230485898142c4c0216262103130881898d3ec4c61f6263cf313267589923ac4c89d62640eb131e75899438c4c91c62658db132a6d899336c4cb9a62658d3132a69899434c4cb196260113030e85818642c0c2a1606110b030685818142c0c5206062503030e81818f3ec0c71f60640f3031c7981933ac0c91d60644eb032c71819438c0c99c6065cdb032a6d819832c0c0a55e60d22f30491798148bcc0245e6191af30a8d798446bcc1235e6051af31289798844bcc2a25e6390af31885798b42bcc5215e64102f31e81798e40bcc6a05e658faf32a7d79943ebcc99f5e658f2f32a7979943cbcc99e5e65ceaf33271799838bccd1b5e664daf3326979804eb8c4265c61d32e30c9971854cb8c2265c60d32e3049971814cb8c5a55c6292ae3129571884ab8c3a55c6192ae31691718a48b8c4a45c62122e30e91718e46b8c6a35c6311ae3168d718a46b8c8225c63d12e31c89718d44b8c9a15c6490ae32285719640b8caa05c65102e3327d71983eb8cd1e5c664f2e33079719c3ab8cd9d5c66ce2e3069d69824eb4c0a75a62532d3109969864cb4c2a65a61132d31895698a4ab4c4a55a6212ad31891698b48b4c5245a62522d31c8d698d46b4c6235a64512d32089698f44b4c7225a6510ad32685699242b4cba05a65902d32a81699440b4cd1f5a664fad3307d699a3cb4cc9e5a670ead33675698150b0c028586193ac30a9d61844eb0c1a7586093ac3029d61804eb0c5a65862932c3129961884cb0c3a6586392ac31a95618c4ab0c5a5586292ac31c91618d48b0c624586451ac3208d618f46b0c723586351ac32689619244b0c8a25864112c32e85619642b0caa1586510ac32e81619640b0cd9f58668fac3327d619c3cb0cd9e58668f2c33875618054acc0a9566014ab30ca1598550acc2285660942b302a1598050acc527566253ab3109d59874eacc327566153ab31c99598d4cacc6265662d32b3229559904aacc7a5566392ab31a95599248acc8a45664122b31e91599346acc923566451ab32c89599544acca225664d12b33085599742accca05666102b33a7d599c3eaccd9f56674f2b33879598652a8c2a9546114aa306a5518152a8c5285462542a310a1518750a8c2a8546313aa3169d518a4ea8c4a75464532a32099518f4ca8c7265463532a3269551924aa8c8a55465122a32691519248a8c8a45465d1aa32c8d519546a8ca235466112a32e89519644a8cd21546650aa33085519b40a8cd205466502a33c7d519d3ea8c5a852629429312a1498850a4c3a8526393a931a9d498c4ea4c5a7526493293229949904ca4c7a6526512a93269549924aa4c8a55265522932891499348a4cba3526591a932a8d499446a4cc225265d12933485499942a4ce205266d02933481499e3ea4c8a7506413a831e9d418e4ea0c6a7506513283269941924ca0cba5506592a832a9541944aa0cba45065922832a91419448a0cc235066912833289419844a0ce215066d0a833a81419c40a0cf1f5065d32732c9939954c9cca264e6612a732e953998489ccd234e6651a733889399b449ccd224e6750a733885399f409ccf204e66d2a63349531994a98cda44c66922633a8d319c4698cda34c67512633e85319e4298cea44a67122533691299d4694cfa24a67912533c8d219d4690cfa24867912434085198c7482dd20a74825d2087481dd20674815d2047484dca1272845ca107283dca0e72835ca187085dc21670855c2147084dc21a6e865ba186e85dba1c6c86db21a6c865b2186c87daa1e6a875aa1f68879a220668859220648898a216288d82226088582265e8957a245e88d7a285c89d72265c8a16a275a8a562285889d622a568a55a28568a552056ac11ab036ac09ab016ac01ab0b68c29a30968c21a30768c459b1066c3d9b0e66c55931464c4d931264c5d8b1662c558b1860c5d831a5ec6d731a5cc716b1b5ac75631c58c7d5b1e56c755b1f54c79532152c91432350c8943244ec8d3b254cc9133234ccdddb3b57

private def chunk0_b106 : List Record := records 48 0x56ac11ab036ac09ab016ac01ab0b68c29a30968c21a30768c459b1066c3d9b0e66c55931464c4d931264c5d8b1662c558b1860c5d831a5ec6d731a5cc716b1b5ac75631c58c7d5b1e56c755b1f54c79532152c91432350c8943244ec8d3b254cc9133234ccdddb3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b106 : chunk0_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk0_b106 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b106 : accumulate 1160902518 4194304 chunk0_b106 0 = state0_b106 := by
  decide +kernel

private def chunk1_b106 : List Record := records 48 0x20e507b941ce506b9430e10bb842ce10ab8428e109b8434dd0cb7430dd0bb7438d90db6434d90cb6430d90fb543cd50eb543ed10f34440cd10b2440c91131442c511b0444c110b044cbd12af448bd11af450b913ae44cb9142d44eb514ac450b113ac454ad14ab450ad14aa4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b106 : chunk1_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk1_b106 state0_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b106 : accumulate 1160902518 4194304 chunk1_b106 state0_b106 = state1_b106 := by
  decide +kernel

private def chunk2_b106 : List Record := records 48 0x2a9939944c9ccc254e65d2a733091399a469ccca34e67112733689399a449ccea14e6710a733e81399e409ccda54c6692a633295319b4898cd244c6751a63388d319b4698cea24c67d0a633c85319d4894ce244a66d22533a8d299f4494cf224a6791a433a8d219f4490cf22486810a3318e905ba414e904ba410e903ba40ce902ba408e909b9424e508b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b106 : chunk2_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk2_b106 state1_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b106 : accumulate 1160902518 4194304 chunk2_b106 state1_b106 = state2_b106 := by
  decide +kernel

private def chunk3_b106 : List Record := records 48 0x2099498f4ca4ca255264d2a93249549914aa4caa45265122932691499746a4cb23526551a93288d499844a4cba2526690a933285499c40a4cda05266902933c7d49914ea0c8275063d3a831c9d418d4ea0ca265064d3283249941974aa0cb25506552a832895419748a0cb245065522832891419846a0cd225066512833089419c42a0cda15067502833881419e3ea0cba64e6593273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b106 : chunk3_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk3_b106 state2_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b106 : accumulate 1160902518 4194304 chunk3_b106 state2_b106 = state3_b106 := by
  decide +kernel

private def chunk4_b106 : List Record := records 48 0x2a5518a50a8c4a85462142a30ea1518550a8c6275462d3aa3149d51894ea8c8a65464132a31e99518e4ca8c6a65464d2aa3249551914aa8ca245464d22a32491519148a8cba3546591aa32a8d519446a8cc225465d12a32c89519a42a8cca1546610aa33681519a40a8cca054678faa33a7d518b50a4c52852625429310a1498750a4c727526353a93189d498b4ea4c926526453293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b106 : chunk4_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk4_b106 state3_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b106 : accumulate 1160902518 4194304 chunk4_b106 state3_b106 = state4_b106 := by
  decide +kernel

private def chunk5_b106 : List Record := records 48 0xa9598152acc0295661942b30aa1598450acc1285660542b300a1598a4eacc4a7566213ab30e9d59864eacc2a75663932b31a99598c4cacc5a6566452ab32095598f4aacc725566352ab32491599148acc8245663d22b3268d599246acc8a35665912b32a89599444acc9a2566610ab32e85599940accc2056674fab3387d599b3eacce9e56670f2b30ca5518552a8c2295460d4aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b106 : chunk5_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk5_b106 state4_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b106 : accumulate 1160902518 4194304 chunk5_b106 state4_b106 = state5_b106 := by
  decide +kernel

private def chunk6_b106 : List Record := records 48 0x347969993cb4ce1d5a66cead302a1618050b0c327586153ac3089d61834eb0c127586053ac3009d618b4cb0c5265862532c3109961874cb0c725586352ac31895618b4ab0c5255863922c31a91618c48b0c8a3586411ac31e8d618e46b0c6a35864d12c32489619144b0c8225865d0ac32c85619542b0ca215865d02c32c81619b3eb0cd1f58664fac33879619b3cb0cd1e58670eac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b106 : chunk6_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk6_b106 state5_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b106 : accumulate 1160902518 4194304 chunk6_b106 state5_b106 = state6_b106 := by
  decide +kernel

private def chunk7_b106 : List Record := records 48 0x1a89719342b8c9215c6450ae32c81719540b8ca205c664fae3307d719a3cb8cc9e5c660f2e33875719b3ab8cd9c5c60d3ad3049d69814eb4c4a65a62132d30c9969854cb4c2265a6312ad3149569894ab4c4255a63122d31691698a48b4c4a45a6391ad31a8d698c46b4c8a25a64112d31e89698e44b4ca215a64d0ad32485699740b4cb205a65502d32881699a3eb4cc9f5a660fad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b106 : chunk7_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk7_b106 state6_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b106 : accumulate 1160902518 4194304 chunk7_b106 state6_b106 = state7_b106 := by
  decide +kernel

private def chunk8_b106 : List Record := records 48 0x1685798a42bcc8205e63d02f31c81798d40bccb1f5e654faf3287d79933ebccb1e5e654f2f3287979933cbccb9d5e664e2f33071799a36bccc9b5e664d2f3009d71884cb8c3a65c61932e30a9971844cb8c1a65c60932e30299718b4ab8c5255c6252ae3109571874ab8c3255c62d22e31491718948b8c4245c61d22e31c8d718d46b8c6235c62d1ae3148d719044b8c7a25c63912e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b106 : chunk8_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk8_b106 state7_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b106 : accumulate 1160902518 4194304 chunk8_b106 state7_b106 = state8_b106 := by
  decide +kernel

private def chunk9_b106 : List Record := records 48 0x2871899238c4cb1b62654db13266d899734c4cb1a62654d3132869899632c4c0226061d0b030c85818542c0c2216060d0b030285818a40c0c4a06061d03031e7d818e3ec0c81e60638f303267581923ac0c89d60658e3032871819338c0cb9b60654db03306581814abcc1a45e60922f30291798048bcc3235e6151af3088d798246bcc0a35e62512f31089798544bcc7215e6310af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b106 : chunk9_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk9_b106 state8_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b106 : accumulate 1160902518 4194304 chunk9_b106 state8_b106 = state9_b106 := by
  decide +kernel

private def chunk10_b106 : List Record := records 48 0x2069999332ccc91966650c3332661999230cccb1766650bb330285918042c8c2a06460903230281918c3ec8c59f64628fb23127d918b3cc8c51e64640eb231e75918e3ac8c91c64644e3231e71919336c8c91b64654d3232669919632c8ca9964650cb232665919730c8ca98646090b130285898042c4c4206261103131a7d898c3ec4c79e6264ceb13247589913ac4c81d6263ceb13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b106 : chunk10_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk10_b106 state9_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b106 : accumulate 1160902518 4194304 chunk10_b106 state9_b106 = state10_b106 := by
  decide +kernel

private def chunk11_b106 : List Record := records 48 0x1865a98b32d4c8186a634c353245da9912ed4c8176a63cbb532659a9932ad4c8956a64ca3532451a9833ed0c09f68610f3430479a1813cd0c41d68618eb431671a18938d0c61b68628db43126da18e34d0c69a68630d3432261a1922cd0ca156864cab432455a1883eccc39f66618fb330a7d99893cccc29e66630eb331675998a3accc69c6663cdb331c6d998d36ccc91a66644d333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b106 : chunk11_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk11_b106 state10_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b106 : accumulate 1160902518 4194304 chunk11_b106 state10_b106 = state11_b106 := by
  decide +kernel

private def chunk12_b106 : List Record := records 48 0xe3dc18c1ce0c50e70610c3730061b9882edcc2176e624b3730a59b9842cdcc4946e620a3730c51b98c26dcc7116e63883730469b18532d8c1996c608cb630265b18530d8c1986c604c363165db1872ed8c5966c628b3631855b18b2ad8c6146c62ca3631451b18d26d8c6136c6408b630079a9863ad4c29d6a60ceb531071a98538d4c51b6a624db530c6da98c34d4c59a6a628d353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b106 : chunk12_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk12_b106 state11_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b106 : accumulate 1160902518 4194304 chunk12_b106 state11_b106 = state12_b106 := by
  decide +kernel

private def chunk13_b106 : List Record := records 45 0x3eb1a08d40a9a0822ac590883cb590884aa5908f30c1889230bd888834b9889b38a9809240b578a24695788652ad709e489970a24699688f43008d1e7e468ebf22c9de10b54ec8e2674455736228b9b1195ed0902c664a153024cb579050ce8c0867460c2ba30611d18320e4c28e7260c73930439c9851ae4c18d7262063930a31c98a16e4c30b72600bb830259c18924e0c3127061c8383

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b106 : chunk13_b106.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b106 : ℕ := eval% accumulate 1160902518 4194304 chunk13_b106 state12_b106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b106 : accumulate 1160902518 4194304 chunk13_b106 state12_b106 = state13_b106 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b106 :
    records 669 input106 = chunk0_b106 ++ (chunk1_b106 ++ (chunk2_b106 ++ (chunk3_b106 ++ (chunk4_b106 ++ (chunk5_b106 ++ (chunk6_b106 ++ (chunk7_b106 ++ (chunk8_b106 ++ (chunk9_b106 ++ (chunk10_b106 ++ (chunk11_b106 ++ (chunk12_b106 ++ (chunk13_b106))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid106 : (records 669 input106).all (valid 7) = true := by
  rw [partition_b106]
  simp only [List.all_append, valid0_b106, valid1_b106, valid2_b106, valid3_b106, valid4_b106, valid5_b106, valid6_b106, valid7_b106, valid8_b106, valid9_b106, valid10_b106, valid11_b106, valid12_b106, valid13_b106, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b106 : state13_b106 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered106 :
    accumulate 1160902518 4194304 (records 669 input106) 0 = mask 4194304 := by
  calc
    accumulate 1160902518 4194304 (records 669 input106) 0 = state13_b106 := by
      rw [partition_b106, accumulate_append, edge0_b106, accumulate_append, edge1_b106, accumulate_append, edge2_b106, accumulate_append, edge3_b106, accumulate_append, edge4_b106, accumulate_append, edge5_b106, accumulate_append, edge6_b106, accumulate_append, edge7_b106, accumulate_append, edge8_b106, accumulate_append, edge9_b106, accumulate_append, edge10_b106, accumulate_append, edge11_b106, accumulate_append, edge12_b106, edge13_b106]
    _ = mask 4194304 := lastMask_b106

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage106 (q : ℕ) (lo : 1160902518 ≤ q) (hi : q < 1165096822) :
    Reach weight (range 132) 7 q :=
  certificate 1160902518 4194304 669 input106 witnessValid106 witnessCovered106 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1148319606≤q) (hi : q<1165096822) :
    Reach weight (range 132) 7 q := by
  by_cases t103 : q<1152513910
  · exact coverage103 q (by omega) t103
  by_cases t104 : q<1156708214
  · exact coverage104 q (by omega) t104
  by_cases t105 : q<1160902518
  · exact coverage105 q (by omega) t105
  exact coverage106 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
