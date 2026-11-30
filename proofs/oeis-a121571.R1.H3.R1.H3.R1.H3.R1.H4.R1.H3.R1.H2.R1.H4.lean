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

private def caps8 : List (List (Option ℕ)) := [[none,(some 129004351),none,none,none,none,none],[none,(some 129001465),(some 129004412),none,none,none,none],[none,(some 128997736),(some 129001584),(some 129004531),none,none,none],[none,(some 128990275),(some 128998084),(some 129001932),(some 129004879),none,none],[none,(some 128979044),(some 128990818),(some 128998627),(some 129002475),(some 129005422),none],[none,(some 128965965),(some 128980210),(some 128991984),(some 128999793),(some 129003641),(some 129006588)],[none,(some 128948580),(some 128968912),(some 128983157),(some 128994931),(some 129002740),(some 129006588)],[none,(some 128919551),(some 128952428),(some 128972760),(some 128987005),(some 128998779),(some 129006588)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 128876871),(some 128927360),(some 128960237),(some 128980569),(some 128994814),(some 129006588)],[none,(some 128830954),(some 128888645),(some 128939134),(some 128972011),(some 128992343),(some 129006588)],[none,(some 128761236),(some 128845199),(some 128902890),(some 128953379),(some 128986256),(some 129006588)],[none,(some 128675686),(some 128781568),(some 128865531),(some 128923222),(some 128973711),(some 129006588)],[none,(some 128590237),(some 128708563),(some 128814445),(some 128898408),(some 128956099),(some 129006588)],[none,(some 128478434),(some 128640726),(some 128759052),(some 128864934),(some 128948897),(some 129006588)],[none,(some 128338382),(some 128536125),(some 128698417),(some 128816743),(some 128922625),(some 129006588)],[none,(some 128160919),(some 128422345),(some 128620088),(some 128782380),(some 128900706),(some 129006588)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 127897929),(some 128266801),(some 128528227),(some 128725970),(some 128888262),(some 129006588)],[none,(some 127582670),(some 128016255),(some 128385127),(some 128646553),(some 128844296),(some 129006588)],[none,(some 127276000),(some 127744962),(some 128178547),(some 128547419),(some 128808845),(some 129006588)],[none,(some 126927578),(some 127473743),(some 127942705),(some 128376290),(some 128745162),(some 129006588)],[none,(some 126600845),(some 127189004),(some 127735169),(some 128204131),(some 128637716),(some 129006588)],[none,(some 126290353),(some 126969717),(some 127557876),(some 128104041),(some 128573003),(some 129006588)],[none,(some 125640002),(some 126723938),(some 127403302),(some 127991461),(some 128537626),(some 129006588)],[none,(some 124881881),(some 126108964),(some 127192900),(some 127872264),(some 128460423),(some 129006588)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 123960232),(some 125428046),(some 126655129),(some 127739065),(some 128418429),(some 129006588)],[none,(some 122992970),(some 124548391),(some 126016205),(some 127243288),(some 128327224),(some 129006588)],[none,(some 121618649),(some 123672334),(some 125227755),(some 126695569),(some 127922652),(some 129006588)],[none,(some 120536395),(some 122702585),(some 124756270),(some 126311691),(some 127779505),(some 129006588)],[none,(some 119231923),(some 121763478),(some 123929668),(some 125983353),(some 127538774),(some 129006588)],[none,(some 117758438),(some 120699737),(some 123231292),(some 125397482),(some 127451167),(some 129006588)],[none,(some 116073041),(some 119313859),(some 122255158),(some 124786713),(some 126952903),(some 129006588)],[none,(some 114394455),(some 118126726),(some 121367544),(some 124308843),(some 126840398),(some 129006588)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 112283038),(some 116560645),(some 120292916),(some 123533734),(some 126475033),(some 129006588)],[none,(some 110342580),(some 114814593),(some 119092200),(some 122824471),(some 126065289),(some 129006588)],[none,(some 107738615),(some 113283879),(some 117755892),(some 122033499),(some 125765770),(some 129006588)],[none,(some 105198233),(some 110979433),(some 116524697),(some 120996710),(some 125274317),(some 129006588)],[none,(some 102654927),(some 108930504),(some 114711704),(some 120256968),(some 124728981),(some 129006588)],[none,(some 100398204),(some 106932534),(some 113208111),(some 118989311),(some 124534575),(some 129006588)],[none,(some 96611386),(some 104870217),(some 111404547),(some 117680124),(some 123461324),(some 129006588)],[none,(some 91852594),(some 102156650),(some 110415481),(some 116949811),(some 123225388),(some 129006588)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 86570303),(some 97633794),(some 107937850),(some 116196681),(some 122731011),(some 129006588)],[none,(some 81387303),(some 92845880),(some 103909371),(some 114213427),(some 122472258),(some 129006588)],[none,(some 75641235),(some 87921633),(some 99380210),(some 110443701),(some 120747757),(some 129006588)],[none,(some 70305030),(some 83900066),(some 96180464),(some 107639041),(some 118702532),(some 129006588)],[none,(some 66553242),(some 80609086),(some 94204122),(some 106484520),(some 117943097),(some 129006588)],[none,(some 61078708),(some 77616733),(some 91672577),(some 105267613),(some 117548011),(some 129006588)],[none,(some 54360325),(some 72537285),(some 89075310),(some 103131154),(some 116726190),(some 129006588)],[none,(some 46705929),(some 66640723),(some 84817683),(some 101355708),(some 115411552),(some 129006588)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 38483822),(some 60300965),(some 80235759),(some 98412719),(some 114950744),(some 129006588)],[none,(some 30066414),(some 52539666),(some 74356809),(some 94291603),(some 112468563),(some 129006588)],[none,(some 22073858),(some 46604439),(some 69077691),(some 90894834),(some 110829628),(some 129006588)],[none,(some 14272320),(some 40250818),(some 64781399),(some 87254651),(some 109071794),(some 129006588)],[none,(some 7481081),(some 34207114),(some 60185612),(some 84716193),(some 107189445),(some 129006588)],[none,none,(some 29298224),(some 56024257),(some 82002755),(some 106533336),(some 129006588)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 21062931),(some 51771476),(some 78497509),(some 104476007),(some 129006588)],[none,none,(some 10054353),(some 45593512),(some 76302057),(some 103028090),(some 129006588)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,none,(some 36032851),(some 71572010),(some 102280555),(some 129006588)],[none,none,none,(some 25746909),(some 62758884),(some 98298043),(some 129006588)],[none,none,none,(some 17476488),(some 56455454),(some 93467429),(some 129006588)],[none,none,none,(some 14497109),(some 54488463),(some 93467429),(some 129006588)],[none,none,none,(some 11400912),(some 53476075),(some 93467429),(some 129006588)],[none,none,none,(some 1377213),(some 51392266),(some 93467429),(some 129006588)],[none,none,none,none,(some 43452376),(some 93467429),(some 129006588)],[none,none,none,none,(some 31782383),(some 93467429),(some 129006588)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 2588072),(some 64402587),(some 124812284)],[none,none,none,none,none,(some 62997769),(some 124812284)],[none,none,none,none,none,(some 60114772),(some 124812284)],[none,none,none,none,none,(some 55602650),(some 124812284)],[none,none,none,none,none,(some 49224256),(some 124812284)],[none,none,none,none,none,(some 40786030),(some 124812284)]]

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
private def input107 : ℕ := 0x2ce2a6c25d0256c21c6b26625d0296627d12464268e2a622691286223d02e6021d42a602510ad5e24922b5c2113ac5a2511ac5a2651ab582912a854234dc222266110d4ef889a47c46cfbe23c85e90e54ec85b0704596362002dd18212e8c006746285b930055c18c1ae0c2176e624a3731c49b98d22dcc70f6e610d3630069b18532d8c1196c604cb631061b18530d8c1986c62cbb63145db18b2cd8c5166c624b3631855b1892ad8c6146c6349b631e49b19022d8c09f6a608f3530079a9863ad4c29d6a60ceb530e71a98936d4c39b6a630d3531669a98a34d4c6996a62ccb532061a98f30d4c7186a634c353245da9942ad4c9946a60cfb43047da1803ed0c31d6862cdb432065a18f32d0c69968644c3431e61a1932ed0c9176864cb3432855a18040ccc49f66620fb330a7d99893cccc29e66634eb331675998a3accc69c66630e3331e6d998e36ccc69b66648d3332069999332ccc91966644cb332a6199962eccca97666050b230c81918340c8c120646050323187d918b3ec8c51f64638f3231a79918b3cc8c89d64638eb231a75919338c8c89c64640e3231e71919236c8cb1a64654d3232869919632c8ca1964658c3230a85898442c4c121626050b130085898940c4c4206261503131c7d898d3ec4c61f62640f3131c7989933ac4c91d62654e313286d899336c4ca9a62660cb130489818144c0c4216061d0b030a85818442c0c1a16062903031281818840c0c3a06061903031e7d818e3ec0c69f60644f3031c79818d3cc0c99d60648eb032c71819538c0ca1c6065cdb032c6d819536c0ca1b6060d2af3029579804abcc2245e60d22f30491798148bcc0245e61d1af30a8d798446bcc1a35e6091af31489798844bcc3a25e61912f31c85798d42bcc6215e62d0af32081798e40bcca9f5e650faf3267d79973cbccb1e5e654f2f3287979983abccc9c5e660e2f3346d799936bcc1275c6053ae3109971874cb8c3265c61532e30899718b4ab8c5255c6252ae3109571874ab8c6245c62d22e31491718948b8c7235c6351ae3188d719044b8c7a25c63912e31a89719442b8c9a15c6450ae32e81719640b8ca205c668fae3327d71983eb8cd1e5c664f2e33875719b3ab8c1a75a6093ad3029d69804eb4c4a65a62132d30e9969864cb4c6255a62d2ad3149569894ab4c6a45a63122d31691698f46b4c7235a6351ad3188d699244b4c8a25a64112d31e89699642b4caa15a6510ad32685699740b4cb205a65502d32881699a3eb4cc9f5a668f2d33279699c3ab4cd9d5a60d42c304a1618150b0c028586193ac30a9d61844eb0c1a7586093ac3029d618c4cb0c5a65862932c3129961884cb0c725586352ac31895618b4ab0c7245863522c31891619246b0c8a3586411ac31e8d619344b0c9225864512c32e85619642b0caa1586510ac33081619740b0ce1f5866cfac3347d619c3cb0cd9e5860152b306a5598252acc0a9566014ab30ea1598650acc2285660d42b304a1598150acc5a7566293ab3129d59884eacc3a7566193ab31c99598c4cacc925566452ab32095598f4aacc7255664922b32291599048acc7a4566511ab3268d599246acc8a35665d12b32c89599544acca22566610ab33481599840acce9f56670fab33879598752a8c329546154aa308a5518352a8c129546054aa316a1518a50a8c4a85462142a30ea1518d4ea8c6275462d3aa3149d51924ca8c8a65464132a31e9951944aa8c9a5546492aa32295519548a8ca245464d22a32491519746a8cb23546551aa3288d519844a8cba2546690aa33285519c40a8cda05466902a33c7d518c50a4c5a852629429312a1498850a4c727526353a93189d498b4ea4c9a6526493293229949904ca4c7a6526512a93269549924aa4cb245265522932891499348a4cba3526591a932a8d499844a4cda1526690a933285499c40a4cda052678fa93229d41904ea0c7a7506393a831a9d41964ca0caa6506513283269941974aa0cb25506552a832895419748a0cb24506552283328d419846a0cd225066512833a85419c42a0cda1506750283388141974c9ccb264e6553273289939984a9ccca44e6612273348d3999469cce224e66d12733489399d429ccfa04e67902733695319a4a98cca54c67122633691319a4898cea34c6711a63368d319d4498cfa14c6790a633a91299c4894cda44a6791a533a8d299f4494cf224a67d1a433c8d219f4490cf22486810a434085198c7482dd20a74825d2087481dd20674815d2147284dca1272845ca107283dca0e72835ca187085dc21670855c2147084dc21a6e865ba186e871b21b6c869b2196c87daa1e6a87da21e688859a20668899221648819223628898a216288d82226088582265e8957a245e88d7a285c89d72285a89d6a2a588a562285889d622a568a55a28568a552056ac11ab036ac09ab016ac01ab0c68c2da30a68c25a30868c1da31166c419b0f66c399b1564c51931364c5d8b1662c558b1960c61831760c6d7b1a5ec6d731a5cc716b1b5ac79631d58c71631f56c795b1d56c81531f54c79532152c91432350c913b234ec9533244ccdddb3b57

private def chunk0_b107 : List Record := records 48 0x36ac09ab016ac01ab0c68c2da30a68c25a30868c1da31166c419b0f66c399b1564c51931364c5d8b1662c558b1960c61831760c6d7b1a5ec6d731a5cc716b1b5ac79631d58c71631f56c795b1d56c81531f54c79532152c91432350c913b234ec9533244ccdddb3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b107 : chunk0_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk0_b107 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b107 : accumulate 1165096822 4194304 chunk0_b107 0 = state0_b107 := by
  decide +kernel

private def chunk1_b107 : List Record := records 48 0x1ce506b9430e10bb842ce10ab8428e109b8434dd0cb7430dd0e36436d90d36432d90fb543cd50fb443cd110b3440cd1132442c91032446c51131442c511b0444c110b044cbd12af448bd11af450b913ae450b513ad454b114ac450b113ac454ad14ab450ad14aa40ad582356

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b107 : chunk1_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk1_b107 state0_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b107 : accumulate 1165096822 4194304 chunk1_b107 state0_b107 = state1_b107 := by
  decide +kernel

private def chunk2_b107 : List Record := records 48 0xc244e6691a73328d399c449ccda24e66912733a85399f409ccf204e66d2a63349531994a98ce244c66d22633491319d4698ce234c66d1a633a89319f4298cf214c67522533891299b4894cf234a6751a533e89299e4494cfa3486791a433e89219e4490d021486810a3318e905ba414e904ba410e903ba40ce902ba428e509b9424e508b9420e507b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b107 : chunk2_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk2_b107 state1_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b107 : accumulate 1165096822 4194304 chunk2_b107 state1_b107 = state2_b107 := by
  decide +kernel

private def chunk3_b107 : List Record := records 48 0x289549934aa4c9255265922932a91499448a4c9a45265d1a932c8d499546a4cc225266d0a933485499942a4ce205266d02933c7d49914ea0c8275063d3a831c9d418d4ea0cb26506553283289941934ca0cba5506592a832a9541944aa0cba45065922832a91419946a0cc235066912833289419d42a0ce215066d0a833a81419c40a0cba64e65932732a9939944c9ccc254e6652273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b107 : chunk3_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk3_b107 state2_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b107 : accumulate 1165096822 4194304 chunk3_b107 state2_b107 = state3_b107 := by
  decide +kernel

private def chunk4_b107 : List Record := records 48 0x2a5518b50a8c5285462542a310a1518750a8c6a7546313aa3169d518a4ea8c9265464532a32099518f4ca8ca255464d2aa3249551914aa8caa45465122a32691519248a8cba3546591aa32a8d519446a8cc225465d12a33485519942a8ce205466d02a33481519e3ea8c6285262d429314a1498950a4c428526393a931a9d498c4ea4c5a75264d3293249949914ca4c8265263d3293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b107 : chunk4_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk4_b107 state3_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b107 : accumulate 1165096822 4194304 chunk4_b107 state3_b107 = state4_b107 := by
  decide +kernel

private def chunk5_b107 : List Record := records 48 0xa9598352acc129566054ab300a5598750acc3285661142b306a1598250acc0a85662d3ab3149d59894eacc4275661d3ab30c9d598e4cacc626566492ab3229559904aacc7a5566392ab32491599148acc8245663d22b3288d599346acc923566451ab32e89599644accaa25665112b33085599a40accc2056674fab3387d599c3cacc3a9546194aa30aa5518452a8c1a9546094aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b107 : chunk5_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk5_b107 state4_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b107 : accumulate 1165096822 4194304 chunk5_b107 state4_b107 = state5_b107 := by
  decide +kernel

private def chunk6_b107 : List Record := records 48 0x2a81699440b4cd1f5a664fad3347969993cb4ce1d5a66cead306a1618250b0c0a85860142c30c9d61854eb0c2275860d3ac3049d61814eb0c6265862d32c3149961894cb0c426586392ac31a95618c4ab0c5a55863922c31a91618c48b0c923586451ac3208d618f46b0c9a25864912c32289619742b0cb21586550ac32885619840b0cba058670fac3367d619a3eb0ce1e5866cf2c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b107 : chunk6_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk6_b107 state5_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b107 : accumulate 1165096822 4194304 chunk6_b107 state5_b107 = state6_b107 := by
  decide +kernel

private def chunk7_b107 : List Record := records 48 0x1a8d718c46b8c8225c63d12e31c89718d44b8ca215c64d0ae32285719740b8cb205c65102e3347d71993eb8cc1f5c668f2e33279719c3ab8cd9d5c60d3ad3049d69814eb4c0275a62532d3109969874cb4c3265a6312ad31695698a4ab4c4a55a63522d31891698b48b4c7a35a6391ad31a8d698c46b4c9225a64512d32089698f44b4cb215a6550ad32885699342b4cba05a65902d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b107 : chunk7_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk7_b107 state6_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b107 : accumulate 1165096822 4194304 chunk7_b107 state6_b107 = state7_b107 := by
  decide +kernel

private def chunk8_b107 : List Record := records 48 0x691798248bcc0a45e60122f30e8d798546bcc2235e60d1af3048d798a44bcc4225e61d12f30c89798e42bcc6a15e6310af31685799040bcc7205e654faf3287d79933ebccb9e5e658f2f32a7979943cbccc1d5e664e2f33071799a36bccc9b5e6093ae3029d71884cb8c3a65c61932e30a9971844cb8c5a55c6292ae3129571884ab8c3a55c63122e31691718a48b8c4a45c6391ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b107 : chunk8_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk8_b107 state7_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b107 : accumulate 1165096822 4194304 chunk8_b107 state7_b107 = state8_b107 := by
  decide +kernel

private def chunk9_b107 : List Record := records 48 0x285898042c4c4a06262103130a81898e3ec4c69f62630fb132079898e3cc4c99d62648eb132a71899436c4c99b62654d3133065898244c0c0a2606210b030e85818542c0c2216060d0b031481818940c0c4206061d03030c81818f3ec0c71f60634fb032279818e3cc0c69e6064ceb032475819638c0ca9c60650e3032e6d819636c0ca9b60650db03069579814abcc0255e61122f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b107 : chunk9_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk9_b107 state8_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b107 : accumulate 1165096822 4194304 chunk9_b107 state8_b107 = state9_b107 := by
  decide +kernel

private def chunk10_b107 : List Record := records 48 0x107d99853eccc49e66614f3331a75998b3accc51d66634e3331871998f36ccc71b66634db332469999034ccc99966648cb332265999530cccb1766654bb330285918640c8c1a06460903230281918c3ec8c59f64628fb231c79918d3cc8c59e64644eb231c75918d3ac8c99c64644e3232071918f38c8c91b64658d3232a69919434c8cb1964650cb232c61918542c4c221626090b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b107 : chunk10_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk10_b107 state9_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b107 : accumulate 1165096822 4194304 chunk10_b107 state9_b107 = state10_b107 := by
  decide +kernel

private def chunk11_b107 : List Record := records 48 0x165db18a2ed8c5966c628b3631259b18c2ad8c4956c630a3631a4db18f24d8c8116c604fb530479a9803cd4c31d6a614eb530675a98738d4c49b6a61cdb531869a98b34d4c51a6a634cb531665a99030d4c7986a638c3531a61a9922ed4ca156a64ca353067da1823ed0c01f68618eb43166da19032d0c79968634cb432261a18f30d0c99768648bb432659a1942ad0c02066624fb33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b107 : chunk11_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk11_b107 state10_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b107 : accumulate 1165096822 4194304 chunk11_b107 state10_b107 = state11_b107 := by
  decide +kernel

private def chunk12_b107 : List Record := records 43 0x167153612e812b610e3593312e814b313e89232134715311348943111e8173010ea1530128856af124915ae1089d62d1288d62d1328d5ac1489542a11a6e1111330886a77c44d23e2367df11e42f4872a7642d83822cb1b10016e8c1097460033a3142dc9802ae0c60d70610bb731251b98e24dcc6916e6387b730869b18034d8c2996c608cb630265b18830d8c2986c60cc363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b107 : chunk12_b107.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b107 : ℕ := eval% accumulate 1165096822 4194304 chunk12_b107 state11_b107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b107 : accumulate 1165096822 4194304 chunk12_b107 state11_b107 = state12_b107 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b107 :
    records 619 input107 = chunk0_b107 ++ (chunk1_b107 ++ (chunk2_b107 ++ (chunk3_b107 ++ (chunk4_b107 ++ (chunk5_b107 ++ (chunk6_b107 ++ (chunk7_b107 ++ (chunk8_b107 ++ (chunk9_b107 ++ (chunk10_b107 ++ (chunk11_b107 ++ (chunk12_b107)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid107 : (records 619 input107).all (valid 7) = true := by
  rw [partition_b107]
  simp only [List.all_append, valid0_b107, valid1_b107, valid2_b107, valid3_b107, valid4_b107, valid5_b107, valid6_b107, valid7_b107, valid8_b107, valid9_b107, valid10_b107, valid11_b107, valid12_b107, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b107 : state12_b107 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered107 :
    accumulate 1165096822 4194304 (records 619 input107) 0 = mask 4194304 := by
  calc
    accumulate 1165096822 4194304 (records 619 input107) 0 = state12_b107 := by
      rw [partition_b107, accumulate_append, edge0_b107, accumulate_append, edge1_b107, accumulate_append, edge2_b107, accumulate_append, edge3_b107, accumulate_append, edge4_b107, accumulate_append, edge5_b107, accumulate_append, edge6_b107, accumulate_append, edge7_b107, accumulate_append, edge8_b107, accumulate_append, edge9_b107, accumulate_append, edge10_b107, accumulate_append, edge11_b107, edge12_b107]
    _ = mask 4194304 := lastMask_b107

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage107 (q : ℕ) (lo : 1165096822 ≤ q) (hi : q < 1169291126) :
    Reach weight (range 132) 7 q :=
  certificate 1165096822 4194304 619 input107 witnessValid107 witnessCovered107 q lo hi

private def input108 : ℕ := 0x1434a5b08826c5988d36b1988e44a9908e32b9889342ad889242b5809c40a980954aa978953eb5709a38b570844eb170964ead609f4ca160a144a958932f088f227842d5ba24299c9105ee08732664797b224ab9790016e8c2097460c4ba30a41c9881ce4c18e726186b93005dc1802ce0c01570604a3831449c18724e0c591706248b830e45c18c1ae0c58d70614c3731a45b98f20dcc01b6c610d3630a65b18332d8c0996c620c363145db18b2cd8c5156c638a3631a51b18c28d8c8136c64493632049b18f24d8c7916c604fb530e75a9863ad4c29d6a620e3531a69a98c34d4c59a6a634cb531865a9922ed4c9956a64ca353047da1833cd0c01e68628eb430c75a18b38d0c51c68624e3431a6da18a36d0c79a6863ccb431c65a18d32d0ca9768650bb43265da18040ccc49f66620fb330e7d99863eccc29f66628f3331c75998d3accc61d66638e3331a71999036ccc79b66638db331a6d999334ccc91a66640d3332665999232ccca18666090b230285918640c8c2206460903231c7d918b3ec8c51f64638f3231a79918b3cc8c89d6464ce3232271919038c8ca1b6464cdb23246d919534c8ca1a6465ccb232c65919432c8c3a1626190b130a85898442c4c1a1626050b131281898840c4c3a0626190313207d898f3ec4c71f62640f3131e79898e3cc4c89d62658e3132671899636c4ca9b6265cd3132c69899732c4c1a26060513031285818842c0c2a1606110b031281818840c0c3a06063cfb031c7d818d3ec0c91e6063cf3032a7581933ac0cb9c60654e3032871819736c0cb1b60660d303089579834abcc1255e6052af30095798448bcc1a45e60922f30291798048bcc4235e61d1af30c8d798446bcc1a35e62d12f31489798944bcc4225e61d12f31c85798d42bcc8a05e64102f31e81798e40bcc6a05e658faf32a7d79943ebccb9e5e658f2f32a7979943cbccc1d5e668e2f33271799838bccc9b5e60d3ae3049d71804eb8c4a65c61932e30a9971844cb8c6255c62d2ae3149571894ab8c4255c63122e31691718948b8c7235c6351ae3188d719144b8c8225c63912e32a85719442b8c9a15c6490ae32e81719640b8caa05c65102e3347d71993eb8cd1e5c664f2e3387571844eb4c1a75a6093ad3029d698a4cb4c4a65a62132d30e9969864cb4c6255a62d2ad3149569894ab4c7245a63522d31691698a48b4c8235a63d1ad31c8d698d46b4c9225a64512d32089698f44b4cb215a6550ad32885699342b4cba05a65902d32a81699a3eb4cc9f5a66cf2d3347969993cb4c2285860d42c302a1618050b0c4275861d3ac30c9d61854eb0c227586093ac3029d618c4cb0c5a65862932c31299618e4ab0c6a5586312ac32091618f48b0c724586491ac3228d619046b0c7a35864d12c32489619144b0cba1586590ac32a85619442b0cc205865d02c3387d619b3eb0cd1f58670f2c33679618254acc0aa566114ab306a5598252acc0a9566014ab310a1598750acc3285661542b308a1598350acc1285662d3ab3149d59894eacc4275661d3ab31e99598e4cacc6a65663132b3249559914aacc8255663d2ab32691599248acc8a45664122b31e91599546acca235664d1ab3248d599744accb225665512b32889599942accc215666902b33281599d3eacce9e566214aa30ea5518652a8c2a9546114aa306a5518b50a8c5285462542a310a1518750a8c727546353aa3189d518b4ea8c5275464932a3229951904ca8c7a6546512aa3269551924aa8cb245465522a32891519348a8cba3546591aa32a8d519446a8cc22546690aa33285519c40a8cda05466902a33c7d518c50a4c5a852629429312a1498e4ea4c6a7526313a93269949924ca4c8a65264132931e9949964aa4caa5526512a932695499748a4cb245265522932891499348a4cba3526591a932a8d499944a4cc225266d0a933485499942a4cea05267102933681499e3ea4c927506453a83209d418f4ea0cb26506553283289941934ca0cba5506592a832a95419848a0cba4506592283328d419846a0cd225066512833a85419c42a0cda15067502832e9939964c9ccaa64e6652a7330953999489ccc244e66d1a73348d3999469cce224e66d12733a85399f409ccf204e6712a633695319a4a98ce244c66d22633a8d319c4698cf224c67512633e85319d4894ce244a6791a533e89299e4494d0214a67d1a433c8d219f4490cf22486810a434085198676835d20c7482dd20a74825d2087481dd20674815d2147284dca1272845ca107283dca0e72861c21770859c21570851c21b6e869ba196e861ba1d6c871b21b6c869b2196c87daa1e6a87da21e688859a20668899221648819223628898a216288d8222608997a255e8917a285c89d72285a89d6a2a588a562285889d622a568a55a28568a552066ac15ab046ac0dab026ac05ab006ac31a30b68c29a30968c21a30768c499b1166c419b0f66c59931564c51931364c5d8b1662c558b1960c61831760c6d7b1a5ec6d731a5cc716b1f58c79631d58c7d5b1e56c81531f54c79532152c91432350c953b244ec8d3b254ccdddb3b57

private def chunk0_b108 : List Record := records 48 0x46ac0dab026ac05ab006ac31a30b68c29a30968c21a30768c499b1166c419b0f66c59931564c51931364c5d8b1662c558b1960c61831760c6d7b1a5ec6d731a5cc716b1f58c79631d58c7d5b1e56c81531f54c79532152c91432350c953b244ec8d3b254ccdddb3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b108 : chunk0_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk0_b108 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b108 : accumulate 1169291126 4194304 chunk0_b108 0 = state0_b108 := by
  decide +kernel

private def chunk1_b108 : List Record := records 48 0x20e507b941ce50c3842ee10b3842ae10a38436dd0d37432dd0c3743ad90e36436d90d36432d90fb543cd50fb443cd110b3440cd1132442c91032446c51131442c511b0444c1132f44abd122f450b913ae450b513ad454b114ac450b113ac454ad14ab450ad14aa40cd582b56

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b108 : chunk1_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk1_b108 state0_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b108 : accumulate 1169291126 4194304 chunk1_b108 state0_b108 = state1_b108 := by
  decide +kernel

private def chunk2_b108 : List Record := records 48 0xca54e6612a7332913998489ccda34e6691a73328d399c449ccda24e6750a733e81399e409cce254c66d2a633495319c4898cda44c6751a63388d319e4498cea24c67d0a633a91299c4894cf234a67d12533c8929a04294cfa3486791a433e89219e4490d021486810a330ced06ba418e905ba414e904ba410e903ba40ce902ba428e509b9424e508b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b108 : chunk2_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk2_b108 state1_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b108 : accumulate 1169291126 4194304 chunk2_b108 state1_b108 = state2_b108 := by
  decide +kernel

private def chunk3_b108 : List Record := records 48 0x2099498f4ca4cb25526552a93289549934aa4cba45265922932a91499448a4c9a45265d1a932c8d499546a4cca25266112933685499a42a4cca15267502933881499b40a4cf1f526493a83229d41904ea0c7a75065932832a9941944ca0c9a65065d2a832c9541954aa0cc245065d22832c91419946a0cc235066912833289419d42a0ce215066d0a833a8141974c9ccb264e6553273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b108 : chunk3_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk3_b108 state2_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b108 : accumulate 1169291126 4194304 chunk3_b108 state2_b108 = state3_b108 := by
  decide +kernel

private def chunk4_b108 : List Record := records 48 0x10a5518752a8c329546154aa308a5518352a8c5a85462942a312a1518850a8c3a8546393aa31a9d518c4ea8c5a7546293aa3249951914ca8c8265463d32a3289551934aa8c9255465922a32a91519448a8c9a45465d1aa32c8d519546a8ca235466112a33485519942a8ce205466d02a33481519e3ea8c6285262d429314a1498950a4c727526353a93189d49934ca4c926526453293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b108 : chunk4_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk4_b108 state3_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b108 : accumulate 1169291126 4194304 chunk4_b108 state3_b108 = state4_b108 := by
  decide +kernel

private def chunk5_b108 : List Record := records 48 0x3879619b3cb0c12a5660552b308a5598352acc129566054ab300a5598850acc3a85661942b30aa1598450acc1a85660942b3169d598a4eacc4a7566213ab30e9d598f4cacc7265663532b3189959924aacc8a5566412ab31e95599348acc9245664522b32091598f48accaa3566511ab3268d599246accba25665912b32a89599444accca1566610ab33481599940acce9f56674f2b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b108 : chunk5_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk5_b108 state4_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b108 : accumulate 1169291126 4194304 chunk5_b108 state4_b108 = state5_b108 := by
  decide +kernel

private def chunk6_b108 : List Record := records 48 0x2a85699442b4c9a15a65d02d32c81699540b4cd1f5a664fad33679699a3cb4cc9e5a61142c306a1618150b0c028586213ac30e9d61864eb0c2a7586113ac3049d61814eb0c6265862d32c3149961894cb0c725586352ac31895619048b0c7a45863922c3248d619146b0c8235863d1ac32689619244b0c8a25865d0ac32c85619542b0ca215866102c32e81619c3eb0cd9f58668fac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b108 : chunk6_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk6_b108 state5_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b108 : accumulate 1169291126 4194304 chunk6_b108 state5_b108 = state6_b108 := by
  decide +kernel

private def chunk7_b108 : List Record := records 48 0x1891718b48b8c4a45c6391ae31a8d718c46b8c8a25c64112e31c89719542b8ca215c64d0ae32485719740b8cb205c65502e32881719a3eb8cc9f5c668f2e33279719c3ab8c2275a60d3ad3049d69814eb4c5265a62532d3109969874cb4c3265a6312ad31695698a4ab4c4a55a63922d31a91698b48b4c5245a6411ad31e8d698e46b4c6a35a64912d32289699044b4c7a25a6590ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b108 : chunk7_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk7_b108 state6_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b108 : accumulate 1169291126 4194304 chunk7_b108 state6_b108 = state7_b108 := by
  decide +kernel

private def chunk8_b108 : List Record := records 48 0x29579804abcc2245e60d22f30491798148bcc0245e6211af30e8d798646bcc2235e60d1af31689798a44bcc4a25e62112f30e89798e42bcc6a15e64502f32081798f40bcc7205e63502f32c7d79953ebcca1f5e65cf2f32c7979953cbcca1e5e660eaf33471799938bccc1c5e664daf3069d71824eb8c0275c62532e30c9971854cb8c2265c6312ae31695718a4ab8c4a55c6212ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b108 : chunk8_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk8_b108 state7_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b108 : accumulate 1169291126 4194304 chunk8_b108 state7_b108 = state8_b108 := by
  decide +kernel

private def chunk9_b108 : List Record := records 48 0xc85898542c4c2216260d0b130285898940c4c4206261d03130c8189903ec4c79f62638fb132079898f3cc4c71e62644eb132c71899338c4cb1b62654db132e69899634c4cb996260d13030289818942c0c421606150b030885818940c0c4206061d03031e7d818e3ec0c69f60648f3031e7981953ac0c99d6065ce3032a71819438c0cb9b60658db03306981844abcc1a55e6092af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b108 : chunk9_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk9_b108 state8_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b108 : accumulate 1169291126 4194304 chunk9_b108 state8_b108 = state9_b108 := by
  decide +kernel

private def chunk10_b108 : List Record := records 48 0x285da1932ed0c02066624fb33107d99873eccc31f66614fb331479998e3accc69d66630eb331c71998d38ccc81b6663cdb331c6d998d36ccc99a66648d3332069999332ccc91966650c3330485918142c8c3206461103230481918e3ec8c59f64628fb231c79918d3cc8c59e64644eb232671919138c8c81c64650db23266d919236c8ca9a64650d3232e65919632c8ca196461d0b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b108 : chunk10_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk10_b108 state9_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b108 : accumulate 1169291126 4194304 chunk10_b108 state9_b108 = state10_b108 := by
  decide +kernel

private def chunk11_b108 : List Record := records 48 0xa61b98d22dcc7906e600db630869b18532d8c1996c604cb631061b18a2ed8c5966c628ab631c51b18d28d8c6146c6409b632249b19024d8c7926c63c8b63027da9873ad4c31d6a614eb531071a98d34d4c61a6a62cd3531a65a98c32d4c9176a64cab532651a9823ed0c19e68600f3431475a1863ad0c59c68628e3431271a18d36d0c51b6863cd3431e65a18e32d0c69968654bb43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b108 : chunk11_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk11_b108 state10_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b108 : accumulate 1169291126 4194304 chunk11_b108 state10_b108 = state11_b108 := by
  decide +kernel

private def chunk12_b108 : List Record := records 41 0xa1a52d8441362cc469b58cc472254c847195cc449a156c449215ac04e2054c04aa554bc4a9f5ab84d1c5ab8422758b84b2756b04fa650b050a254ac49978447913c216add1214ce4882f7043993323cbd91255cbc800b746104ba30625d18520e4c40e7260c73930c35c9802ee0c01670600ab830251c18a24e0c3927062c8b831245c18722e0c60d7062c6b83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b108 : chunk12_b108.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b108 : ℕ := eval% accumulate 1169291126 4194304 chunk12_b108 state11_b108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b108 : accumulate 1169291126 4194304 chunk12_b108 state11_b108 = state12_b108 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b108 :
    records 617 input108 = chunk0_b108 ++ (chunk1_b108 ++ (chunk2_b108 ++ (chunk3_b108 ++ (chunk4_b108 ++ (chunk5_b108 ++ (chunk6_b108 ++ (chunk7_b108 ++ (chunk8_b108 ++ (chunk9_b108 ++ (chunk10_b108 ++ (chunk11_b108 ++ (chunk12_b108)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid108 : (records 617 input108).all (valid 7) = true := by
  rw [partition_b108]
  simp only [List.all_append, valid0_b108, valid1_b108, valid2_b108, valid3_b108, valid4_b108, valid5_b108, valid6_b108, valid7_b108, valid8_b108, valid9_b108, valid10_b108, valid11_b108, valid12_b108, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b108 : state12_b108 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered108 :
    accumulate 1169291126 4194304 (records 617 input108) 0 = mask 4194304 := by
  calc
    accumulate 1169291126 4194304 (records 617 input108) 0 = state12_b108 := by
      rw [partition_b108, accumulate_append, edge0_b108, accumulate_append, edge1_b108, accumulate_append, edge2_b108, accumulate_append, edge3_b108, accumulate_append, edge4_b108, accumulate_append, edge5_b108, accumulate_append, edge6_b108, accumulate_append, edge7_b108, accumulate_append, edge8_b108, accumulate_append, edge9_b108, accumulate_append, edge10_b108, accumulate_append, edge11_b108, edge12_b108]
    _ = mask 4194304 := lastMask_b108

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage108 (q : ℕ) (lo : 1169291126 ≤ q) (hi : q < 1173485430) :
    Reach weight (range 132) 7 q :=
  certificate 1169291126 4194304 617 input108 witnessValid108 witnessCovered108 q lo hi

private def input109 : ℕ := 0x10517b610e994b41189543410c85731110897b01189d5b01069972f10a9572f1287d6af11a916ae1029d62e138855ae13c9142d112add90a54ec8f2474481536248a5b1195ad490ab6a4796b4248b1890412e8c1097461043a30619d18224e4c0117261483930641c9821ee4c48d726186b930e31c9802ce0c01570614a3830c4dc18a24e0c491706208b831839c18230dcc4176e61cbb731259b9872cdcc4156e6349b731849b99022dcc6916e63c8373046db18136d8c11a6c604d3630a65b18930d8c3986c614c363125db18d2cd8c5966c628ab631851b19026d8c7936c63c9363067da9813ed4c09e6a618eb531071a98d34d4c61a6a644c353245da9912ed4ca966a650ab532655a9853ed0c19f68618f3430a79a1833cd0c09e6862ceb431475a18b38d0c71b6862cdb432069a18d34d0c81968638cb432061a18f30d0ca9768650b343127d99873eccc51e66624f3331a75998c3accc81c6663ce3331c71998d38ccc91b66640db331e6d998e36ccc99a66640d3332865999332cccb9866654c3330885918342c8c2a06461103230681918240c8c69f64630fb23167d918e3cc8c69e64630f323247591913ac8c79d6464ce3232271919336c8c91b64654d3232869919632c8ca996460513131085898742c4c321626110b130685898940c4c4206261d03130c8189903ec4c79f62644f3132079898e3cc4ca1d62648eb132275899638c4cb9b62658db132a6d899436c4cc1a6265cd3133065898046c0c2226060d13030489818144c0c022606250b031085818742c0c520606250303108181913ec0c81f6063cfb032479818f3cc0cb1d60650eb032675819738c0cb1c60654e3032e6d819536c0cc1a60660cb03009979844abcc1255e6052af30095798448bcc1a45e60922f30291798946bcc4235e61d1af30a8d798446bcc5a25e62912f31289798844bcc3a25e6390af31a85798c42bcc8a05e64102f31e81798e40bcca1f5e65cf2f32a7979993abccc1d5e668e2f33271799838bccd1b5e664daf3089d71834eb8c1275c6053ae3149971894cb8c4265c61d32e30c9971854cb8c6255c62d2ae3149571894ab8c6245c62d22e31491719046b8c7a35c6391ae31a8d718c46b8c9225c64512e32089718f44b8caa15c64d0ae32e81719540b8ca205c668fae3327d719b3cb8cd1e5c664f2e33875719b3ab8c0285a6153ad3089d69834eb4c1275a6013ad31699698a4cb4c4a65a62132d30e99698c4ab4c5255a63522d31891698b48b4c8235a63d1ad31c8d698d46b4c9a25a64912d32289699044b4c7a25a65d0ad32c85699542b4ca215a65d02d32c81699540b4cd1f5a664fad33679699a3cb4ce1d5a61142c306a1618250b0c0a85860142c3109d61874eb0c2a7586113ac3069d618c4cb0c5a65862932c31e95618e4ab0c6a55864122c31e91618e48b0c6a45864d1ac3248d619146b0c8235863d1ac32a89619444b0c9a25864912c32e85619642b0caa15866102c3387d619b3eb0ce9e58670f2c33679618354acc12a5660552b300a9598452acc1a9566054ab300a5598950acc4285661d42b30ca1598550acc228566313ab3169d598a4eacc4a7566213ab32099598f4cacc7265663532b3249559914aacc8255663d2ab32691599248acc8a45664122b31e91599646accaa3566511ab3268d599744accb225665512b32889599942accc215666902b33281599d3eacce9e566254aa310a5518752a8c329546154aa308a5518c50a8c5a85462942a312a1518850a8c727546353aa3189d518b4ea8c9a65464932a3229951904ca8c7a6546552aa3289551934aa8c9255465922a32a91519448a8c9a45465d1aa32c8d519546a8cc225466d0aa33485519942a8ce205466d02a33c7d518c50a4c5a852629429312a149904ea4c7a7526393a931a9d498c4ea4c9a6526493293229949974aa4cb25526552a93289549934aa4cba45265922932a91499448a4cc235265d1a932c8d499944a4cc22526710a933685499a42a4cea05267102933681499e3ea4c927506453a83209d418f4ea0cba65065932832a9941944ca0c9a6506612a832e9541964aa0caa55066122832e91419a46a0cca3506611a833689419a44a0cca2506750a833885419b42a0cea05066132732e9939964c9ccca54e6612a7334913999489ccc244e66d1a73348d3999469ccea24e67112733689399e429ccea14e67d02733c81399c4a98cda54c6692a633891319b4898cea34c6711a633e89319e4498cfa14c67522533891299f4694cf234a67d12533c8929a04294cfa3486791a433e8921a04290d022466810a330eed033b40aed023b406ed013b402ed003b41ce906ba418e905ba414e904ba410e903ba40ce90ab9428e509b9424e508b9420e507b9430e10bb842ce10ab8428e10db7434dd0cb7430dd0eb6438d90db6434d90cb643ed50f3543ed10f34442cd1033444c910b2440c911b1444c510b1448c111b0444c1132f44abd122f450b913ae452b5142d44eb5152c452b1142c454ad14ab476a19ab056ac11ab036ac09ab016ac35a30c68c2da30a68c25a30868c499b1166c419b0f66c59931564c51931364c5d8b1662c65831860c6d7b1a5ec6d731a5cc756b1c5ac7d631e58c75632056c7d5b1e56c81531f54c79532252c854b2550c91432350c953b244ec8d3b254ccdddb3b57

private def chunk0_b109 : List Record := records 48 0x36ac09ab016ac35a30c68c2da30a68c25a30868c499b1166c419b0f66c59931564c51931364c5d8b1662c65831860c6d7b1a5ec6d731a5cc756b1c5ac7d631e58c75632056c7d5b1e56c81531f54c79532252c854b2550c91432350c953b244ec8d3b254ccdddb3b57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b109 : chunk0_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk0_b109 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b109 : accumulate 1173485430 4194304 chunk0_b109 0 = state0_b109 := by
  decide +kernel

private def chunk1_b109 : List Record := records 48 0x41ca0f72861c21770859c21570851c21b6e869ba196e861ba1d6c871b21b6c869b2196c87daa1e6a87da21e688859a20668899221648819223628898a216289182236088982265e8957a245e8a172275c8a56a285a89d6a2a588a56228588a95a29568ed433560ad582356

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b109 : chunk1_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk1_b109 state0_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b109 : accumulate 1173485430 4194304 chunk1_b109 state0_b109 = state1_b109 := by
  decide +kernel

private def chunk2_b109 : List Record := records 48 0xea14e67d02733c81399c4a98cda54c6692a633891319b4898cea34c6711a633e89319e4498cfa14c67522533891299f4694cf234a67d12533c8929a04294cfa3486791a433e8921a04290d022466810a330eed033b40aed023b406ed013b402ed003b41ce906ba418e905ba414e904ba410e903ba40ce90ab9428e509b9424e508b94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b109 : chunk2_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk2_b109 state1_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b109 : accumulate 1173485430 4194304 chunk2_b109 state1_b109 = state2_b109 := by
  decide +kernel

private def chunk3_b109 : List Record := records 48 0x3089499c42a4cda1526690a933a81499c40a4cda052678fa93249d41914ea0c8275063d3a832e9941964ca0caa6506513283269941984aa0cba5506592a832a95419848a0cba4506691a83328d419846a0cda25066912833289419d42a0ce215066d0a833a8141984c9ccba64e6593273329539984a9ccd244e66522733091399b469ccd234e6651a733a89399c449ccda24e6790a73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b109 : chunk3_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk3_b109 state2_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b109 : accumulate 1173485430 4194304 chunk3_b109 state2_b109 = state3_b109 := by
  decide +kernel

private def chunk4_b109 : List Record := records 48 0x269951924ca8c8a65464132a31e9951954aa8ca255464d2aa32495519648a8caa45465122a32691519746a8cb23546551aa33089519b42a8cd21546650aa33881519b40a8cf1f54631429316a1498a50a4c4a8526413a931e9d498e4ea4c6a7526313a93269949924ca4c8a65265d2a932c9549954aa4ca255264d2a932e91499648a4caa4526512293308d499746a4cb23526651293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b109 : chunk4_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk4_b109 state3_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b109 : accumulate 1173485430 4194304 chunk4_b109 state3_b109 = state4_b109 := by
  decide +kernel

private def chunk5_b109 : List Record := records 48 0x8a1598c4eacc5a7566293ab3129d59884eacc8265663d32b31c99598d4cacc925566452ab32095598f4aacc9a45664922b32291599048acc7a4566591ab32a8d599446acc9a35665d12b32c89599544acca22566650ab33085599a40accca056674fab33a79598952a8c4295461d4aa30ca5518552a8c2295463142a316a1518a50a8c4a85462142a31c9d518d4ea8c6275462d3aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b109 : chunk5_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk5_b109 state4_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b109 : accumulate 1173485430 4194304 chunk5_b109 state4_b109 = state5_b109 := by
  decide +kernel

private def chunk6_b109 : List Record := records 48 0x2a1618050b0c4275861d3ac30a9d61844eb0c1a75863132c31699618a4cb0c7a5586392ac31a95619048b0c7a45863922c31a91619346b0c923586451ac3208d618f46b0caa25865112c32689619244b0cba1586590ac32a85619840b0ce1f5866cfac33a79619c3cb0cd9e5860d52b304a9598154acc02a566114ab306a5598152acc0295662542b310a1598750acc3285661542b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b109 : chunk6_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk6_b109 state5_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b109 : accumulate 1173485430 4194304 chunk6_b109 state5_b109 = state6_b109 := by
  decide +kernel

private def chunk7_b109 : List Record := records 48 0x2881719a3eb8cc9f5c66cf2e3347971993cb8ce1d5c66ceae300a169854eb4c2275a60d3ad3049d69804eb4c5a65a62932d3129969884cb4c3a65a6312ad31495698d48b4c6245a62d22d3208d698f46b4c7235a6351ad32689699244b4c8a25a64112d31e89699742b4cb215a6550ad32885699740b4cb205a65502d3347d69993eb4cd9e5a668f2d33875698450b0c1a85860942c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b109 : chunk7_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk7_b109 state6_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b109 : accumulate 1173485430 4194304 chunk7_b109 state6_b109 = state7_b109 := by
  decide +kernel

private def chunk8_b109 : List Record := records 48 0xe89798e42bcc6a15e6310af32281799040bcc7a05e63902f3287d79973cbcca9e5e664eaf33075799a38bccc9c5e660e2f3346d799936bcc2275c60d3ae3049d71814eb8c5265c62532e3109971874cb8c3265c61532e31895718b4ab8c5255c6252ae31891718b48b8c5245c6411ae31e8d718e46b8c6a35c6311ae32489719144b8c8225c63d12e32a85719342b8cba05c65502e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b109 : chunk8_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk8_b109 state7_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b109 : accumulate 1173485430 4194304 chunk8_b109 state7_b109 = state8_b109 := by
  decide +kernel

private def chunk9_b109 : List Record := records 48 0x3069899734c4cc19626011b030889818344c0c1226060513030089818942c0c4216061d0b031481818940c0c42060644fb03207d818f3ec0c91e6063cf3032c7581943ac0c99d6065ce3032c71819538c0cb9b60654db033069819832c0c0265e6112af3049579814abcc0255e61122f30691798248bcc0a45e6251af3108d798746bcc2a35e6111af31689798a44bcc4a25e62112f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b109 : chunk9_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk9_b109 state8_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b109 : accumulate 1173485430 4194304 chunk9_b109 state8_b109 = state9_b109 := by
  decide +kernel

private def chunk10_b109 : List Record := records 48 0x2e61999530ccc2216460d0b230a81918440c8c1a06460903231a7d918c3ec8c59f64638f3231a79918c3cc8c91d64644eb231e75919338c8c89c6464cdb23246d919534c8ca1a64658cb232a65918144c4c4216261d0b130c85898442c4c1a16262503131081898740c4c32062640fb131e7d89913cc4c81e62638f313287589923ac4c89d62658e3132e6d899636c4ca9b62650db13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b109 : chunk10_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk10_b109 state9_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b109 : accumulate 1173485430 4194304 chunk10_b109 state9_b109 = state10_b109 := by
  decide +kernel

private def chunk11_b109 : List Record := records 48 0x279a9863ad4c41c6a634d3531869a99130d4c9176a644bb532a59a9942ad4c9956a614fb43067da1863cd0c29e6860cf3430279a18b3ad0c51d6862ce3431c6da18b36d0c81a68634d3432065a18e32d0c8186863cc3432a5da1942cd0c49f6661cfb33147999893cccc69d66630eb332071998f38ccc71c66634e333246d999036ccc79b66638db332669999034ccca196664ccb33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b109 : chunk11_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk11_b109 state10_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b109 : accumulate 1173485430 4194304 chunk11_b109 state10_b109 = state11_b109 := by
  decide +kernel

private def chunk12_b109 : List Record := records 48 0x425d18410e8c1867460893930045c98520e4c190726087b931235c9861ae4c38c72600b3830055c18528e0c3137062893831245c18822e0c60e70608c373105db9872edcc4966e61cb3731055b98d26dcc6126e6408b731a45b98f20dcc11b6c604db630469b18134d8c2996c624c3630e61b18530d8c4976c634b3631659b18a2ad8c6146c6409b631e4db18f24d8c19f6a604fb53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b109 : chunk12_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk12_b109 state11_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b109 : accumulate 1173485430 4194304 chunk12_b109 state11_b109 = state12_b109 := by
  decide +kernel

private def chunk13_b109 : List Record := records 23 0x4145ed843a652d0462550d043215cc444225ec0462756c041a65cbc42a55cbc4a1f5abc46a45ab840a758b84e2156b84f2450b444ab7642953b23c91d12054d892296c4656b5242ada91e5ad0922c624104ba3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b109 : chunk13_b109.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b109 : ℕ := eval% accumulate 1173485430 4194304 chunk13_b109 state12_b109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b109 : accumulate 1173485430 4194304 chunk13_b109 state12_b109 = state13_b109 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b109 :
    records 647 input109 = chunk0_b109 ++ (chunk1_b109 ++ (chunk2_b109 ++ (chunk3_b109 ++ (chunk4_b109 ++ (chunk5_b109 ++ (chunk6_b109 ++ (chunk7_b109 ++ (chunk8_b109 ++ (chunk9_b109 ++ (chunk10_b109 ++ (chunk11_b109 ++ (chunk12_b109 ++ (chunk13_b109))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid109 : (records 647 input109).all (valid 7) = true := by
  rw [partition_b109]
  simp only [List.all_append, valid0_b109, valid1_b109, valid2_b109, valid3_b109, valid4_b109, valid5_b109, valid6_b109, valid7_b109, valid8_b109, valid9_b109, valid10_b109, valid11_b109, valid12_b109, valid13_b109, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b109 : state13_b109 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered109 :
    accumulate 1173485430 4194304 (records 647 input109) 0 = mask 4194304 := by
  calc
    accumulate 1173485430 4194304 (records 647 input109) 0 = state13_b109 := by
      rw [partition_b109, accumulate_append, edge0_b109, accumulate_append, edge1_b109, accumulate_append, edge2_b109, accumulate_append, edge3_b109, accumulate_append, edge4_b109, accumulate_append, edge5_b109, accumulate_append, edge6_b109, accumulate_append, edge7_b109, accumulate_append, edge8_b109, accumulate_append, edge9_b109, accumulate_append, edge10_b109, accumulate_append, edge11_b109, accumulate_append, edge12_b109, edge13_b109]
    _ = mask 4194304 := lastMask_b109

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage109 (q : ℕ) (lo : 1173485430 ≤ q) (hi : q < 1177679734) :
    Reach weight (range 132) 7 q :=
  certificate 1173485430 4194304 647 input109 witnessValid109 witnessCovered109 q lo hi

private def input110 : ℕ := 0xc315ba10e5d834110657b3126517b312a7d53210c8573110a8573111c9562f102a95ad1428952c1164221113708879b84458bc223089f90f52f4892e704755b7230bda91164d08fad684a55b020029d18610e8c0877460883931035c9871ae4c3167063083830469b98430dcc1186e620bb731459b9882cdcc3966e6408b731e41b98136d8c31a6c610d3630469b18732d8c3196c61cc3631c59b18c2cd8c5966c638ab631e4db18f24d8c01f6a610f3530479a9883ad4c39d6a618eb531471a98f32d4c6996a644c3532061a9942ed4c9976a650b3532655a9833ed0c11f68600fb430e79a1863cd0c29e6860cf3430279a18b3ad0c69c68630e3431671a18e36d0c69b6863cd3432661a1952ed0ca176864cbb432a59a1942ad0c59f66628fb33107d998c3cccc59e66628f3331079998e3accc69d66630eb332271999038ccc79c66638e3331a71999236ccca1a66650cb332665999232cccb9866658c3332861998342c8c0a16462103230e81918640c8c2a06461103230681918e3ec8c69f64630fb231e79918e3cc8c69e64648eb23227591903ac8c99c64648e3232271919636c8ca9b6465cd3232c69919534c8ca1a6465ccb230689898244c4c0a26260113131285898842c4c2216262903131281898840c4c71f62648f3132079898f3cc4ca1d6264ceb132475899738c4cb1c62654e3132871899736c4cb1b62660d3133065898046c0c1a26060913030289818044c0c521606250b031085818742c0c2a1606310303247d81913ec0c81f6063cfb03267981923cc0c81e60658eb032a7581943ac0c99d60654e3032e6d819834c0cc19606152af3089579824abcc0a55e6012af30a91798448bcc1a45e60922f3128d798846bcc3a35e6151af31889798b44bcc5225e6410af31e85798e42bcc6a15e64902f32081798f40bccb9f5e658faf32a7d79943ebccb9e5e654f2f3327579983abccd1c5e664e2f3346d799936bcc0285c6113ae3069d71824eb8c0a75c6013ae31699718a4cb8c4265c61d32e30c99718c4ab8c5a55c6292ae31a91718c48b8c5a45c62922e3208d718f46b8c7235c64912e32289718f44b8cb215c6550ae32885719342b8cba05c65502e3347d71993eb8cd9e5c668f2e33279719c3ab8c1285a60542d300a169864eb4c2a75a6113ad3069d69824eb4c0a75a6013ad3149969894cb4c4265a61d32d31c95698d4ab4c6255a63922d31a91698c48b4c8a35a6411ad31e8d698e46b4c6a35a64d12d32489699144b4c8225a65d0ad32c85699542b4ca215a65d02d32c81699b3eb4cd1f5a670f2d33679699a3cb4c0295861142c304a1618150b0c028586253ac3109d61874eb0c327586153ac3089d618e4cb0c6a65863132c31699618a4cb0c8255863d2ac31c95618d4ab0c8a45864122c31e91618e48b0c6a45864d1ac3248d619146b0c8235863d1ac32c89619544b0ca225864d12c33085619742b0cb215866502c33081619d3eb0ce1f5866cfac33a79619c3cb0cd9e5861152b306a9598254acc0aa5660152b30aa5598452acc1a9566094ab302a5598052acc4a85662142b30ea1598650acc228566313ab3169d598a4eacc4a75664132b31e99598e4cacc6a65664d2ab3249559914aacc8255663d2ab32691599248acc8a4566591ab32a8d599446acc9a35665d12b32c89599544accd21566650ab33085599a40accca056674fab33a79598952a8c4295461d4aa30ca5518552a8c6285462d42a314a1518950a8c727546353aa3189d51934ca8c9265464532a3209951964aa8caa5546512aa32695519748a8cb245465522a32891519846a8cba3546591aa32a8d519944a8cc225466d0aa33485519d40a8ce205466d02a33c7d518d50a4c6285262d429314a149904ea4c7a7526393a931a9d49944ca4c9a6526493293229949974aa4cb25526552a932895499748a4cb245265522932891499846a4cba35266912933289499844a4ce215266d0a933485499d40a4ce205266d02933c7d49934ea0c927506453a83209d418f4ea0cba65065932832a9941944ca0cc255065d2a833091419a46a0cca3506611a833689419a44a0cca2506750a833885419e40a0cea05066132732e99399a4a9ccca54e6612a7334913999489ccc244e6711a73368d399a469ccea24e67112733689399f429ccf214e67d02733c81399c4a98cda54c67522633891319b4898cea34c67d12633c89319d4894cfa34a6791a533e89299e4494d0214a67d1a433c8d21a04290d02246621da0776819da0576811da0376809da0176801da0e74835d20c7482dd20a74825d2087481dd21672855ca147284dca1272845ca107283dca1970861c21770859c21570851c21c6e86dba1a6e865ba186e875b21c6c86db21a6c865b21f6a879aa206887da21e688859a206688992216488d8a226289182236088982265e8957a245e8a172275c8a56a285a89d6a2a588a56228588a95a29568ed43b560cd582b5608d581b5604d586b4618d185b4614d184b4624cd88b3620cd8b3262ac98a32626c98bb162cc58cb0630c18daf634bd8dae634b98ead638b58fac63cb18eac640ad8fab63cad902a63ea99129642a592a8648a191a864a9d922764a999bbb67

private def chunk0_b110 : List Record := records 48 0x29568ed43b560cd582b5608d581b5604d586b4618d185b4614d184b4624cd88b3620cd8b3262ac98a32626c98bb162cc58cb0630c18daf634bd8dae634b98ead638b58fac63cb18eac640ad8fab63cad902a63ea99129642a592a8648a191a864a9d922764a999bbb67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b110 : chunk0_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk0_b110 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b110 : accumulate 1177679734 4194304 chunk0_b110 0 = state0_b110 := by
  decide +kernel

private def chunk1_b110 : List Record := records 48 0x28e509b9424e508b9420e507b9432e10c3842ee10b3842ae10a38438dd0db7434dd0cb7430dd0eb6438d90db6434d90cb643ed50f35440d10fb443cd110b3440cd1132442c911b1444c51230446c1113044cbd12af448bd142e44eb914ad450b513ad454b114ac450b1152b4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b110 : chunk1_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk1_b110 state0_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b110 : accumulate 1177679734 4194304 chunk1_b110 state0_b110 = state1_b110 := by
  decide +kernel

private def chunk2_b110 : List Record := records 48 0x18489cce234e66d1a73348d399d449cce224e66d12733e85399e429ccfa04e67902733895319b4a98cea44c67122633691319d4698cfa24c67912633a91299f4694cf234a67d12533c8929a04294cfa3486791a43408521a0448cc43b40eed033b40aed023b406ed013b402ed003b41ce906ba418e905ba414e904ba410e903ba42ce50ab94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b110 : chunk2_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk2_b110 state1_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b110 : accumulate 1177679734 4194304 chunk2_b110 state1_b110 = state2_b110 := by
  decide +kernel

private def chunk3_b110 : List Record := records 48 0x2c9549954aa4ca255265d22932c91499548a4ca24526611a932e8d499a44a4cca25266112933885499b42a4cd215267502933881499b40a4cf1f5264d3a83249d41914ea0c8275063d3a832e9941964ca0caa6506513283309541974aa0cc24506691a83328d419846a0cda25066912833289419d42a0ce215067902833a8141984c9ccba64e6692a73329539984a9ccd244e6652273

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b110 : chunk3_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk3_b110 state2_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b110 : accumulate 1177679734 4194304 chunk3_b110 state2_b110 = state3_b110 := by
  decide +kernel

private def chunk4_b110 : List Record := records 48 0x10a5518752a8c329546154aa318a1518b50a8c5285462542a31c9d518d4ea8c6275464d32a3249951914ca8c826546592aa32a9551944aa8c9a55465d22a32c91519548a8ca24546611aa32e8d519646a8caa35466512a33089519b42a8cd215467502a33881519b40a8cf1f54635429318a1498b50a4c528526413a931e9d498e4ea4c6a7526513293269949924ca4c8a65265d2a93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b110 : chunk4_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk4_b110 state3_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b110 : accumulate 1177679734 4194304 chunk4_b110 state3_b110 = state4_b110 := by
  decide +kernel

private def chunk5_b110 : List Record := records 48 0x3679618454acc1aa5660952b302a9598054acc2a9566114ab306a5598252acc0a9566014ab312a1598850acc3a85661942b308a1598c4eacc5a7566293ab3129d59904cacc7a65663932b31a9959934aacc925566452ab32095598f4aacc9a45664922b32291599646accaa3566511ab3268d599744accb225665512b33485599942accc215666902b33281599d3eacce9e566254aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b110 : chunk5_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk5_b110 state4_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b110 : accumulate 1177679734 4194304 chunk5_b110 state4_b110 = state5_b110 := by
  decide +kernel

private def chunk6_b110 : List Record := records 48 0x347d699c3cb4cd9e5a668f2d300a5618450b0c1285860542c300a161894eb0c4275861d3ac30c9d61854eb0c2275863932c31a99618c4cb0c5a65862932c32095618f4ab0c725586352ac32291619048b0c7a45863922c31a91619346b0c923586451ac3208d618f46b0cb225865512c32889619344b0cc215865d0ac32c85619940b0cc2058674fac3387d619b3eb0ce9e58670f2c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b110 : chunk6_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk6_b110 state5_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b110 : accumulate 1177679734 4194304 chunk6_b110 state5_b110 = state6_b110 := by
  decide +kernel

private def chunk7_b110 : List Record := records 48 0x2c85719542b8ca215c64d0ae32e81719540b8cd1f5c664fae33679719a3cb8cc9e5c670eae304a1698150b4c0285a6193ad30a9d69844eb4c1a75a6093ad3029d69804eb4c5265a62532d3109969874cb4c7255a6352ad31895698e48b4c6a45a63122d3228d699046b4c7a35a6391ad31a8d699344b4c9225a64512d32089699742b4cb215a6550ad32885699740b4cb205a66cfad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b110 : chunk7_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk7_b110 state6_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b110 : accumulate 1177679734 4194304 chunk7_b110 state6_b110 = state7_b110 := by
  decide +kernel

private def chunk8_b110 : List Record := records 48 0xe8d798546bcc6225e62d12f31489799042bcc7a15e6390af31a85799240bcc8205e63d02f32e7d79963ebcca9f5e650faf32e7979953cbccc9d5e660eaf33471799938bccd1b5e664daf300a171844eb8c1a75c6093ae3029d71804eb8c5a65c62932e3109971874cb8c3265c6312ae31695718a4ab8c6a45c63122e31691718a48b8c8235c63d1ae31c8d719244b8c8a25c63d12e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b110 : chunk8_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk8_b110 state7_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b110 : accumulate 1177679734 4194304 chunk8_b110 state7_b110 = state8_b110 := by
  decide +kernel

private def chunk9_b110 : List Record := records 48 0x287589933ac4c91d6265ce3132c71899538c4ca1c6265cdb132c6d899834c4cc19626011b030689818244c0c0a26060113031485818942c0c4216061d0b030a85818c40c0c91f60644fb03207d818f3ec0c99e60648f303207981963ac0ca9d60650eb032675819538c0cb9b60660d303306581854abcc2255e6092af3029579804abcc2a45e61122f30691798248bcc4a35e6211af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b110 : chunk9_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk9_b110 state8_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b110 : accumulate 1177679734 4194304 chunk9_b110 state8_b110 = state9_b110 := by
  decide +kernel

private def chunk10_b110 : List Record := records 48 0x2869999432ccc99966648cb332e61999630ccca186660d0b230285918840c8c3a06461903230a81918440c8c1a064638fb231a7d918c3ec8c79e64638f3231a7991923ac8c89d64640eb232671919238c8c89c64658db232a6d919734c8cb1a64654d3232869919732c8c1a26260913130289898044c4c4a1626210b130885898a40c4c4a06262103131c7d89923cc4c81e6263cf313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b110 : chunk10_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk10_b110 state9_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b110 : accumulate 1177679734 4194304 chunk10_b110 state9_b110 = state10_b110 := by
  decide +kernel

private def chunk11_b110 : List Record := records 48 0xe75a9863ad4c51c6a63ccb531a65a99130d4c8186a650bb53265da9942cd4c9956a60cfb43047da1803ed0c39e68618f3430a79a1833cd0c09e6862ceb431a71a18c38d0c59c68638db431a6da18f34d0c99868654bb43285da1932ed0ca9668650ab43167d998a3eccc41f66630f3331679998a3cccc41e66638eb331a75998c3accc89c66640e3331e71998e38ccc69c66648db33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b110 : chunk11_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk11_b110 state10_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b110 : accumulate 1177679734 4194304 chunk11_b110 state10_b110 = state11_b110 := by
  decide +kernel

private def chunk12_b110 : List Record := records 48 0xaa56b450a254b0459088444dc221e6e11162f088c227e43d4bd224b9c11d56dc8c2f6a44593423eb5a12956c0800a7461843a3021dd18220e4c40d7261c6b930c59c18c20e0c11a6e610c3730461b9882edcc5166e620b3730e59b99022dcc7906e604db630c69b18434d8c11a6c61ccb630c65b18730d8c7166c630b3631659b18e2ad8c7936c63c9363007da9843cd4c11e6a620eb53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b110 : chunk12_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk12_b110 state11_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b110 : accumulate 1177679734 4194304 chunk12_b110 state11_b110 = state12_b110 := by
  decide +kernel

private def chunk13_b110 : List Record := records 8 0xc315ba10e5d834110657b3126517b312a7d53210c8573110a8573111c9562f1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid13_b110 : chunk13_b110.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state13_b110 : ℕ := eval% accumulate 1177679734 4194304 chunk13_b110 state12_b110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge13_b110 : accumulate 1177679734 4194304 chunk13_b110 state12_b110 = state13_b110 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b110 :
    records 632 input110 = chunk0_b110 ++ (chunk1_b110 ++ (chunk2_b110 ++ (chunk3_b110 ++ (chunk4_b110 ++ (chunk5_b110 ++ (chunk6_b110 ++ (chunk7_b110 ++ (chunk8_b110 ++ (chunk9_b110 ++ (chunk10_b110 ++ (chunk11_b110 ++ (chunk12_b110 ++ (chunk13_b110))))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid110 : (records 632 input110).all (valid 7) = true := by
  rw [partition_b110]
  simp only [List.all_append, valid0_b110, valid1_b110, valid2_b110, valid3_b110, valid4_b110, valid5_b110, valid6_b110, valid7_b110, valid8_b110, valid9_b110, valid10_b110, valid11_b110, valid12_b110, valid13_b110, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b110 : state13_b110 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered110 :
    accumulate 1177679734 4194304 (records 632 input110) 0 = mask 4194304 := by
  calc
    accumulate 1177679734 4194304 (records 632 input110) 0 = state13_b110 := by
      rw [partition_b110, accumulate_append, edge0_b110, accumulate_append, edge1_b110, accumulate_append, edge2_b110, accumulate_append, edge3_b110, accumulate_append, edge4_b110, accumulate_append, edge5_b110, accumulate_append, edge6_b110, accumulate_append, edge7_b110, accumulate_append, edge8_b110, accumulate_append, edge9_b110, accumulate_append, edge10_b110, accumulate_append, edge11_b110, accumulate_append, edge12_b110, edge13_b110]
    _ = mask 4194304 := lastMask_b110

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage110 (q : ℕ) (lo : 1177679734 ≤ q) (hi : q < 1181874038) :
    Reach weight (range 132) 7 q :=
  certificate 1177679734 4194304 632 input110 witnessValid110 witnessCovered110 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1165096822≤q) (hi : q<1181874038) :
    Reach weight (range 132) 7 q := by
  by_cases t107 : q<1169291126
  · exact coverage107 q (by omega) t107
  by_cases t108 : q<1173485430
  · exact coverage108 q (by omega) t108
  by_cases t109 : q<1177679734
  · exact coverage109 q (by omega) t109
  exact coverage110 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
