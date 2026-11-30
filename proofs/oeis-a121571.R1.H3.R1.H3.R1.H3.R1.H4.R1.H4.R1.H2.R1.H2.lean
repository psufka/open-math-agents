import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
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

private def caps8 : List (List (Option ℕ)) := [[none,(some 134229925),none,none,none,none,none],[none,(some 134227039),(some 134229986),none,none,none,none],[none,(some 134223310),(some 134227158),(some 134230105),none,none,none],[none,(some 134215849),(some 134223658),(some 134227506),(some 134230453),none,none],[none,(some 134204618),(some 134216392),(some 134224201),(some 134228049),(some 134230996),none],[none,(some 134191539),(some 134205784),(some 134217558),(some 134225367),(some 134229215),(some 134232162)],[none,(some 134174154),(some 134194486),(some 134208731),(some 134220505),(some 134228314),(some 134232162)],[none,(some 134145125),(some 134178002),(some 134198334),(some 134212579),(some 134224353),(some 134232162)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 134102445),(some 134152934),(some 134185811),(some 134206143),(some 134220388),(some 134232162)],[none,(some 134056528),(some 134114219),(some 134164708),(some 134197585),(some 134217917),(some 134232162)],[none,(some 133986810),(some 134070773),(some 134128464),(some 134178953),(some 134211830),(some 134232162)],[none,(some 133901260),(some 134007142),(some 134091105),(some 134148796),(some 134199285),(some 134232162)],[none,(some 133815811),(some 133934137),(some 134040019),(some 134123982),(some 134181673),(some 134232162)],[none,(some 133704008),(some 133866300),(some 133984626),(some 134090508),(some 134174471),(some 134232162)],[none,(some 133563956),(some 133761699),(some 133923991),(some 134042317),(some 134148199),(some 134232162)],[none,(some 133386493),(some 133647919),(some 133845662),(some 134007954),(some 134126280),(some 134232162)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 133123503),(some 133492375),(some 133753801),(some 133951544),(some 134113836),(some 134232162)],[none,(some 132808244),(some 133241829),(some 133610701),(some 133872127),(some 134069870),(some 134232162)],[none,(some 132501574),(some 132970536),(some 133404121),(some 133772993),(some 134034419),(some 134232162)],[none,(some 132153152),(some 132699317),(some 133168279),(some 133601864),(some 133970736),(some 134232162)],[none,(some 131826419),(some 132414578),(some 132960743),(some 133429705),(some 133863290),(some 134232162)],[none,(some 131515927),(some 132195291),(some 132783450),(some 133329615),(some 133798577),(some 134232162)],[none,(some 130865576),(some 131949512),(some 132628876),(some 133217035),(some 133763200),(some 134232162)],[none,(some 130107455),(some 131334538),(some 132418474),(some 133097838),(some 133685997),(some 134232162)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 129185806),(some 130653620),(some 131880703),(some 132964639),(some 133644003),(some 134232162)],[none,(some 128218544),(some 129773965),(some 131241779),(some 132468862),(some 133552798),(some 134232162)],[none,(some 126844223),(some 128897908),(some 130453329),(some 131921143),(some 133148226),(some 134232162)],[none,(some 125761969),(some 127928159),(some 129981844),(some 131537265),(some 133005079),(some 134232162)],[none,(some 124457497),(some 126989052),(some 129155242),(some 131208927),(some 132764348),(some 134232162)],[none,(some 122984012),(some 125925311),(some 128456866),(some 130623056),(some 132676741),(some 134232162)],[none,(some 121298615),(some 124539433),(some 127480732),(some 130012287),(some 132178477),(some 134232162)],[none,(some 119620029),(some 123352300),(some 126593118),(some 129534417),(some 132065972),(some 134232162)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 117508612),(some 121786219),(some 125518490),(some 128759308),(some 131700607),(some 134232162)],[none,(some 115568154),(some 120040167),(some 124317774),(some 128050045),(some 131290863),(some 134232162)],[none,(some 112964189),(some 118509453),(some 122981466),(some 127259073),(some 130991344),(some 134232162)],[none,(some 110423807),(some 116205007),(some 121750271),(some 126222284),(some 130499891),(some 134232162)],[none,(some 107880501),(some 114156078),(some 119937278),(some 125482542),(some 129954555),(some 134232162)],[none,(some 105623778),(some 112158108),(some 118433685),(some 124214885),(some 129760149),(some 134232162)],[none,(some 101836960),(some 110095791),(some 116630121),(some 122905698),(some 128686898),(some 134232162)],[none,(some 97078168),(some 107382224),(some 115641055),(some 122175385),(some 128450962),(some 134232162)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 91795877),(some 102859368),(some 113163424),(some 121422255),(some 127956585),(some 134232162)],[none,(some 86612877),(some 98071454),(some 109134945),(some 119439001),(some 127697832),(some 134232162)],[none,(some 80866809),(some 93147207),(some 104605784),(some 115669275),(some 125973331),(some 134232162)],[none,(some 75530604),(some 89125640),(some 101406038),(some 112864615),(some 123928106),(some 134232162)],[none,(some 71778816),(some 85834660),(some 99429696),(some 111710094),(some 123168671),(some 134232162)],[none,(some 66304282),(some 82842307),(some 96898151),(some 110493187),(some 122773585),(some 134232162)],[none,(some 59585899),(some 77762859),(some 94300884),(some 108356728),(some 121951764),(some 134232162)],[none,(some 51931503),(some 71866297),(some 90043257),(some 106581282),(some 120637126),(some 134232162)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 43709396),(some 65526539),(some 85461333),(some 103638293),(some 120176318),(some 134232162)],[none,(some 35291988),(some 57765240),(some 79582383),(some 99517177),(some 117694137),(some 134232162)],[none,(some 27299432),(some 51830013),(some 74303265),(some 96120408),(some 116055202),(some 134232162)],[none,(some 19497894),(some 45476392),(some 70006973),(some 92480225),(some 114297368),(some 134232162)],[none,(some 12706655),(some 39432688),(some 65411186),(some 89941767),(some 112415019),(some 134232162)],[none,(some 3815253),(some 34523798),(some 61249831),(some 87228329),(some 111758910),(some 134232162)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 26288505),(some 56997050),(some 83723083),(some 109701581),(some 134232162)],[none,none,(some 13807111),(some 50819086),(some 81527631),(some 108253664),(some 134232162)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,(some 806643),(some 39785609),(some 76797584),(some 107506129),(some 134232162)],[none,none,none,(some 27532676),(some 66511642),(some 103523617),(some 134232162)],[none,none,none,(some 18249867),(some 58241221),(some 97220187),(some 134232162)],[none,none,none,(some 14381867),(some 55261842),(some 95253196),(some 134232162)],[none,none,none,(some 11285670),(some 53360833),(some 94240808),(some 134232162)],[none,none,none,(some 1261971),(some 51277024),(some 93352187),(some 134232162)],[none,none,none,none,(some 43337134),(some 93352187),(some 134232162)],[none,none,none,none,(some 31812897),(some 93352187),(some 134232162)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 3619342),(some 65433857),(some 125843554)],[none,none,none,none,none,(some 64029039),(some 125843554)],[none,none,none,none,none,(some 61146042),(some 125843554)],[none,none,none,none,none,(some 56633920),(some 125843554)],[none,none,none,none,none,(some 50255526),(some 125843554)],[none,none,none,none,none,(some 41279283),(some 125843554)]]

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
private def input143 : ℕ := 0x99f5ae04a9a62d049a15ccc50a750c84ba45cc44a978a42d7be21ac9d12856dc94af664004bd30019e9802eecc29576608abb30055d98228ecc3937662c8bb30e45d98c20ecc50f76600dba30a65d18430e8c5977462cb3a30875c9823ae4c09d72618e3930a71c98b36e4c49b72638cb931a65c99030e4c99772648bb93205dc9932ce4c91672614fb831079c18f38e0c69c70630e3832269c18f34e0c89970658c3832a5dc18242dcc0a16e61103730681b98240dcc71f6e634fb73187db98e3cdcc91d6e640eb732671b99436dccb9a6e654d3732869b99432dcc0a26c6110b630685b18640d8c79f6c634fb632279b18f3cd8c99d6c658e3632a71b19438d8c99c6c65cdb632c6db19436d8c0266a6152b530c91a98548d4c2246a60d23530491a98148d4c5236a6251b530c8da98546d4c5226a6410b531c85a99240d4cb9f6a65cf3532c79a99a3ad4cc1d6a668e3530899a1834cd0c0a66860133431095a1874ad0c3256862123430c91a18548d0c6226862d13431489a19340d0c920686410343307da1973cd0cd9c68668e343049d99814eccc4a66662133330e9999864cccc2a6666312b331695998a4accc4a56663123331a8d999244ccc8a26664113331e89999342cccba06665903332a81999a3ecccc9f66668f3333279999c3acccd9d66611432306a1918150c8c4276461d3b230c9d91854ec8c2276463133231699918f4ac8c725646352b232091918f48c8c9a3646451b23208d918f46c8ca226464d13232489919742c8cb21646610323387d919b3ec8ce9e64670f3233679918254c4c0aa626114b1300a5898850c4c3a862611431304a1898b4ec4c527626213b130e9d898f4cc4c726626353313189989924ac4c8256264d23132491899148c4c7a4626551b13288d899246c4cb226265513133285899842c4cd2062674fb133a79898454c0c1aa60609530302a9818552c0c2296060d4b0304a5818152c0c02960625430310a1818650c0c2a8606313b032099818e4cc0c6a66064d2b032095818f4ac0c9a46064923032291819646c0caa3606511b03268d819744c0cb226065513033485819942c0cca060674fb033a7981805abcc22c5e60d62f302b1798058bcc42b5e61d5af30cad798556bcc22b5e62d52f314a9798954bcc42a5e61d52f318a5798b52bcc5295e6254af31ca1798d50bcc6285e6493af3229d79904ebcc7a75e65932f32a9979944cbcc9a65e65d2af32c9579954abccba45e65922f3328d799846bccd225e66512f33885799b42bccea05e6256ae30eb571865ab8c62c5c62d62e314b1718958b8c72b5c6355ae318ad719254b8c8aa5c64152e31ea9719352b8c9295c6454ae320a5718f52b8cb285c65542e328a1719350b8cba75c6593ae32a9d719a4cb8cca65c66132e33695719a4ab8cca55c67122e33691719a48b8cea35c6711ae3368d719e44b8cea25c67d0ae33c85718c58b4c5ac5a62962d320ad698f56b4c72b5a6355ad326a9699254b4c8aa5a64152d31ea9699352b4c9295a6454ad32ea1699650b4caa85a65142d3309d69974eb4cb275a66932d33299699c4ab4cda55a67122d33691699d46b4cfa25a67912d324ad619156b0c82b5863d5ac32aa9619454b0c9aa5864952c32ca5619552b0ca295864d4ac32ea1619650b0caa8586653ac3309d619c4cb0cda65866932c33a95619c4ab0cda55867522c33891619f46b0cfa25867912c34085619754accb2a5665552b328a9599752accb29566554ab332a1599850accd27566653ab33a99599c4caccf255667d22b33c91599f46accf23566810ab332a5519852a8cda85466942a332a1519d4ea8ce275466d3aa33e99519e4ca8cfa5546792aa33e9151a144a8d02254671429336a1499a50a4cea7526713a93369d499f4ca4cf265267d2a93408d49a144a4d022526793a833a9d41a04aa0d024506851a83408d41a144a0d0264e6852a73409539a1489cd1234e6892a63469131a24898d1a44a631ea0b7a829ea097a821ea077a819ea057a811ea037a84de21278845e2107883de20e78835e20c78861da1776859da1576851da1c7486dd21a74865d21f72879ca1d72885c22070889ba216e881ba236c889b2216c899aa256a891aa2768899a225688a19a27668a99229648a1922b628a98a29628a18a2b608a98229608b97a2d5e8b17a0670c15c30470c0dc30270c05c30070c2dbb0a6ec25bb086ec1dbb066ec45b3106cc3db30e6cc35b3166ac55ab146ac4dab1968c61a31768c699b1c64c6d931f62c798b1d62c81831f60c7983225ec857b225cc8573245ac8d6b2658c95632756c995b2854c9d532654ce9dcbb87

private def chunk0_b143 : List Record := records 48 0x470c0dc30270c05c30070c2dbb0a6ec25bb086ec1dbb066ec45b3106cc3db30e6cc35b3166ac55ab146ac4dab1968c61a31768c699b1c64c6d931f62c798b1d62c81831f60c7983225ec857b225cc8573245ac8d6b2658c95632756c995b2854c9d532654ce9dcbb87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b143 : chunk0_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk0_b143 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b143 : accumulate 1316091766 4194304 chunk0_b143 0 = state0_b143 := by
  decide +kernel

private def chunk1_b143 : List Record := records 48 0x20f107bc41cf106bc418f10c3b42eed0b3b42aed0a3b438e90dba434e90cba43ee50f3943ae510b8440e11137442dd1037446d91136442d9133544ad5123544ed1133444ad1143344ecd1532452c91432456c51531452c51431456c11530452c1172f45abd162f40ce182b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b143 : chunk1_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk1_b143 state0_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b143 : accumulate 1316091766 4194304 chunk1_b143 state0_b143 = state1_b143 := by
  decide +kernel

private def chunk2_b143 : List Record := records 48 0x7d32a33c99519f4aa8cf255467d22a3428951a044a8ce285266d429334a1499d4ea4ce275266d3a933e99499e4ca4cfa5526811a93428949a044a4cf27506753a83409541a048a0d0a3506811a83428941a04c9cd0a54e6812a73429139a2469cd1254c68d2263449131a34894c63d416f5053d412f5043d40ef5033d40af5023d406f509bc424f108bc4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b143 : chunk2_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk2_b143 state1_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b143 : accumulate 1316091766 4194304 chunk2_b143 state1_b143 = state2_b143 := by
  decide +kernel

private def chunk3_b143 : List Record := records 48 0x2ca5619552b0ca295864d4ac32ea1619650b0caa8586653ac3309d619c4cb0cda65866932c33a95619c4ab0cda55867522c33891619f46b0cfa25867912c34085619754accb2a5665552b328a9599752accb29566554ab332a1599850accd27566653ab33a99599c4caccf255667d22b33c91599f46accf23566810ab332a5519852a8cda85466942a332a1519d4ea8ce275466d3aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b143 : chunk3_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk3_b143 state2_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b143 : accumulate 1316091766 4194304 chunk3_b143 state2_b143 = state3_b143 := by
  decide +kernel

private def chunk4_b143 : List Record := records 48 0x3691719a48b8cea35c6711ae3368d719e44b8cea25c67d0ae33c85718c58b4c5ac5a62962d320ad698f56b4c72b5a6355ad326a9699254b4c8aa5a64152d31ea9699352b4c9295a6454ad32ea1699650b4caa85a65142d3309d69974eb4cb275a66932d33299699c4ab4cda55a67122d33691699d46b4cfa25a67912d324ad619156b0c82b5863d5ac32aa9619454b0c9aa5864952c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b143 : chunk4_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk4_b143 state3_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b143 : accumulate 1316091766 4194304 chunk4_b143 state3_b143 = state4_b143 := by
  decide +kernel

private def chunk5_b143 : List Record := records 48 0x2a9979944cbcc9a65e65d2af32c9579954abccba45e65922f3328d799846bccd225e66512f33885799b42bccea05e6256ae30eb571865ab8c62c5c62d62e314b1718958b8c72b5c6355ae318ad719254b8c8aa5c64152e31ea9719352b8c9295c6454ae320a5718f52b8cb285c65542e328a1719350b8cba75c6593ae32a9d719a4cb8cca65c66132e33695719a4ab8cca55c67122e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b143 : chunk5_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk5_b143 state4_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b143 : accumulate 1316091766 4194304 chunk5_b143 state4_b143 = state5_b143 := by
  decide +kernel

private def chunk6_b143 : List Record := records 48 0x2099818e4cc0c6a66064d2b032095818f4ac0c9a46064923032291819646c0caa3606511b03268d819744c0cb226065513033485819942c0cca060674fb033a7981805abcc22c5e60d62f302b1798058bcc42b5e61d5af30cad798556bcc22b5e62d52f314a9798954bcc42a5e61d52f318a5798b52bcc5295e6254af31ca1798d50bcc6285e6493af3229d79904ebcc7a75e65932f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b143 : chunk6_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk6_b143 state5_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b143 : accumulate 1316091766 4194304 chunk6_b143 state5_b143 = state6_b143 := by
  decide +kernel

private def chunk7_b143 : List Record := records 48 0x3679918254c4c0aa626114b1300a5898850c4c3a862611431304a1898b4ec4c527626213b130e9d898f4cc4c726626353313189989924ac4c8256264d23132491899148c4c7a4626551b13288d899246c4cb226265513133285899842c4cd2062674fb133a79898454c0c1aa60609530302a9818552c0c2296060d4b0304a5818152c0c02960625430310a1818650c0c2a8606313b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b143 : chunk7_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk7_b143 state6_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b143 : accumulate 1316091766 4194304 chunk7_b143 state6_b143 = state7_b143 := by
  decide +kernel

private def chunk8_b143 : List Record := records 48 0x1695998a4accc4a56663123331a8d999244ccc8a26664113331e89999342cccba06665903332a81999a3ecccc9f66668f3333279999c3acccd9d66611432306a1918150c8c4276461d3b230c9d91854ec8c2276463133231699918f4ac8c725646352b232091918f48c8c9a3646451b23208d918f46c8ca226464d13232489919742c8cb21646610323387d919b3ec8ce9e64670f323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b143 : chunk8_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk8_b143 state7_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b143 : accumulate 1316091766 4194304 chunk8_b143 state7_b143 = state8_b143 := by
  decide +kernel

private def chunk9_b143 : List Record := records 48 0xc91a98548d4c2246a60d23530491a98148d4c5236a6251b530c8da98546d4c5226a6410b531c85a99240d4cb9f6a65cf3532c79a99a3ad4cc1d6a668e3530899a1834cd0c0a66860133431095a1874ad0c3256862123430c91a18548d0c6226862d13431489a19340d0c920686410343307da1973cd0cd9c68668e343049d99814eccc4a66662133330e9999864cccc2a6666312b33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b143 : chunk9_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk9_b143 state8_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b143 : accumulate 1316091766 4194304 chunk9_b143 state8_b143 = state9_b143 := by
  decide +kernel

private def chunk10_b143 : List Record := records 48 0x205dc9932ce4c91672614fb831079c18f38e0c69c70630e3832269c18f34e0c89970658c3832a5dc18242dcc0a16e61103730681b98240dcc71f6e634fb73187db98e3cdcc91d6e640eb732671b99436dccb9a6e654d3732869b99432dcc0a26c6110b630685b18640d8c79f6c634fb632279b18f3cd8c99d6c658e3632a71b19438d8c99c6c65cdb632c6db19436d8c0266a6152b53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b143 : chunk10_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk10_b143 state9_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b143 : accumulate 1316091766 4194304 chunk10_b143 state9_b143 = state10_b143 := by
  decide +kernel

private def chunk11_b143 : List Record := records 39 0x99f5ae04a9a62d049a15ccc50a750c84ba45cc44a978a42d7be21ac9d12856dc94af664004bd30019e9802eecc29576608abb30055d98228ecc3937662c8bb30e45d98c20ecc50f76600dba30a65d18430e8c5977462cb3a30875c9823ae4c09d72618e3930a71c98b36e4c49b72638cb931a65c99030e4c99772648bb93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b143 : chunk11_b143.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b143 : ℕ := eval% accumulate 1316091766 4194304 chunk11_b143 state10_b143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b143 : accumulate 1316091766 4194304 chunk11_b143 state10_b143 = state11_b143 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b143 :
    records 567 input143 = chunk0_b143 ++ (chunk1_b143 ++ (chunk2_b143 ++ (chunk3_b143 ++ (chunk4_b143 ++ (chunk5_b143 ++ (chunk6_b143 ++ (chunk7_b143 ++ (chunk8_b143 ++ (chunk9_b143 ++ (chunk10_b143 ++ (chunk11_b143))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid143 : (records 567 input143).all (valid 7) = true := by
  rw [partition_b143]
  simp only [List.all_append, valid0_b143, valid1_b143, valid2_b143, valid3_b143, valid4_b143, valid5_b143, valid6_b143, valid7_b143, valid8_b143, valid9_b143, valid10_b143, valid11_b143, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b143 : state11_b143 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered143 :
    accumulate 1316091766 4194304 (records 567 input143) 0 = mask 4194304 := by
  calc
    accumulate 1316091766 4194304 (records 567 input143) 0 = state11_b143 := by
      rw [partition_b143, accumulate_append, edge0_b143, accumulate_append, edge1_b143, accumulate_append, edge2_b143, accumulate_append, edge3_b143, accumulate_append, edge4_b143, accumulate_append, edge5_b143, accumulate_append, edge6_b143, accumulate_append, edge7_b143, accumulate_append, edge8_b143, accumulate_append, edge9_b143, accumulate_append, edge10_b143, edge11_b143]
    _ = mask 4194304 := lastMask_b143

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage143 (q : ℕ) (lo : 1316091766 ≤ q) (hi : q < 1320286070) :
    Reach weight (range 132) 7 q :=
  certificate 1316091766 4194304 567 input143 witnessValid143 witnessCovered143 q lo hi

private def input144 : ℕ := 0x1b3ea5c8a04699c09136c5a88152b1a8903ec9989450bd809b4cb980a052a9809243108fa87e48143e2489de91162ec86b1764418ba234d1b11f62d8800a7a6082bd30211e9821af0c40a786209bb31449d98a22ecc4117663083b31839d98c1aecc01b74618cba30865d18132e8c49874630b3a31c49d1813ee4c39d7262cdb93146dc98736e4c69a72628d3931c65c98c32e4c99772644ab932071c19034e0ca1970648cb832265c19630e0ca9870650c3830885b98242dcc0a16e6010b730e81b98640dcc2a06e60d03730481b98e3edcc71e6e634f3732275b99436dccb1a6e654d3732e65b99532dcc1226c60513630e85b18542d8c4a06c6210363227db1903ed8c79f6c638fb632479b18f3cd8c99d6c658db632a6db19734d8cc196c60533530a95a9844ad4c4246a60d2353148da98946d4c4236a61d1b531889a98b44d4c7a16a63d03533275a99a38d4cc9c6a61533430099a1874ad0c3256862523430e91a18a46d0c4a36863913431a89a19242d0c8a16863d0b432481a19b38d0cd1c686093b33029d99894cccc3a66661533331895998b4accc525666252b331a91998c48ccc5246663d1b331a8d999542ccc9a16665d03332c81999a3ecccc9f6666cf333347999993cccce1d6666ceb3300a5918450c8c128646253b230c9d918e4cc8c6a6646313323169991904ac8c7a5646352b232291918f48c8c724646352323268d919644c8caa26464d13233085919642c8cca06466103233a7d919c3ec8cd9f64670f3233679918354c4c12a6260153130aa5898352c4c0a9626014b1312a1898850c4c328626114313189d898b4ec4c527626213b131e99898e4cc4c6a6626492b132095898f4ac4c8a46264123132c8d899546c4ca236264d1b132c89899544c4ca22626650b133085899a40c4cca062674fb133a79898056c0c2aa60611530306a9818254c0c0aa6060153030ca5818452c0c129606054b0314a1818950c0c4286061d43030ca1818c4ec0c5a7606293b03129d81914cc0c8266063933031a9981934ac0c925606452b032891819148c0cba3606551b03288d819844c0cd21606650b033085819b40c0cd206066503033a7d81805abcc22c5e60962f312ad798856bcc3ab5e6195af308ad798c54bcc5aa5e62952f312a9798c52bcc5295e64142f31ea1798e50bcc6a85e6493af3229d79904ebcc7a75e65d32f32c9979954cbcca265e65d2af32c95799848bccba45e6691af3328d799846bccda25e66912f33289799d42bcce215e67502f316b5718a5ab8c4ad5c6216ae30eb571865ab8c62c5c62d62e314b1718f56b8c72b5c6355ae318ad719254b8c8aa5c64152e31ea9719352b8c9295c65942e32aa1719450b8c9a85c65d3ae32c9d719a4cb8cca65c6712ae33695719a4ab8ce245c66d22e33a8d719c46b8cf225c67d0ae31cb1698d58b4c62c5a62d62d314b1699056b4c7ab5a6395ad31aad699354b4c92a5a64552d326a5699252b4c8a95a65d42d32ca1699550b4ca285a6613ad32e9d699a4cb4cca65a6712ad33695699b48b4cea35a67d12d33c89699356b0c92b586455ac320ad618f56b0caaa5865152c326a9619752b0cb29586554ac328a5619352b0cc285865d42c32ca161994eb0cc275867132c33699619d4ab0ce255867522c33e8d619e46b0cfa25867912c34085619754accb2a5665552b330a5599752accb295666942b332a1599850accda7566693ab3329d599d4cacce265667d2ab33c95599f48accf245667d1ab34085599a52a8cca9546614aa336a1519a50a8cea7546713aa3369d519f4ca8cf265467d2aa33c9551a046a8d0a25468112a338a1499b50a4cd28526753a93389d499f4ca4cf26526811a93428949a044a4cfa7506793a83409541a048a0d0a3506813273429539a04a9cd0a44e6891a73469531a24a98d1a44c6892263469129867c831ea0b7a829ea097a821ea077a819ea057a811ea1378849e21178841e20f78839e20d78865da187685dda1676855da1476875d21c7486dd21a74865d21f72879ca2170881c2226e885ba206e88db2226c899aa256a891aa2768899a2286689d9a2a648a59228648ad8a2a628a58a2b608a98229608b97a2d5e8b17a0072c19c30570c11c30370c09c30170c01c30c6ec2dbb0a6ec25bb086ec1dbb116cc41b30f6cc39b3166ac55ab146ac4dab1968c61a31768c6d9b1a66c71931f62c798b1d62c81831f60c7983225ec857b235cc8973255ac916b235ac99632558ca15b2756c995b2854c9d532654ce9dcbb87

private def chunk0_b144 : List Record := records 48 0x370c09c30170c01c30c6ec2dbb0a6ec25bb086ec1dbb116cc41b30f6cc39b3166ac55ab146ac4dab1968c61a31768c6d9b1a66c71931f62c798b1d62c81831f60c7983225ec857b235cc8973255ac916b235ac99632558ca15b2756c995b2854c9d532654ce9dcbb87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b144 : chunk0_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk0_b144 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b144 : accumulate 1320286070 4194304 chunk0_b144 0 = state0_b144 := by
  decide +kernel

private def chunk1_b144 : List Record := records 48 0x22f1083c41ef1073c41af10cbb430ed0bbb42ced0abb428ed0eba438e90dba434e90cba43ee50f39442e11038444dd10b7440dd11b6444d9133544ad5123544ed11334450cd13b3454c914b2450c915b1454c514b1456c11530452c1172f45abd162f400e5833860ae182386

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b144 : chunk1_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk1_b144 state0_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b144 : accumulate 1320286070 4194304 chunk1_b144 state0_b144 = state1_b144 := by
  decide +kernel

private def chunk2_b144 : List Record := records 48 0x34a1519d4ea8ce275466d3aa33e99519e4ca8cfa5546792aa3408d51a144a8d02254671429336a1499a50a4cea7526713a933e99499e4ca4d0235268512934089499f4ea0cf27506812a83409141a146a0d0264e6852a73409539a1489cd1234e68d2a63449531a34898d1244c68d22530cf9063d416f5053d412f5043d40ef5033d40af5023d426f1093c4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b144 : chunk2_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk2_b144 state1_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b144 : accumulate 1320286070 4194304 chunk2_b144 state1_b144 = state2_b144 := by
  decide +kernel

private def chunk3_b144 : List Record := records 48 0x1ead619554b0ca2a5864d52c32ea5619652b0caa9586514ac326a5619850b0cba85865942c3329d61984eb0ce265866d32c33a95619c4ab0cea45867d1ac33c8d619f44b0cf22586810ac32ea9599654accaaa566614ab32ea5599652accd285666542b330a1599b4eaccd27566653ab33a99599c4caccfa5566792ab33e91599e48accfa3566810ab334a5519952a8cc295466d42a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b144 : chunk3_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk3_b144 state2_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b144 : accumulate 1320286070 4194304 chunk3_b144 state2_b144 = state3_b144 := by
  decide +kernel

private def chunk4_b144 : List Record := records 48 0x28a1719350b8cba75c6593ae3349971994cb8ce255c66d2ae33495719c48b8cda45c6751ae3388d719e44b8cfa15c63962d31ab1698c58b4c5ac5a62962d320ad698f56b4c72b5a6355ad326a9699254b4c8aa5a64d4ad324a5699152b4cba85a65942d32aa1699450b4cc275a65d3ad3349969994cb4ce255a66d2ad33691699d46b4cfa25a67912d326ad619256b0c8ab586415ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b144 : chunk4_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk4_b144 state3_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b144 : accumulate 1320286070 4194304 chunk4_b144 state3_b144 = state4_b144 := by
  decide +kernel

private def chunk5_b144 : List Record := records 48 0x18a5798a52bcc8285e63d42f31ca1798d50bcc9275e6453af3209d798f4ebccba65e65932f32a9979944cbccba55e6592af33091799748bccd235e6651af3308d799b44bccd225e66512f33a85799c42bccea05e62d6ae314b571895ab8c42d5c61d6ae30cb5718c58b8c5ac5c62962e31ead718e56b8c6ab5c6315ae324a9719154b8c82a5c63d52e326a5719252b8cb285c65542e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b144 : chunk5_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk5_b144 state4_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b144 : accumulate 1320286070 4194304 chunk5_b144 state4_b144 = state5_b144 := by
  decide +kernel

private def chunk6_b144 : List Record := records 48 0x4a9818154c0c02a606194b0308a5818252c0c0a960629430312a1818850c0c3a8606194303189d818b4ec0c527606253b03229981904cc0c726606353303269581924ac0c8a56065123032291819746c0caa3606511b033089819a42c0cca1606610b033681819a40c0cca060674fb0300b5798458bcc12c5e6255af310ad798756bcc32b5e6115af318a9798b54bcc52a5e62552f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b144 : chunk6_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk6_b144 state5_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b144 : accumulate 1320286070 4194304 chunk6_b144 state5_b144 = state6_b144 := by
  decide +kernel

private def chunk7_b144 : List Record := records 48 0x2c85919940c8cc2064674fb23387d919b3ec8ce1e6466cf32306a9898254c4c02a626154b1306a5898152c4c02962625431310a1898650c4c228626313b13169d898a4ec4c4276263d33131c99898d4cc4c925626412b131e95899148c4c824626591b132a8d899446c4c9a36265913132a89899444c4cca1626610b133481899940c4ce9f62674f31300ad818554c0c22a6060d5303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b144 : chunk7_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk7_b144 state6_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b144 : accumulate 1320286070 4194304 chunk7_b144 state6_b144 = state7_b144 := by
  decide +kernel

private def chunk8_b144 : List Record := records 48 0x3671a19a38d0c127666053b33129999874cccc2a6666312b331695998a4accc4a56663523331891998a48ccc7a3666351b332a85999342cccba0666590333347d99993ecccd9e66668f3333279999c3acccd9d666014b2308a1918250c8c4a7646193b231c99918d4cc8c6266462d33232095918f4ac8c6a56464523231e91918e48c8c6a46464d1b232c89919544c8c9a2646610b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b144 : chunk8_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk8_b144 state7_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b144 : accumulate 1320286070 4194304 chunk8_b144 state7_b144 = state8_b144 := by
  decide +kernel

private def chunk9_b144 : List Record := records 48 0x2a65b98244d8c0a26c61d0b630a85b18940d8c4206c644fb63207db18f3ed8c71f6c648f3631e79b1933ad8cb1b6c654db632e69b19832d8c0a66a6152b530895a98848d4c1a46a6291b53128da98846d4c3a36a63113531689a98f42d4c7a06a664eb533471a99938d4c2a66860133430e95a1864ad0c4a46861d2343148da18946d0c7226863513432485a19142d0c7a1686490343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b144 : chunk9_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk9_b144 state8_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b144 : accumulate 1320286070 4194304 chunk9_b144 state8_b144 = state9_b144 := by
  decide +kernel

private def chunk10_b144 : List Record := records 48 0x1445d98822ecc6107663073b31835d98036e8c31974610cba30265d18930e8c6167463893a3027dc9873ae4c59b72628db930e6dc98d34e4c51a72638cb931865c9932ee4c89572640e3832069c19432e0c91970644cb832c61c19530e0ca18706110b730485b98142dcc0216e61d03730c81b98540dcc1a06e60903731c7db98e3cdcc69e6e644eb73286db99634dcca9a6e65ccb73

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b144 : chunk10_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk10_b144 state9_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b144 : accumulate 1320286070 4194304 chunk10_b144 state9_b144 = state10_b144 := by
  decide +kernel

private def chunk11_b144 : List Record := records 24 0x367d4b91408d3381226d8b5102a56351207d933128a17b013699730140a553012486211f50fc90287c4913bd222c5d90d62ec883174469a3623ec5b10014f4c1057a60423d30435e18814f0c4137662893b3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b144 : chunk11_b144.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b144 : ℕ := eval% accumulate 1320286070 4194304 chunk11_b144 state10_b144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b144 : accumulate 1320286070 4194304 chunk11_b144 state10_b144 = state11_b144 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b144 :
    records 552 input144 = chunk0_b144 ++ (chunk1_b144 ++ (chunk2_b144 ++ (chunk3_b144 ++ (chunk4_b144 ++ (chunk5_b144 ++ (chunk6_b144 ++ (chunk7_b144 ++ (chunk8_b144 ++ (chunk9_b144 ++ (chunk10_b144 ++ (chunk11_b144))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid144 : (records 552 input144).all (valid 7) = true := by
  rw [partition_b144]
  simp only [List.all_append, valid0_b144, valid1_b144, valid2_b144, valid3_b144, valid4_b144, valid5_b144, valid6_b144, valid7_b144, valid8_b144, valid9_b144, valid10_b144, valid11_b144, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b144 : state11_b144 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered144 :
    accumulate 1320286070 4194304 (records 552 input144) 0 = mask 4194304 := by
  calc
    accumulate 1320286070 4194304 (records 552 input144) 0 = state11_b144 := by
      rw [partition_b144, accumulate_append, edge0_b144, accumulate_append, edge1_b144, accumulate_append, edge2_b144, accumulate_append, edge3_b144, accumulate_append, edge4_b144, accumulate_append, edge5_b144, accumulate_append, edge6_b144, accumulate_append, edge7_b144, accumulate_append, edge8_b144, accumulate_append, edge9_b144, accumulate_append, edge10_b144, edge11_b144]
    _ = mask 4194304 := lastMask_b144

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage144 (q : ℕ) (lo : 1320286070 ≤ q) (hi : q < 1324480374) :
    Reach weight (range 132) 7 q :=
  certificate 1320286070 4194304 552 input144 witnessValid144 witnessCovered144 q lo hi

private def input145 : ℕ := 0x428d9b88746c1b09530cda09f44b190a044ad909948b9888d54bd80954ebd80a24ea98090510890a4804356bf232c5c91f68d492b1684a17b320229e9810af4c090786107bc30039e1841af0c30c7861463c30a5dd9812eecc11576604abb31641d98038e8c01b7462cb3a31459d19026e8c8927463c93a3027dc9853ae4c51c72630db93166dc98d34e4c89872650ab930081c1893ce0c61d70658c3832861c18442dcc1216e62503730881b99238dccb9a6e654d3732e65b98344d8c1226c60513631085b18742d8c89f6c640fb631e7db1923cd8c79e6c658e3632871b1844cd4c1256a62523531091a98548d4c5a36a6211b530e8da98b44d4c8a16a63d0b532281a99040d4cc1f6a61533430699a1814cd0c4a5686192b430895a18748d0c5a36863513432685a19242d0c8a1686410b431e85a19240d0cc1f68664f343089d99834eccc127666053b33149999884cccc3266662d2b331495998d48ccc6246662d2333208d998e46ccc8a26663d13332c85999342cccba066668fb33327d999b3cccce1d66601532302a5918052c8c4a7646213b230e9d91864ec8c2a76463933231699918f4ac8c7256464923232291918f48c8c8a36465913232889919344c8cc216465d0b233281919d3ec8ce1f64670f32306a9898154c4c2a9626114b1306a5898152c4c4a86262143130ca1898550c4c4a76264133131c9989934ac4c9256264d23132291899546c4ca236264d1b132a89899a42c4cca1626610b133481899940c4ce9f626015b030ca9818354c0c12a60605530300a9818752c0c329606154b0308a5818b50c0c52860625430310a1818750c0c6a7606313b03169d818a4ec0c9266064533031e9981944ac0c9256065123032691819248c0cb23606551b03288d819844c0cd21606650b033881819e3ec0c02e5e6096af302b579805abcc2ac5e60d62f304b1798158bcc02c5e6255af310ad798756bcc32b5e6155af318a9798b54bcc52a5e6394af31aa5798c52bcc5a95e6294af320a1798f50bcc7285e63542f3269d79924ebcc8a75e6413af31e9d79974cbccb265e65532f3289979984abccba55e66122f3348d799946bccc235e67112f33689799a44bcce215e67902f316b5718a5ab8c4ad5c6216ae30eb5718c58b8c5ac5c62962e320ad718f56b8c72b5c6355ae326a9719254b8c8aa5c64152e31ea9719352b8c9295c6454ae32ea1719650b8caa85c65142e32e9d71964eb8cd265c66532e33895719b4ab8ce245c66d22e33a8d719f44b8cf225c63962d31ab1698c58b4c5ac5a6455ad320ad698f56b4c72b5a6355ad326a9699254b4c8aa5a6554ad328a5699352b4c9295a65d42d32ca1699550b4ca285a6613ad33699699a4cb4cca65a6752ad33895699b4ab4cea45a67122d33691699d46b4cfa25a67912d326ad619256b0c8ab586415ac31ead619654b0caaa5865152c326a9619752b0cb29586554ac328a5619850b0cba8586693ac3329d61984eb0ce265866d32c33a95619c4ab0cea45867d1ac33c8d619f44b0d0215865d52b32ca9599554accc295665d4ab334a1599950accc28566713ab3369d599a4eaccea65667d2ab33c95599f48accf245668112b334a5519952a8cc295467142a336a1519a50a8cea7546713aa33e99519e4ca8cfa55468512a34089519c50a4cda8526753a93389d499f4ca4cf26526851a93408d49a144a4cfa7506793a83409541a148a0d024506851a83409939a14a9cd0a44e6891a73469531a24a98d1a44c6892263469129877c819f2057c811f2037c809f2017c801f20c7a82dea0a7a825ea087a81dea067a815ea1378849e21178841e20f78839e20d78865da187685dda1676855da1d74871d21b74869d2197487dca1e72885c22070889ba216e891b2236c889b2276a899aa256a89da226688a19a27668a99229648a1922b628a98a29628ad822a608a5822e5e8b57a2c5e8f9403960ce182b8608e181b8604e180b8618dd85b7614dd84b7610dd83b7622d9883661ed9873662cd58ab5628d58cb4630d18db3634cd8eb2638c98fb163cc58eb1640c18fb063cc1912f642bd91ae644b992ad648b591ad64cb192ac650ad93ab64cad942a64ea9932a676ee9dcbb87

private def chunk0_b145 : List Record := records 48 0x8e181b8604e180b8618dd85b7614dd84b7610dd83b7622d9883661ed9873662cd58ab5628d58cb4630d18db3634cd8eb2638c98fb163cc58eb1640c18fb063cc1912f642bd91ae644b992ad648b591ad64cb192ac650ad93ab64cad942a64ea9932a676ee9dcbb87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b145 : chunk0_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk0_b145 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b145 : accumulate 1324480374 4194304 chunk0_b145 0 = state0_b145 := by
  decide +kernel

private def chunk1_b145 : List Record := records 48 0x49e21178841e20f78839e20d78865da187685dda1676855da1d74871d21b74869d2197487dca1e72885c22070889ba216e891b2236c889b2276a899aa256a89da226688a19a27668a99229648a1922b628a98a29628ad822a608a5822e5e8b57a2c5e8f9403960ce182b86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b145 : chunk1_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk1_b145 state0_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b145 : accumulate 1324480374 4194304 chunk1_b145 state0_b145 = state1_b145 := by
  decide +kernel

private def chunk2_b145 : List Record := records 48 0x753aa3389d519f4ca8cf265467d2aa3428951a044a8ce285266d42933a9d499c4ea4cfa6526793293428d49a046a4d0a25267d3a833c9d41a04aa0d0a4506812283428d41a04c9cd0a54e6852273448d39a34a98d1254c68d2263449131a34894c3be40cf902be408f901be404f900be400f9063d416f5053d412f5043d40ef5033d40af509bc4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b145 : chunk2_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk2_b145 state1_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b145 : accumulate 1324480374 4194304 chunk2_b145 state1_b145 = state2_b145 := by
  decide +kernel

private def chunk3_b145 : List Record := records 48 0x22ad619056b0c7ab5865952c32aa9619454b0c9aa5865d4ac32ca5619552b0ca295866142c32ea1619a4eb0cca7586613ac33899619b4cb0cea5586712ac33a91619f46b0cf235867d12c34085619754accb2a5665552b330a5599752accd285666542b330a1599c4eaccda7566693ab33a99599f4aaccf255667d22b33c9159a044accd29546654aa330a5519c50a8cda85466942a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b145 : chunk3_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk3_b145 state2_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b145 : accumulate 1324480374 4194304 chunk3_b145 state2_b145 = state3_b145 := by
  decide +kernel

private def chunk4_b145 : List Record := records 48 0x2aa1719450b8cba75c6593ae3349971994cb8ce255c66d2ae33891719b48b8cea35c67d12e33c89718e58b4c6ac5a63162d316b1699156b4c82b5a63d5ad31cad698d56b4c9aa5a64952d322a9699552b4ca295a64d4ad324a5699750b4cb285a65542d328a169984eb4cda65a66932d33299699d4ab4ce255a66d2ad33a91699c48b4cda45a6751ad33e89699e44b4c9ab586495ac3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b145 : chunk4_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk4_b145 state3_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b145 : accumulate 1324480374 4194304 chunk4_b145 state3_b145 = state4_b145 := by
  decide +kernel

private def chunk5_b145 : List Record := records 48 0x16a5798a52bcc8285e63d42f31ca1798d50bcc9a75e6493af3229d79904ebcc7a75e65d32f32c9979954cbcca265e6612af32e95799848bccd235e6651af3308d799c44bccda25e66912f33885799e40bcc5ad5c6296ae312b571885ab8c3ad5c63162e316b1718a58b8c82b5c63d5ae31cad718d56b8c9aa5c64952e322a9719054b8c7aa5c64d4ae324a5719152b8cba85c65942e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b145 : chunk5_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk5_b145 state4_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b145 : accumulate 1324480374 4194304 chunk5_b145 state4_b145 = state5_b145 := by
  decide +kernel

private def chunk6_b145 : List Record := records 48 0xca5818552c0c2296062d430314a1818950c0c4286061d43031a9d818c4ec0c5a7606293b03249981914cc0c7a6606512b032495819448c0c9a46064923032c8d819546c0ca236066113033485819942c0ce2060678fb0300b979825abcc0ad5e6016af30ab1798358bcc12c5e60562f300b1798956bcc42b5e61d5af30cad798556bcc62a5e62d52f314a9798e52bcc6a95e6314af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b145 : chunk6_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk6_b145 state5_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b145 : accumulate 1324480374 4194304 chunk6_b145 state5_b145 = state6_b145 := by
  decide +kernel

private def chunk7_b145 : List Record := records 48 0x1c95919248c8c8a46463d2323228d919644c8ca226464d13233085919742c8cca064674fb23387d919c3cc8c1aa6260553130aa5898452c4c1a9626054b1312a1898850c4c328626154313129d89904cc4c7266264d2b132495899348c4c8a4626551b13288d899346c4caa2626690b133285899842c4cd206266503133a7d898056c0c32a6060d530304a9818154c0c02a6061d4b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b145 : chunk7_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk7_b145 state6_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b145 : accumulate 1324480374 4194304 chunk7_b145 state6_b145 = state7_b145 := by
  decide +kernel

private def chunk8_b145 : List Record := records 48 0x1295a1864ad0c2256861d2343168da18d44d0c9a1686490b432285a19042d0c7a1686490343307da1993cd0c2276660d3b33049d99814eccc5266662133330c99998b4accc5256663523331891998b48ccc823666391b332289998f44cccb216664d0b332e81999a3ecccc9f6666cf3333875998054c8c0a9646014b23129d91884ec8c3a7646193b230a9d918e4cc8c5a66463d2b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b145 : chunk8_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk8_b145 state7_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b145 : accumulate 1324480374 4194304 chunk8_b145 state7_b145 = state8_b145 := by
  decide +kernel

private def chunk9_b145 : List Record := records 48 0x1471c98c36e4c59b72634d3932261c9942ae4c02070624f3831875c19630e0ca18706110b730485b98940dcc2206e648e3732e69b99534dccb996e60d13630489b18144d8c4216c61d0b63227db1903ed8c79f6c648f3631e79b19638d8ca1c6c61133530495a98948d4c4246a6152353168da98846d4c3a36a62d13532285a98f42d4c8a06a6410353307da9854cd0c1a6686053343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b145 : chunk9_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk9_b145 state8_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b145 : accumulate 1324480374 4194304 chunk9_b145 state8_b145 = state9_b145 := by
  decide +kernel

private def chunk10_b145 : List Record := records 38 0x10a366e21d1b06c254c336827d12c6428112b6426522e6223552f602553af602893aa6024144224292010d5afc8cb17247da3524ac5a1285ecc808a7a6042bd30241e1841ef0c00e786106bc30c31e18518f0c29776604bbb30455d9812aecc59076600e3a3006dd18b2ce8c516746409ba32249d18f24e8c09f72614eb93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b145 : chunk10_b145.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b145 : ℕ := eval% accumulate 1324480374 4194304 chunk10_b145 state9_b145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b145 : accumulate 1324480374 4194304 chunk10_b145 state9_b145 = state10_b145 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b145 :
    records 518 input145 = chunk0_b145 ++ (chunk1_b145 ++ (chunk2_b145 ++ (chunk3_b145 ++ (chunk4_b145 ++ (chunk5_b145 ++ (chunk6_b145 ++ (chunk7_b145 ++ (chunk8_b145 ++ (chunk9_b145 ++ (chunk10_b145)))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid145 : (records 518 input145).all (valid 7) = true := by
  rw [partition_b145]
  simp only [List.all_append, valid0_b145, valid1_b145, valid2_b145, valid3_b145, valid4_b145, valid5_b145, valid6_b145, valid7_b145, valid8_b145, valid9_b145, valid10_b145, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b145 : state10_b145 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered145 :
    accumulate 1324480374 4194304 (records 518 input145) 0 = mask 4194304 := by
  calc
    accumulate 1324480374 4194304 (records 518 input145) 0 = state10_b145 := by
      rw [partition_b145, accumulate_append, edge0_b145, accumulate_append, edge1_b145, accumulate_append, edge2_b145, accumulate_append, edge3_b145, accumulate_append, edge4_b145, accumulate_append, edge5_b145, accumulate_append, edge6_b145, accumulate_append, edge7_b145, accumulate_append, edge8_b145, accumulate_append, edge9_b145, edge10_b145]
    _ = mask 4194304 := lastMask_b145

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage145 (q : ℕ) (lo : 1324480374 ≤ q) (hi : q < 1328674678) :
    Reach weight (range 132) 7 q :=
  certificate 1324480374 4194304 518 input145 witnessValid145 witnessCovered145 q lo hi

private def input146 : ℕ := 0x924c9c89140c1b0844ac5a08b4ac1988752bd989c46b1988254b5908154b5909b4ab1909750ad909152b9889052b588a154ad608b3118889b8a47d0422428a091e4d0087ae7c43993b24ca5d9285ed080047c6005bd30219e98020f0c08f78608abb3124dd98c22ecc3997460ccba31261d18c2ce8c7937460cfb93027dc9803ee4c09e7261ceb931671c98c36e4c79972644c3932061c9942ee4ca1572628f3831e75c18f38e0c91b70654c3832861c18044dcc1a16e6050b730e81b98e3edcc69f6e640f3731a79b9933adcc91d6e654e3732c6db99536dcca1b6e64cdb733065b98444d8c0a26c6290b63227db1903ed8c79f6c64cf3632479b1913cd8c79e6c65ce3632871b19736d8cc1a6c660cb630499a9814cd4c2a56a62123530e91a98648d4c2a46a62d1b53148da98946d4c4236a62d13532085a98f42d4c9206a6450353307da9973ed4cc9d6a61533430899a1894ad0c4256861d2b431491a18848d0c3a46862d1b431e89a18c44d0c921686450b432085a19340d0cc1f68664f3433475a19b38d0c0286660d3b33049d99814eccc027666293333129999874cccc725666292b331c91998d48ccc5a4666351b332289999044ccc7a2666590b33367d999a3ecccc9f6666cf3333479999c3accc02a646094b2300a5918550c8c128646293b23129d91874ec8c3276463933231a99918c4cc8c7256464923232291919048c8c7a4646511b23268d919644c8caa26465113233085919a40c8ce9f64674f3233879918056c4c2aa6260d531302a9898652c4c2a9626114b1312a1898850c4c3a8626313b13169d898a4ec4c8266263d33131c9989934ac4c9256265123132691899148c4cba3626591b132a8d899446c4cba26265913133485899942c4cc216266d03133481899940c4ce9f626095b0302ad818056c0c2aa60611530306a9818254c0c0aa606214b030ea5818652c0c2296060d4b0316a1818850c0c3a8606353b03189d818b4ec0c9266064133031e9981934ac0c9256065523032891819348c0cba3606591b032a8d819446c0cc22606710303368181805cbcc1ad5e6096af302b579805abcc32c5e61562f306b1798258bcc0ac5e6295af312ad798856bcc3ab5e6155af318a9798b54bcc52a5e6394af31aa5798c52bcc5a95e64542f320a1798f50bcc7285e63542f3269d79914ebcc8275e65d32f32c9979954cbcca265e65d2af33291799848bccd235e6651af33889799b44bccd225e67d02f33c81798c5ab8c5ad5c6296ae312b571885ab8c72c5c63562e318b1718b58b8c52c5c6455ae320ad718f56b8c72b5c6355ae326a9719254b8c8aa5c64152e328a5719352b8c9295c6454ae32ea1719650b8caa85c65142e3309d71974eb8cda65c66932e33299719c4ab8cda55c67522e33891719b48b8cea35c67d12e33c89718e58b4c6ac5a63162d324ad699156b4c82b5a63d5ad328a9699354b4c92a5a64552d32ca5699552b4c9a95a65d42d32ca1699550b4cc275a66d32d33a95699c4ab4cda55a67522d33891699e46b4cfa25a67912d326ad619256b0c8ab5865d52c32ca9619554b0ca2a5864d52c32ea5619652b0caa9586514ac330a1619750b0cd27586653ac3309d619d4cb0ce265866d32c33a95619e48b0cea45867d1ac33c8d619f44b0d0215866152b32ea9599852accd285666542b3389d599a4eaccea65667d2ab33c95599f48accf245668112b334a5519952a8ce285466d42a33a9d519c4ea8cfa65467932a3408d51a144a8d02254675429338a1499b50a4cea75267d32933c9949a048a4d0a3526811a934289499f4ea0cf27506852a83409541a148a0d024506851a83429939a04c9cd0a54e6852273448d39a34a98d1254c68d226310f903be40cf902be408f901be404f900be400f9073d41af5063d416f5053d412f5043d40ef5033d40af50a3c426f1093c422f1083c41ef1073c41af10d3b432ed0c3b42eed0b3b42aed0eba438e90dba434e90cba43ee50f39442e11038446dd1137442dd1236446d9113644ed5133544ed11334452cd143344ecd1532452c91432456c51531452c51630456c11530452c1172f45abd162f47ca09cb0172c01cb0770c19c30570c11c30370c09c30c6ec2dbb0a6ec25bb086ec1dbb116cc41b30f6cc39b3176ac59ab156ac51ab1968c61a31b66c699b1d64c71931f62c798b1d62c81831f60c8d7b225ec9173235cc8973255ac916b235ac99632558ca15b2756c995b2854c9d532654ceddd3b97

private def chunk0_b146 : List Record := records 48 0x570c11c30370c09c30c6ec2dbb0a6ec25bb086ec1dbb116cc41b30f6cc39b3176ac59ab156ac51ab1968c61a31b66c699b1d64c71931f62c798b1d62c81831f60c8d7b225ec9173235cc8973255ac916b235ac99632558ca15b2756c995b2854c9d532654ceddd3b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b146 : chunk0_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk0_b146 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b146 : accumulate 1328674678 4194304 chunk0_b146 0 = state0_b146 := by
  decide +kernel

private def chunk1_b146 : List Record := records 48 0x35e21a76865da187685dda1676855da1d74871d21b74869d2197487dca1e72885c2207088dba226e885ba246c88db2226c89daa266a89da226688a59a286689d9a2a648a59228648ad8a2a628a58a2c608ad822a608a5822e5e8b57a2c5e8f94139602e5803960ee183386

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b146 : chunk1_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk1_b146 state0_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b146 : accumulate 1328674678 4194304 chunk1_b146 state0_b146 = state1_b146 := by
  decide +kernel

private def chunk2_b146 : List Record := records 48 0xea75267d32933c9949a048a4d0a3526811a934289499f4ea0cf27506852a83409541a148a0d024506851a83429939a04c9cd0a54e6852273448d39a34a98d1254c68d226310f903be40cf902be408f901be404f900be400f9073d41af5063d416f5053d412f5043d40ef5033d40af50a3c426f1093c422f1083c41ef1073c4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b146 : chunk2_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk2_b146 state1_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b146 : accumulate 1328674678 4194304 chunk2_b146 state1_b146 = state2_b146 := by
  decide +kernel

private def chunk3_b146 : List Record := records 48 0x28a9619354b0cba9586594ac32aa5619452b0cc285865d42c3349d61994eb0cc275867532c33899619b4cb0cea55867922c33a91619f46b0cf235867d12c34085619854accbaa566614ab334a1599950acce27566693ab33a99599f4aaccf255667d22b33c9159a044accd29546654aa338a1519b50a8cea7546713aa33e99519e4ca8d0235468512a34089519d50a4ce285266d4293

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b146 : chunk3_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk3_b146 state2_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b146 : accumulate 1328674678 4194304 chunk3_b146 state2_b146 = state3_b146 := by
  decide +kernel

private def chunk4_b146 : List Record := records 48 0x2aa1719450b8cc275c65d3ae33699719a4cb8cca65c6712ae33695719d48b8ce245c66d22e33a8d719f44b8cf225c63962d31ab1698c58b4c92b5a6455ad320ad698f56b4ca2a5a64d52d324a9699154b4cb295a6554ad326a5699750b4cb285a65542d3309d699b4cb4cea55a6712ad33695699d48b4ce245a6791ad33e89699e44b4c9ab586495ac322ad619754b0cb2a5865552c3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b146 : chunk4_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk4_b146 state3_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b146 : accumulate 1328674678 4194304 chunk4_b146 state3_b146 = state4_b146 := by
  decide +kernel

private def chunk5_b146 : List Record := records 48 0x16a5799150bcc8285e63d42f31ca1798d50bcc9a75e6453af3209d79974cbccb265e65532f3289979974abccca45e66122f3348d799946bcce225e66d12f33489799f40bccf205e6316ae316b5718a5ab8c4ad5c6216ae31cb1718d58b8c62c5c62d62e314b1719156b8c82b5c63d5ae31cad718d56b8c9aa5c64952e322a9719054b8ca295c64d4ae324a5719152b8cba85c65942e3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b146 : chunk5_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk5_b146 state4_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b146 : accumulate 1328674678 4194304 chunk5_b146 state4_b146 = state5_b146 := by
  decide +kernel

private def chunk6_b146 : List Record := records 48 0x2a9818852c0c3a9606194b0308a5818352c0c5a86062143030ea1818d4ec0c6276062d3b03249981904cc0c7a66064d2b032495819548c0ca246064d23032e8d819646c0caa3606511b033089819c40c0cda06060172f306b579825abcc0ad5e6016af30cb1798558bcc1ac5e60962f302b1798a56bcc4ab5e6215af30ead798556bcc62a5e62d52f314a9798e52bcc6a95e6314af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b146 : chunk6_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk6_b146 state5_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b146 : accumulate 1328674678 4194304 chunk6_b146 state5_b146 = state6_b146 := by
  decide +kernel

private def chunk7_b146 : List Record := records 48 0x2a89919444c8cc216466903233a7d919d3cc8ce1e646015b130aa9898354c4c0aa626194b130aa5898452c4c4a86262143130ea1898c4ec4c5a7626293b132099898f4cc4c7266264d2b132495899448c4c9a46264523132e8d899646c4caa3626511b132e89899644c4cd21626650b133085899b40c4cd206266503133a7d898256c0c0ab606015b030aa9818454c0c1aa606095303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b146 : chunk7_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk7_b146 state6_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b146 : accumulate 1328674678 4194304 chunk7_b146 state6_b146 = state7_b146 := by
  decide +kernel

private def chunk8_b146 : List Record := records 48 0x307da1993cd0cd1d6866ce34300a199834eccc127666053b33009d998a4cccc4a66661d33331c95998a4accc7246663523331691998d46ccc8a26664113331e89999642cccd9f66668fb33327d999b3ccccd1e66670eb3300a9918252c8c02964615432304a1918a4ec8c4a76461d3b230c9d918e4cc8c6a66463133231c95919248c8c8a46464123231e91919446c8c9a3646591323

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b146 : chunk8_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk8_b146 state7_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b146 : accumulate 1328674678 4194304 chunk8_b146 state7_b146 = state8_b146 := by
  decide +kernel

private def chunk9_b146 : List Record := records 48 0x289b18a42d8c89f6c640fb631e7db1933cd8c91e6c644f3631e79b19738d8ca1c6c65cdb633069b19832d8c1266a60533530a95a98848d4c3a46a61923530a91a98b46d4c5236a6251b53108da98b44d4c8216a63d0b532481a99140d4cc1f6a65cfb533275a9854cd0c226686252b431095a1874ad0c5246862123430e91a18b46d0c7a26863113432485a19142d0c8216864d0343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b146 : chunk9_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk9_b146 state8_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b146 : accumulate 1328674678 4194304 chunk9_b146 state8_b146 = state9_b146 := by
  decide +kernel

private def chunk10_b146 : List Record := records 48 0x11f18016f4c0867a60083c3023de1822aecc493766308bb30e65d18332e8c49874630b3a31e4dd1833ee4c09f72600fb930279c9873ae4c59c72630db931e65c99130e4c81872650bb932855c98a3ce0c79d7063ce383246dc19530e0ca187060113730685b98142dcc3a06e638fb731a7db9903cdcc69e6e64ceb732475b99538dccb1b6e654db73286db99336dccc196e6111363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b146 : chunk10_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk10_b146 state9_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b146 : accumulate 1328674678 4194304 chunk10_b146 state9_b146 = state10_b146 := by
  decide +kernel

private def chunk11_b146 : List Record := records 22 0x24932722450306c2112b16822d2b06621d4af662711ac6620952d6420552d6426d2ac6425d42b642454ae622414ad6228552b5822cc462226e291f410890a28247934021eb9f10e64ec9329764a17b42

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b146 : chunk11_b146.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b146 : ℕ := eval% accumulate 1328674678 4194304 chunk11_b146 state10_b146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b146 : accumulate 1328674678 4194304 chunk11_b146 state10_b146 = state11_b146 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b146 :
    records 550 input146 = chunk0_b146 ++ (chunk1_b146 ++ (chunk2_b146 ++ (chunk3_b146 ++ (chunk4_b146 ++ (chunk5_b146 ++ (chunk6_b146 ++ (chunk7_b146 ++ (chunk8_b146 ++ (chunk9_b146 ++ (chunk10_b146 ++ (chunk11_b146))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid146 : (records 550 input146).all (valid 7) = true := by
  rw [partition_b146]
  simp only [List.all_append, valid0_b146, valid1_b146, valid2_b146, valid3_b146, valid4_b146, valid5_b146, valid6_b146, valid7_b146, valid8_b146, valid9_b146, valid10_b146, valid11_b146, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b146 : state11_b146 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered146 :
    accumulate 1328674678 4194304 (records 550 input146) 0 = mask 4194304 := by
  calc
    accumulate 1328674678 4194304 (records 550 input146) 0 = state11_b146 := by
      rw [partition_b146, accumulate_append, edge0_b146, accumulate_append, edge1_b146, accumulate_append, edge2_b146, accumulate_append, edge3_b146, accumulate_append, edge4_b146, accumulate_append, edge5_b146, accumulate_append, edge6_b146, accumulate_append, edge7_b146, accumulate_append, edge8_b146, accumulate_append, edge9_b146, accumulate_append, edge10_b146, edge11_b146]
    _ = mask 4194304 := lastMask_b146

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage146 (q : ℕ) (lo : 1328674678 ≤ q) (hi : q < 1332868982) :
    Reach weight (range 132) 7 q :=
  certificate 1328674678 4194304 550 input146 witnessValid146 witnessCovered146 q lo hi

private def input147 : ℕ := 0x49d5ce4479768d8429b66d8491f62d050a750d0502750cc4ba162c84f2284439541224b5f9115afc8d2a7e45563e21ad5c92656e490b17049173820625e98026f0c18f7861c6bc30c35e18130ecc3157663093b31249d98d1eecc11b74604dba30269d18932e8c3197463c93a30679c9863ae4c61c72628db932065c98f32e4c6997263cc3932855c98340e0c02070630f3832075c18f3ae0c69d70648e3832071c19434e0c99a70650c3830089b98442dcc4a06e62103730e81b99638dcc99c6e658d3732e65b98644d8c2a26c61113630689b18144d8c0226c64cfb63247db1903ed8c79f6c64cf3632a75b19638d8ca9c6c660db632e6db19934d8c2a66a6212b530c95a9854ad4c2256a62523531091a98946d4c6a26a6490b532481a9983ed4cc9d6a61933431495a1894ad0c424686351b431e89a18e44d0c8a16865503432881a1993ed0cc1f68664f3433675a19a3ad0cd9c686193b330a9d99844eccc1a7666093b33029d99804eccc6266662d33331c95998b4accc6a46663d1b332689999244ccc8a2666590b332e81999b3ecccd1f6666cf33308a5918352c8c129646014b230aa1918350c8c527646213b230e9d91864ec8c7a6646393323189991924ac8c8256464d23232491919148c8c7a4646511b23268d919744c8cb226465513232889919940c8ce9f64670fb2300ad898554c4c1aa62605531300a9898652c4c129626054b1314a1898850c4c328626353b13189d898b4ec4c527626493313229989904cc4c7a6626492b132295899448c4c9a46265d1b132c8d899546c4ca236266113133485899c40c4cd20626095b0302ad818056c0c42a6061d53030aa9818454c0c1aa60609530302a9818852c0c329606154b0318a1818a50c0c4a8606214303189d81934cc0c926606453303209981944ac0c9a56065523032891819746c0caa36066113033685819a42c0cca16066d03033c7d81815cbcc02e5e6116af306b579825abcc0ad5e6016af30eb1798658bcc2ac5e61162f306b1798258bcc0ac5e62d5af314ad798956bcc42b5e61d5af30cad798e54bcc6aa5e63152f316a9798a54bcc7295e6314af324a1799150bcc8285e63d42f31ca179934ebcc9275e6453af32e9979964cbccaa65e66522f33091799a46bccca35e66d12f33e81799e40bcc62d5c62d6ae314b571895ab8c72c5c63562e316b1719156b8c82b5c63d5ae31cad718d56b8c9aa5c64952e328a5719352b8c9295c65d42e328a1719b4cb8cd265c66532e33a95719c4ab8cda55c67522e33891719b48b8cea35c67d12e33c89718f58b4c6ac5a63162d324ad699156b4c82b5a63d5ad328a9699354b4c92a5a6594ad32aa5699452b4c9a95a65d42d32ca1699550b4cca75a6613ad33899699b4cb4cd265a6752ad33895699d48b4ce245a67d1ad33c8d699f44b4cf225a6810ad328ad619356b0c92b586455ac32ea9619654b0caaa5865152c32ea5619652b0caa95866142c3349d61994eb0cea65867132c33699619d4ab0cf245867d1ac34085619854accbaa566614ab334a1599950acce275666d3ab33c99599d4caccfa5566792ab33e91599e48acd022566694aa332a5519c50a8cda8546753aa33e99519e4ca8d0a3546811aa34289519d50a4ce285266d42933a9d499f4ca4cf26526812a93409149a146a4d0235268512933e9d419e4ea0d026506852a83409541a148a0d024506851a83429939a04c9cd0a54e6892273448d39a34a98d1254c68d226312f9043e40ef9033e40af9023e406f9013e402f9003e41cf506bd418f505bd414f504bd410f503bd40cf50a3c426f1093c422f1083c41ef1073c434ed0cbb430ed0bbb42ced0eba438e90dba434e90fb943ce510b8440e111b7444dd10b744ad91236446d9113644ed5133544ed11334452cd143344ecd15b2454c914b2450c915b1454c514b1458c115b0454c1172f45abd162f47ca09cb0172c01cb0870c1dc30670c15c30470c0dc30d6ec31bb0b6ec29bb096ec49b3116cc41b30f6cc5dab166ac55ab1968c61a31b66c699b1d64c71931f62c798b2060c7d83235ec897b245cc8d73225cc956b245ac9d632658c95632856c9d5b2656ca1532754ceddd3b97

private def chunk0_b147 : List Record := records 48 0x172c01cb0870c1dc30670c15c30470c0dc30d6ec31bb0b6ec29bb096ec49b3116cc41b30f6cc5dab166ac55ab1968c61a31b66c699b1d64c71931f62c798b2060c7d83235ec897b245cc8d73225cc956b245ac9d632658c95632856c9d5b2656ca1532754ceddd3b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b147 : chunk0_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk0_b147 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b147 : accumulate 1332868982 4194304 chunk0_b147 0 = state0_b147 := by
  decide +kernel

private def chunk1_b147 : List Record := records 48 0x4de21278845e2107883de20e78869da1976861da1776859da1d74871d21b74869d21f72879ca2170881c2236e889ba216e895b2246c88db2226c89daa266a89da226688a59a286689d9a2b648a99229648a1922b628a98a29628b1822b608a9822e5e8b57a2c5e8f941396

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b147 : chunk1_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk1_b147 state0_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b147 : accumulate 1332868982 4194304 chunk1_b147 state0_b147 = state1_b147 := by
  decide +kernel

private def chunk2_b147 : List Record := records 48 0x4289519d50a4ce285266d42933a9d499f4ca4cf26526812a93409149a146a4d0235268512933e9d419e4ea0d026506852a83409541a148a0d024506851a83429939a04c9cd0a54e6892273448d39a34a98d1254c68d226312f9043e40ef9033e40af9023e406f9013e402f9003e41cf506bd418f505bd414f504bd410f503bd40cf50a3c4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b147 : chunk2_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk2_b147 state1_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b147 : accumulate 1332868982 4194304 chunk2_b147 state1_b147 = state2_b147 := by
  decide +kernel

private def chunk3_b147 : List Record := records 48 0x3c8d699f44b4cf225a6810ad328ad619356b0c92b586455ac32ea9619654b0caaa5865152c32ea5619652b0caa95866142c3349d61994eb0cea65867132c33699619d4ab0cf245867d1ac34085619854accbaa566614ab334a1599950acce275666d3ab33c99599d4caccfa5566792ab33e91599e48acd022566694aa332a5519c50a8cda8546753aa33e99519e4ca8d0a3546811aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b147 : chunk3_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk3_b147 state2_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b147 : accumulate 1332868982 4194304 chunk3_b147 state2_b147 = state3_b147 := by
  decide +kernel

private def chunk4_b147 : List Record := records 48 0x1cad718d56b8c9aa5c64952e328a5719352b8c9295c65d42e328a1719b4cb8cd265c66532e33a95719c4ab8cda55c67522e33891719b48b8cea35c67d12e33c89718f58b4c6ac5a63162d324ad699156b4c82b5a63d5ad328a9699354b4c92a5a6594ad32aa5699452b4c9a95a65d42d32ca1699550b4cca75a6613ad33899699b4cb4cd265a6752ad33895699d48b4ce245a67d1ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b147 : chunk4_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk4_b147 state3_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b147 : accumulate 1332868982 4194304 chunk4_b147 state3_b147 = state4_b147 := by
  decide +kernel

private def chunk5_b147 : List Record := records 48 0xeb1798658bcc2ac5e61162f306b1798258bcc0ac5e62d5af314ad798956bcc42b5e61d5af30cad798e54bcc6aa5e63152f316a9798a54bcc7295e6314af324a1799150bcc8285e63d42f31ca179934ebcc9275e6453af32e9979964cbccaa65e66522f33091799a46bccca35e66d12f33e81799e40bcc62d5c62d6ae314b571895ab8c72c5c63562e316b1719156b8c82b5c63d5ae3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b147 : chunk5_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk5_b147 state4_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b147 : accumulate 1332868982 4194304 chunk5_b147 state4_b147 = state5_b147 := by
  decide +kernel

private def chunk6_b147 : List Record := records 48 0x2c8d899546c4ca236266113133485899c40c4cd20626095b0302ad818056c0c42a6061d53030aa9818454c0c1aa60609530302a9818852c0c329606154b0318a1818a50c0c4a8606214303189d81934cc0c926606453303209981944ac0c9a56065523032891819746c0caa36066113033685819a42c0cca16066d03033c7d81815cbcc02e5e6116af306b579825abcc0ad5e6016af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b147 : chunk6_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk6_b147 state5_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b147 : accumulate 1332868982 4194304 chunk6_b147 state5_b147 = state6_b147 := by
  decide +kernel

private def chunk7_b147 : List Record := records 48 0xaa1918350c8c527646213b230e9d91864ec8c7a6646393323189991924ac8c8256464d23232491919148c8c7a4646511b23268d919744c8cb226465513232889919940c8ce9f64670fb2300ad898554c4c1aa62605531300a9898652c4c129626054b1314a1898850c4c328626353b13189d898b4ec4c527626493313229989904cc4c7a6626492b132295899448c4c9a46265d1b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b147 : chunk7_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk7_b147 state6_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b147 : accumulate 1332868982 4194304 chunk7_b147 state6_b147 = state7_b147 := by
  decide +kernel

private def chunk8_b147 : List Record := records 48 0x1091a98946d4c6a26a6490b532481a9983ed4cc9d6a61933431495a1894ad0c424686351b431e89a18e44d0c8a16865503432881a1993ed0cc1f68664f3433675a19a3ad0cd9c686193b330a9d99844eccc1a7666093b33029d99804eccc6266662d33331c95998b4accc6a46663d1b332689999244ccc8a2666590b332e81999b3ecccd1f6666cf33308a5918352c8c129646014b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b147 : chunk8_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk8_b147 state7_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b147 : accumulate 1332868982 4194304 chunk8_b147 state7_b147 = state8_b147 := by
  decide +kernel

private def chunk9_b147 : List Record := records 48 0x2065c98f32e4c6997263cc3932855c98340e0c02070630f3832075c18f3ae0c69d70648e3832071c19434e0c99a70650c3830089b98442dcc4a06e62103730e81b99638dcc99c6e658d3732e65b98644d8c2a26c61113630689b18144d8c0226c64cfb63247db1903ed8c79f6c64cf3632a75b19638d8ca9c6c660db632e6db19934d8c2a66a6212b530c95a9854ad4c2256a6252353

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b147 : chunk9_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk9_b147 state8_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b147 : accumulate 1332868982 4194304 chunk9_b147 state8_b147 = state9_b147 := by
  decide +kernel

private def chunk10_b147 : List Record := records 37 0x49d5ce4479768d8429b66d8491f62d050a750d0502750cc4ba162c84f2284439541224b5f9115afc8d2a7e45563e21ad5c92656e490b17049173820625e98026f0c18f7861c6bc30c35e18130ecc3157663093b31249d98d1eecc11b74604dba30269d18932e8c3197463c93a30679c9863ae4c61c72628db93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b147 : chunk10_b147.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b147 : ℕ := eval% accumulate 1332868982 4194304 chunk10_b147 state9_b147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b147 : accumulate 1332868982 4194304 chunk10_b147 state9_b147 = state10_b147 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b147 :
    records 517 input147 = chunk0_b147 ++ (chunk1_b147 ++ (chunk2_b147 ++ (chunk3_b147 ++ (chunk4_b147 ++ (chunk5_b147 ++ (chunk6_b147 ++ (chunk7_b147 ++ (chunk8_b147 ++ (chunk9_b147 ++ (chunk10_b147)))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid147 : (records 517 input147).all (valid 7) = true := by
  rw [partition_b147]
  simp only [List.all_append, valid0_b147, valid1_b147, valid2_b147, valid3_b147, valid4_b147, valid5_b147, valid6_b147, valid7_b147, valid8_b147, valid9_b147, valid10_b147, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b147 : state10_b147 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered147 :
    accumulate 1332868982 4194304 (records 517 input147) 0 = mask 4194304 := by
  calc
    accumulate 1332868982 4194304 (records 517 input147) 0 = state10_b147 := by
      rw [partition_b147, accumulate_append, edge0_b147, accumulate_append, edge1_b147, accumulate_append, edge2_b147, accumulate_append, edge3_b147, accumulate_append, edge4_b147, accumulate_append, edge5_b147, accumulate_append, edge6_b147, accumulate_append, edge7_b147, accumulate_append, edge8_b147, accumulate_append, edge9_b147, edge10_b147]
    _ = mask 4194304 := lastMask_b147

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage147 (q : ℕ) (lo : 1332868982 ≤ q) (hi : q < 1337063286) :
    Reach weight (range 132) 7 q :=
  certificate 1332868982 4194304 517 input147 witnessValid147 witnessCovered147 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1316091766≤q) (hi : q<1337063286) :
    Reach weight (range 132) 7 q := by
  by_cases t143 : q<1320286070
  · exact coverage143 q (by omega) t143
  by_cases t144 : q<1324480374
  · exact coverage144 q (by omega) t144
  by_cases t145 : q<1328674678
  · exact coverage145 q (by omega) t145
  by_cases t146 : q<1332868982
  · exact coverage146 q (by omega) t146
  exact coverage147 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
