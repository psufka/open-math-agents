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

private def caps8 : List (List (Option ℕ)) := [[none,(some 127914869),none,none,none,none,none],[none,(some 127911983),(some 127914930),none,none,none,none],[none,(some 127908254),(some 127912102),(some 127915049),none,none,none],[none,(some 127900793),(some 127908602),(some 127912450),(some 127915397),none,none],[none,(some 127889562),(some 127901336),(some 127909145),(some 127912993),(some 127915940),none],[none,(some 127876483),(some 127890728),(some 127902502),(some 127910311),(some 127914159),(some 127917106)],[none,(some 127859098),(some 127879430),(some 127893675),(some 127905449),(some 127913258),(some 127917106)],[none,(some 127830069),(some 127862946),(some 127883278),(some 127897523),(some 127909297),(some 127917106)]]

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

private def caps16 : List (List (Option ℕ)) := [[none,(some 127787389),(some 127837878),(some 127870755),(some 127891087),(some 127905332),(some 127917106)],[none,(some 127741472),(some 127799163),(some 127849652),(some 127882529),(some 127902861),(some 127917106)],[none,(some 127671754),(some 127755717),(some 127813408),(some 127863897),(some 127896774),(some 127917106)],[none,(some 127586204),(some 127692086),(some 127776049),(some 127833740),(some 127884229),(some 127917106)],[none,(some 127500755),(some 127619081),(some 127724963),(some 127808926),(some 127866617),(some 127917106)],[none,(some 127388952),(some 127551244),(some 127669570),(some 127775452),(some 127859415),(some 127917106)],[none,(some 127248900),(some 127446643),(some 127608935),(some 127727261),(some 127833143),(some 127917106)],[none,(some 127071437),(some 127332863),(some 127530606),(some 127692898),(some 127811224),(some 127917106)]]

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

private def caps24 : List (List (Option ℕ)) := [[none,(some 126808447),(some 127177319),(some 127438745),(some 127636488),(some 127798780),(some 127917106)],[none,(some 126493188),(some 126926773),(some 127295645),(some 127557071),(some 127754814),(some 127917106)],[none,(some 126186518),(some 126655480),(some 127089065),(some 127457937),(some 127719363),(some 127917106)],[none,(some 125838096),(some 126384261),(some 126853223),(some 127286808),(some 127655680),(some 127917106)],[none,(some 125511363),(some 126099522),(some 126645687),(some 127114649),(some 127548234),(some 127917106)],[none,(some 125200871),(some 125880235),(some 126468394),(some 127014559),(some 127483521),(some 127917106)],[none,(some 124550520),(some 125634456),(some 126313820),(some 126901979),(some 127448144),(some 127917106)],[none,(some 123792399),(some 125019482),(some 126103418),(some 126782782),(some 127370941),(some 127917106)]]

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

private def caps32 : List (List (Option ℕ)) := [[none,(some 122870750),(some 124338564),(some 125565647),(some 126649583),(some 127328947),(some 127917106)],[none,(some 121903488),(some 123458909),(some 124926723),(some 126153806),(some 127237742),(some 127917106)],[none,(some 120529167),(some 122582852),(some 124138273),(some 125606087),(some 126833170),(some 127917106)],[none,(some 119446913),(some 121613103),(some 123666788),(some 125222209),(some 126690023),(some 127917106)],[none,(some 118142441),(some 120673996),(some 122840186),(some 124893871),(some 126449292),(some 127917106)],[none,(some 116668956),(some 119610255),(some 122141810),(some 124308000),(some 126361685),(some 127917106)],[none,(some 114983559),(some 118224377),(some 121165676),(some 123697231),(some 125863421),(some 127917106)],[none,(some 113304973),(some 117037244),(some 120278062),(some 123219361),(some 125750916),(some 127917106)]]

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

private def caps40 : List (List (Option ℕ)) := [[none,(some 111193556),(some 115471163),(some 119203434),(some 122444252),(some 125385551),(some 127917106)],[none,(some 109253098),(some 113725111),(some 118002718),(some 121734989),(some 124975807),(some 127917106)],[none,(some 106649133),(some 112194397),(some 116666410),(some 120944017),(some 124676288),(some 127917106)],[none,(some 104108751),(some 109889951),(some 115435215),(some 119907228),(some 124184835),(some 127917106)],[none,(some 101565445),(some 107841022),(some 113622222),(some 119167486),(some 123639499),(some 127917106)],[none,(some 99308722),(some 105843052),(some 112118629),(some 117899829),(some 123445093),(some 127917106)],[none,(some 95521904),(some 103780735),(some 110315065),(some 116590642),(some 122371842),(some 127917106)],[none,(some 90763112),(some 101067168),(some 109325999),(some 115860329),(some 122135906),(some 127917106)]]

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

private def caps48 : List (List (Option ℕ)) := [[none,(some 85480821),(some 96544312),(some 106848368),(some 115107199),(some 121641529),(some 127917106)],[none,(some 80297821),(some 91756398),(some 102819889),(some 113123945),(some 121382776),(some 127917106)],[none,(some 74551753),(some 86832151),(some 98290728),(some 109354219),(some 119658275),(some 127917106)],[none,(some 69215548),(some 82810584),(some 95090982),(some 106549559),(some 117613050),(some 127917106)],[none,(some 65463760),(some 79519604),(some 93114640),(some 105395038),(some 116853615),(some 127917106)],[none,(some 59989226),(some 76527251),(some 90583095),(some 104178131),(some 116458529),(some 127917106)],[none,(some 53270843),(some 71447803),(some 87985828),(some 102041672),(some 115636708),(some 127917106)],[none,(some 45616447),(some 65551241),(some 83728201),(some 100266226),(some 114322070),(some 127917106)]]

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

private def caps54 : List (List (Option ℕ)) := [[none,(some 37394340),(some 59211483),(some 79146277),(some 97323237),(some 113861262),(some 127917106)],[none,(some 28976932),(some 51450184),(some 73267327),(some 93202121),(some 111379081),(some 127917106)],[none,(some 20984376),(some 45514957),(some 67988209),(some 89805352),(some 109740146),(some 127917106)],[none,(some 13182838),(some 39161336),(some 63691917),(some 86165169),(some 107982312),(some 127917106)],[none,(some 6391599),(some 33117632),(some 59096130),(some 83626711),(some 106099963),(some 127917106)],[none,none,(some 28208742),(some 54934775),(some 80913273),(some 105443854),(some 127917106)]]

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

private def caps56 : List (List (Option ℕ)) := [[none,none,(some 19973449),(some 50681994),(some 77408027),(some 103386525),(some 127917106)],[none,none,(some 10220493),(some 44504030),(some 75212575),(some 101938608),(some 127917106)]]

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

private def caps64 : List (List (Option ℕ)) := [[none,none,none,(some 36198991),(some 70482528),(some 101191073),(some 127917106)],[none,none,none,(some 25913049),(some 62925024),(some 97208561),(some 127917106)],[none,none,none,(some 17642628),(some 56621594),(some 93633569),(some 127917106)],[none,none,none,(some 14663249),(some 54654603),(some 93633569),(some 127917106)],[none,none,none,(some 11567052),(some 53642215),(some 93633569),(some 127917106)],[none,none,none,(some 1543353),(some 51558406),(some 93633569),(some 127917106)],[none,none,none,none,(some 43618516),(some 93633569),(some 127917106)],[none,none,none,none,(some 31877141),(some 93633569),(some 127917106)]]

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

private def caps70 : List (List (Option ℕ)) := [[none,none,none,none,(some 1498590),(some 63313105),(some 123722802)],[none,none,none,none,none,(some 61908287),(some 123722802)],[none,none,none,none,none,(some 59025290),(some 123722802)],[none,none,none,none,none,(some 54513168),(some 123722802)],[none,none,none,none,none,(some 48134774),(some 123722802)],[none,none,none,none,none,(some 41175428),(some 123722802)]]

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
private def input152 : ℕ := 0xb9d5adc489c64d84b1f60d8462362d04c2758d050a256d047285ecc47a85ccc4c2954cc452562c84aab58c051a656c0461a8c44cb4621ca219114f0c832a8443d83e226bdf10f64ec8db0764ad6b3256b9910308f8c08c7a60c5bd30e29e98326f0c3117861883c3123de1881af0c38d78610c3b3105dd9872eecc614766408bb30675d18138e8c41b74628d3a31c61d18a30e8c69774638b3a30a7dc98a3ae4c61c72638db931a6dc99134e4c81a7264ccb932265c99330e4ca17726090b830085c18840e0c3207060d03831c7dc18c3ee0ca9b70658cb83028db98046dcc1a26e60113731485b98942dcc4216e61d0b732479b9903cdccb1d6e658e3732a71b99736dccc9a6e660d3733065b98348d8c2a36c60d1b63028db18d40d8c6206c654fb63287db1933ed8c91f6c660eb632e75b19838d8cc9b6c664d363049da9814ed4c6256a6292b531295a98c48d4c5a46a62923531291a98f46d4c7236a6351b53188da99242d4cba06a65903533479a98050d0c2276862933431299a1884cd0c3a66861933431895a18b4ad0c5256863123432489a19144d0c7a2686590b432c81a19540d0cd1f68664fb433679a1993cd0ce1d686094b3300a5998550ccc2286660d433304a1998150ccc527666213b330e9d998d4cccc5a6666452b332095998f4accc725666352b332491999148ccc7a46664d1b33248d999146cccb226665513332889999940ccce9f66670fb33367d999d3cccce1e666055b2300ad918654c8c2aa64609532302a9918054c8c3a9646194b230aa5918452c8c1a96462d432314a1918950c8c428646393b231a9d918c4ec8c5a7646293b23249991904cc8c9256465523232891919348c8caa3646511b233089919a42c8ce206466d03233481919e3ec8c02c626155b1308ad898356c4c12b626055b1300ad898854c4c3aa6261953130aa9898a52c4c4a9626214b130ea5898652c4c6a8626294313209d898f4ec4c727626513313269989924cc4cba5626592b132a95899748c4cb246265523132891899746c4cd226266113133a81899b40c4cf1f6260d630304b1818158c0c02c6061d5b030cad818456c0c1ab606095b0302ad818b54c0c52a60625530310a9818754c0c6296062d4b0314a5818952c0c429606394303229d81904ec0c7a7606393b032a9981944cc0c9a66065d2b032c9581954ac0ca256065d23032a91819846c0cd226066513033a85819c42c0cda1606750303388181865cbcc2ae5e61172f304b979815cbcc42d5e61d6af30ab579845abcc1ad5e62962f312b1798858bcc3ac5e61962f31aad798c56bcc5ab5e6295af320a9798f54bcc72a5e63552f322a5799052bcc7295e65142f326a1799250bcc8a85e65d3af32c9d79954ebcca275e66532f33099799a4abccca55e66d22f33491799948bcce235e66d1af33a89799e42bccfa05e6396ae31ab5719158b8c82c5c63d62e31cb1718d58b8c9ab5c6495ae322ad719754b8cb2a5c65552e328a9719752b8cb295c6554ae328a5719850b8cd275c6653ae33a99719c4cb8cda65c6752ae33c91719d48b8cfa35c6791ae34085719258b4c8ac5a64162d31eb1699456b4c9ab5a6495ad32ea9699654b4caaa5a65152d32ea5699652b4caa95a66542d330a1699b4eb4cd275a6653ad33a99699c4cb4cf255a67d22d33c91699f46b4cf235a6810ad32ead619656b0caab586515ac330a9619754b0cc295866942c332a1619c4eb0cda75867932c33a99619f4ab0cf255867d22c33c9161a044b0cd2a5666552b330a9599a52accca95667142b336a1599d4eacce275667d32b33c9959a146acd0235668512b338a5519b52a8cea85467d3aa33c9d51a04aa8d0a45468122a3428d519d50a4cfa7526793a93409949a14aa4d025526852293409149a246a4d0a3526853283409941a14aa0d124506891a83449939a14c9cd1a54e6892a73469139a2489cd2254c631f20b7c829f2097c821f2077c819f2057c811f2037c809f2117a841ea0f7a839ea0d7a831ea0b7a829ea1778859e21578851e21378849e21178871da1b76869da1976861da1f74879d21d74871d21b74881ca2270885c2256e891ba236e889ba266c895b2246c88db2286a89daa286889da22a668a59a28668b1922b648a99229648b58a2c628ad8a2e608b5822c608ad822e5e8b57a0174c01d30572c11cb0372c09cb0172c01cb0b70c29c30970c21c30770c19c3106ec3dbb0e6ec35bb0c6ec2dbb146cc4db3126cc5dab166ac65a31c66c6d9b1f64c79931d64c818b1f62c8583245ec8d7b255cc9173235cc996b255aca1632758c99632856ceddd3b97

private def chunk0_b152 : List Record := records 48 0x174c01d30572c11cb0372c09cb0172c01cb0b70c29c30970c21c30770c19c3106ec3dbb0e6ec35bb0c6ec2dbb146cc4db3126cc5dab166ac65a31c66c6d9b1f64c79931d64c818b1f62c8583245ec8d7b255cc9173235cc996b255aca1632758c99632856ceddd3b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b152 : chunk0_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk0_b152 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b152 : accumulate 1353840502 4194304 chunk0_b152 0 = state0_b152 := by
  decide +kernel

private def chunk1_b152 : List Record := records 48 0x2ef10b3c42af10a3c426f1093c422f10e3b436ed0d3b432ed0c3b43ee90f3a43ae90e3a436e91039444e110b844add1237446dd113744cd912b6448d911b6450d513b5450d113b4454cd14b3450cd1632456c91532452c916b1458c515b145cc116b0458c115b045cbd16af4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b152 : chunk1_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk1_b152 state0_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b152 : accumulate 1353840502 4194304 chunk1_b152 state0_b152 = state1_b152 := by
  decide +kernel

private def chunk2_b152 : List Record := records 48 0x1d50a8cfa7546793aa3409551a148a8d024546851aa33aa1499f4ea4cf27526813293429549a04aa4d0a4526812293448d49a146a4d0a6506813283429541a248a0d123506893273429939a34a9cd1254e68d2273449139a44a98c63e416f9053e412f9043e40ef9033e40af9023e406f9013e422f5083d41ef5073d41af5063d416f5053d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b152 : chunk2_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk2_b152 state1_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b152 : accumulate 1353840502 4194304 chunk2_b152 state1_b152 = state2_b152 := by
  decide +kernel

private def chunk3_b152 : List Record := records 48 0x2aa5699950b4cc285a66d3ad3349d69994eb4cea65a67132d33c95699f48b4cf245a67d1ad33c8d69a042b4cbab586595ac32aad619456b0cc2a5865d52c330a5619a50b0cca8586713ac3369d619e4cb0cea65867d2ac33c95619f48b0cf245868112c334a9599954accc2a566694ab332a5599c50accda8566753ab3389d599f4caccf26566851ab3408d59a144acce295466d4aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b152 : chunk3_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk3_b152 state2_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b152 : accumulate 1353840502 4194304 chunk3_b152 state2_b152 = state3_b152 := by
  decide +kernel

private def chunk4_b152 : List Record := records 48 0x388d799b46bccea25e6790af33e81798e5ab8c6ad5c64562e320b1718f58b8c72c5c63562e326ad719256b8c8ab5c65d52e32ca9719554b8ca2a5c65d4ae32ca5719552b8ca295c66142e3349d71994eb8cea65c67132e33699719d4ab8cf245c67522e33e8d719e46b8d0215c64962d322b1699058b4c7ac5a6515ad326ad699256b4cbaa5a65952d32aa9699454b4cba95a6594ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b152 : chunk4_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk4_b152 state3_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b152 : accumulate 1353840502 4194304 chunk4_b152 state3_b152 = state4_b152 := by
  decide +kernel

private def chunk5_b152 : List Record := records 48 0x3489819944c0cea1606710b033685819d40c0ce206061972f30ab979845cbcc12e5e60572f310b579875abcc2ad5e6116af306b5798a58bcc4ac5e62162f30eb1798658bcc6ab5e6315af316ad798a56bcc82a5e63d52f31ca9798d54bcc8a95e6414af31ca5799450bcc9a85e64942f322a179974ebccb275e6553af3289d79994cbccc265e6692af33295799b48bccd245e66522f3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b152 : chunk5_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk5_b152 state4_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b152 : accumulate 1353840502 4194304 chunk5_b152 state4_b152 = state5_b152 := by
  decide +kernel

private def chunk6_b152 : List Record := records 48 0x2e9589964ac4caa56265d23132c91899548c4ca246265d1b133489899844c4cea06266d03133c7d898358c0c12c60605630300b1818756c0c32b606115b0306ad818256c0c0ab6062d530314a9818954c0c42a6061d530318a5818b52c0c529606254b0310a5818e50c0c8a7606413b031e9d818e4ec0caa6606513303269981974ac0cb25606552b032895819748c0caa4606611b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b152 : chunk6_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk6_b152 state5_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b152 : accumulate 1353840502 4194304 chunk6_b152 state5_b152 = state6_b152 := by
  decide +kernel

private def chunk7_b152 : List Record := records 48 0x6a5918b50c8c52864625432310a1918e4ec8c6a7646313b23169d918a4ec8c9266464133232495919548c8ca246464d23232a8d919446c8cc22646690b233881919b40c8cd2064678fb2300b1898556c4c22b6260d5b1304ad898156c4c02b6262153130ea9898654c4c2aa626294b1312a5898852c4c3a9626194b131aa1898a50c4c8276263d3b131c9d89944cc4c9a6626493313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b152 : chunk7_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk7_b152 state6_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b152 : accumulate 1353840502 4194304 chunk7_b152 state6_b152 = state7_b152 := by
  decide +kernel

private def chunk8_b152 : List Record := records 48 0x347da1993ed0cd9e68664f3433875a18252ccc02966615433308a1998350ccc128666054333149d99884eccc3a7666353333169999914accc8256663d2b331c95998d4accc9246664523331e91999346ccc923666451b332c89999544ccca226666503333a7d999c3ecccd9f66674f3333879998156c8c02b6461953230aa9918254c8c0aa6460153230ea5918652c8c2a9646114b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b152 : chunk8_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk8_b152 state7_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b152 : accumulate 1353840502 4194304 chunk8_b152 state7_b152 = state8_b152 := by
  decide +kernel

private def chunk9_b152 : List Record := records 48 0xa8db18346d8c0a36c63503631881b1953ed8ca1f6c64cfb63247db1983ad8cb9d6c660e363326db19934d8c1276a6053b531895a98a4ad4c4a56a63123531691a98a48d4c4a46a63d1b531c8da98d46d4c6236a6490b532e81a99640d4cd1e6a6014343089da18a4cd0c4a66862133430e99a1864cd0c6256862d2b431495a18c48d0c9226864513431e89a19642d0cb20686550343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b152 : chunk9_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk9_b152 state8_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b152 : accumulate 1353840502 4194304 chunk9_b152 state8_b152 = state9_b152 := by
  decide +kernel

private def chunk10_b152 : List Record := records 48 0x1851d99022ecc19d74604e3a3106dd18a34e8c71874628c3a31a5dd18e2ce8c29f72628eb931871c98e36e4c69b72644d3932069c99332e4c8997264cc393285dc98242e0c0217062103830c81c18340e0c71f70630fb832a6dc19632e0c0a36e6011b730689b98044dcc5216e6250b731085b98742dcc91e6e640f3732c75b99638dcca9c6e65cdb733269b99834dccc196e60d2363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b152 : chunk10_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk10_b152 state9_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b152 : accumulate 1353840502 4194304 chunk10_b152 state9_b152 = state10_b152 := by
  decide +kernel

private def chunk11_b152 : List Record := records 36 0x2e756b71227193612c7d8361188d8b41309d634142895b411ca17b311ea1733130a5533114958b212aad630146995b01186a31132d188728864453c320caa110f60f889af7c43d93b236c1d92b5acc95ae6440c23e30231e98316f4c38a7a60c9bc30c45e18620f0c48f786206bc30e35e18430ecc4177661cbbb3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b152 : chunk11_b152.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b152 : ℕ := eval% accumulate 1353840502 4194304 chunk11_b152 state10_b152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b152 : accumulate 1353840502 4194304 chunk11_b152 state10_b152 = state11_b152 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b152 :
    records 564 input152 = chunk0_b152 ++ (chunk1_b152 ++ (chunk2_b152 ++ (chunk3_b152 ++ (chunk4_b152 ++ (chunk5_b152 ++ (chunk6_b152 ++ (chunk7_b152 ++ (chunk8_b152 ++ (chunk9_b152 ++ (chunk10_b152 ++ (chunk11_b152))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid152 : (records 564 input152).all (valid 7) = true := by
  rw [partition_b152]
  simp only [List.all_append, valid0_b152, valid1_b152, valid2_b152, valid3_b152, valid4_b152, valid5_b152, valid6_b152, valid7_b152, valid8_b152, valid9_b152, valid10_b152, valid11_b152, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b152 : state11_b152 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered152 :
    accumulate 1353840502 4194304 (records 564 input152) 0 = mask 4194304 := by
  calc
    accumulate 1353840502 4194304 (records 564 input152) 0 = state11_b152 := by
      rw [partition_b152, accumulate_append, edge0_b152, accumulate_append, edge1_b152, accumulate_append, edge2_b152, accumulate_append, edge3_b152, accumulate_append, edge4_b152, accumulate_append, edge5_b152, accumulate_append, edge6_b152, accumulate_append, edge7_b152, accumulate_append, edge8_b152, accumulate_append, edge9_b152, accumulate_append, edge10_b152, edge11_b152]
    _ = mask 4194304 := lastMask_b152

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage152 (q : ℕ) (lo : 1353840502 ≤ q) (hi : q < 1358034806) :
    Reach weight (range 132) 7 q :=
  certificate 1353840502 4194304 564 input152 witnessValid152 witnessCovered152 q lo hi

private def input153 : ℕ := 0x330cdc88046c5b8a24899b89550a9b09434d1a88a42cda8874ac9a0984ac1888a56b988a148b1889741108f1f864516bf232b5e90c66f089b27647973b248add90a70e48d32724a18b22081df1810cf8c1057c6086bd30c49e18422f0c1917862c73c30865d98332ecc21876604c3b31659d98e26ecc69376614dba31669d18934e8c49974638c3a31a61d18e2ee8c91674644b3a32055d18f28e8c02072628f3930c79c98d3ae4c61d7262ceb931475c98c38e4c81b72644d3932665c98442e0c02170630fb831c79c18246dcc0a36e61113731085b9933edcc79f6e64cf3732479b9943adccb9c6e664d3733069b9814ad8c0256c60d23630e8db18646d8c0a36c61913630a89b18a42d8c7a06c658fb632a7db1943ed8ca9e6c660eb633271b1844ed4c1276a6053b53009da98d48d4c8236a63d1b531a8da99244d4c8a26a63d13532c85a99442d4ca206a66cf3533479a99c3ad4c028686193b430a9da1844ed0c127686053b431699a1894cd0c426686312b431695a18d48d0c624686391b432489a19144d0c8226865d0b432c85a19740d0cb206866cfb43327da19c3cd0cd9e6860d4b3304a5998152ccc02966611433306a1998a4eccc4a7666213b330c9d998e4cccc6a66663133332495998f4accc9246664523332091998f48ccca236665d13332c89999544ccce1f66674f3333879998356c8c12b646015b230ca9918554c8c12a6460553230ea5918652c8c2a9646114b2306a5918b50c8c5286461d43231c9d918d4ec8c6276464933232299918f4cc8caa5646512b23269591924ac8cb246465523232891919348c8cba3646591b232a8d919844c8cd216467103233681919e3ec8c0ac626195b130aad898456c4c12b626055b1300ad898a54c4c4aa6261d53130ca9898b52c4c529626254b1310a5898e50c4c6a862631431316a189904ec4c7a7626353b13269989924cc4cba5626592b132a95899748c4caa46266913133289899b42c4cea062671031306b1818258c0c0ac606215b030ead818656c0c2ab606115b0306ad818b54c0c52a60625530310a9818754c0c6296062d4b0314a5818952c0c72860635430318a181924ec0c8a76063d3b032c9981954cc0c9a6606592b032a95819848c0cba4606651b03308d819a44c0cea1606710b033685819d40c0c3ae5e61972f30ab979845cbcc1ae5e60972f302b979895abcc42d5e61d6af30ab579845abcc5ac5e62962f310b1798e56bcc6ab5e6315af316ad799154bcc82a5e63d52f31ca9798d54bcc9295e6414af328a1799350bcc9285e65d3af32a9d79944ebccca65e66132f33695799a4abccca55e66d22f33491799948bccea35e6711af3368d799d44bccfa15e6790af320b5718f5ab8c72d5c6316ae322b1719058b8c7ac5c63962e328ad719356b8c92b5c65d52e32ca9719554b8ca2a5c65d4ae32ca5719552b8cca85c66142e3349d71994eb8cea65c67132e33699719e4ab8cea55c67d22e33c91719f46b8cf235c6810ae324b1699158b4c82c5a63d62d32cad699556b4ca2b5a64d5ad32ea9699654b4caaa5a6614ad32ea5699652b4cd285a66542d330a1699b4eb4cd275a6653ad33a99699c4cb4cfa55a6792ad33e91699e48b4cfa35a68112d34085699756b0cb2b586555ac328ad619854b0cca9586614ac336a1619a50b0cca8586713ac3369d619e4cb0cfa5586792ac33e91619e48b0d0225866952b332a9599b52accd29566654ab33aa1599c50accda8566753ab33e99599e4cacd024566851ab3408d599d52a8ce295466d4aa33aa1519f4ea8cf27546852aa3409551a148a8d024546851aa33ca1499d50a4cfa7526793a93409949a14aa4d025526852293448d49a14ca0d026506892a83429541a248a0d123506893273469539a24a9cd1a44e6892273489531867e831f20b7c829f2097c821f2077c819f2057c811f2127a845ea107a83dea0e7a835ea0c7a82dea1778859e21578851e21378849e21c7686dda1a76865da187687dd21e74875d21c74885ca2072889c22170895ba246e88dba226e899b2256c891b2236c8a1aa276a8a5a2286889da22b668a99a29668a19a2c648ad922a648b98a2d628b18a2b628b9822d608b1822b608b97a0274c05d30074c19cb0572c11cb0372c09cb0172c01cb0b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb0c6ec51b3136cc49b3186ac5dab1c66c6d9b1f64c79931d64c818b2160c957b245ec8d7b255cc9173235cc9d6b265ac956b2858c9d632856ceddd3b97

private def chunk0_b153 : List Record := records 48 0x274c05d30074c19cb0572c11cb0372c09cb0172c01cb0b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb0c6ec51b3136cc49b3186ac5dab1c66c6d9b1f64c79931d64c818b2160c957b245ec8d7b255cc9173235cc9d6b265ac956b2858c9d632856ceddd3b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b153 : chunk0_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk0_b153 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b153 : accumulate 1358034806 4194304 chunk0_b153 0 = state0_b153 := by
  decide +kernel

private def chunk1_b153 : List Record := records 48 0x2ef10b3c42af10a3c426f1093c438ed0dbb434ed0cbb430ed0fba43ce90eba438e910b9440e51138442e112b7448dd11b7444dd133644ad91236446d9143544ed514b4450d113b4456cd1533452cd1433458c915b2454c9173145ac51631456c5173045ac11630456c1172f4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b153 : chunk1_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk1_b153 state0_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b153 : accumulate 1358034806 4194304 chunk1_b153 state0_b153 = state1_b153 := by
  decide +kernel

private def chunk2_b153 : List Record := records 48 0xda95467542a33e9d519e4ea8d0a5546812aa3429151a048a8d0a35467942933aa1499f4ea4cf27526813293429549a04aa4d0a4526891a93429941a04ca0d125506852a83449141a246a0d1264e68d2a73449539a3489cd1244e6912a630cfd063e416f9053e412f9043e40ef9033e40af9023e424f508bd420f507bd41cf506bd418f505bd4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b153 : chunk2_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk2_b153 state1_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b153 : accumulate 1358034806 4194304 chunk2_b153 state1_b153 = state2_b153 := by
  decide +kernel

private def chunk3_b153 : List Record := records 48 0x32a1699850b4cda75a6693ad3329d699d4cb4ce265a67d2ad33c95699f48b4cf245a67d1ad3408969a042b4cbab586595ac32aad619456b0cc2a586654ac330a5619b50b0cd285866542c3389d619b4eb0cf265867d2ac33c95619f48b0cf245868112c334a9599954accda9566694ab332a5599d50acce285666d42b33a9d599f4caccf265668122b3428d59a046accea9546714aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b153 : chunk3_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk3_b153 state2_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b153 : accumulate 1358034806 4194304 chunk3_b153 state2_b153 = state3_b153 := by
  decide +kernel

private def chunk4_b153 : List Record := records 48 0x3c8579905ab8c7ad5c6396ae318b5719158b8c82c5c63d62e31cb1719456b8c9ab5c6495ae32ea9719654b8caaa5c65152e32ea5719652b8caa95c66542e330a1719a4eb8cca75c67532e33899719b4cb8cf255c6752ae33e91719e48b8cfa35c6791ae34085719258b4c8ac5a64162d31eb1699656b4caab5a6515ad326ad699754b4cb2a5a65552d330a5699752b4cb295a66942d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b153 : chunk4_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk4_b153 state3_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b153 : accumulate 1358034806 4194304 chunk4_b153 state3_b153 = state4_b153 := by
  decide +kernel

private def chunk5_b153 : List Record := records 48 0x3885819b42c0cea06061d72f30cb979855cbcc22e5e60d72f304b979815cbcc4ad5e6216af30eb579855abcc22d5e62d62f314b1798858bcc72b5e6355af318ad798b56bcc8aa5e64152f31ea9798e54bcc6aa5e6494af320a5799450bcc9a85e64942f32e9d79954ebcca275e66532f33099799b4abccd255e6652af33691799a48bccca45e6751af3388d799b46bccea25e67d0af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b153 : chunk5_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk5_b153 state4_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b153 : accumulate 1358034806 4194304 chunk5_b153 state4_b153 = state5_b153 := by
  decide +kernel

private def chunk6_b153 : List Record := records 48 0x1a9d89934cc4c9266265d2b132c9589954ac4cba46265523133489899944c4cda16267503133881898358c0c12c60605630310ad818756c0c32b606155b0308ad818356c0c5aa60629530312a9818854c0c3aa606314b0316a5818a52c0c4a96063943031aa1818c50c0c927606453b031e9d81964cc0caa66064d33032c9581954ac0cc246065d2303328d819846c0cd22606750b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b153 : chunk6_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk6_b153 state5_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b153 : accumulate 1358034806 4194304 chunk6_b153 state5_b153 = state6_b153 := by
  decide +kernel

private def chunk7_b153 : List Record := records 48 0x8a5918352c8c5a86462943230ea1918e4ec8c6a7646313b23249991914cc8c7a6646552b23289591934ac8c9256465923232a91919448c8c9a46465d1b232c8d919546c8cc22646690b233881919b40c8cf1f6460563130cad898556c4c22b626095b1302ad898056c4c52a6262553130ea9898654c4c5a9626294b1312a5898852c4c72862635431318a1898b50c4c8276263d3b13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b153 : chunk7_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk7_b153 state6_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b153 : accumulate 1358034806 4194304 chunk7_b153 state6_b153 = state7_b153 := by
  decide +kernel

private def chunk8_b153 : List Record := records 48 0x1c8da19244d0c8a26864113432e85a19642d0cba0686590343367da1993ed0ce1e6866cf34306a5998252ccc0a9666014b3308a1998350ccc527666253b33109d99864eccc726666353333189999924accc7a56664923332291999048ccc7a4666511b332e89999644cccaa266670fb333a79999c3cccc1ab646095b2300ad918654c8c2aa64609532302a9918752c8c329646154b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b153 : chunk8_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk8_b153 state7_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b153 : accumulate 1358034806 4194304 chunk8_b153 state7_b153 = state8_b153 := by
  decide +kernel

private def chunk9_b153 : List Record := records 48 0x3269b99834dcc0a56c6012b630691b18746d8c3236c6051b630c89b18544d8c5216c63d03632c7db1953ed8ca1f6c654f3633075b19938d8c2276a6093b53029da9804ed4c6a46a6411b531e8da98d46d4c9226a64513531e89a99642d4ca216a65103533679a99a3cd4ce1d6a60143430c9da1854ed0c227686093b43029da18b4cd0c4a66862133431895a18b4ad0c6a4686312343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b153 : chunk9_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk9_b153 state8_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b153 : accumulate 1358034806 4194304 chunk9_b153 state8_b153 = state9_b153 := by
  decide +kernel

private def chunk10_b153 : List Record := records 48 0x435e98624f0c2117860c8bc31639e18432ecc19976610c3b30261d98b2cecc713766349bb30a6dd18b34e8c49a74624cba31c61d18d30e8c71774648b3a32259d1902ae8c7947460103931479c9863ce4c69d72630eb931675c98a3ae4c61c72640db932269c99332e4c221706010b83187dc18e3ce0c1236e6051b730889b98842dcc99f6e63cfb732679b9923cdcca1d6e65ce373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b153 : chunk10_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk10_b153 state9_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b153 : accumulate 1358034806 4194304 chunk10_b153 state9_b153 = state10_b153 := by
  decide +kernel

private def chunk11_b153 : List Record := records 24 0x19866e4402362dc51244cdc4aa854d84a1a68d4452166d443a564d04c2560c4452b5cc450a458c44ba088478fc3228b5f9195af486337844d93b23cb9d92456ec853872469939250c591040ef8c0867c6082be3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b153 : chunk11_b153.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b153 : ℕ := eval% accumulate 1358034806 4194304 chunk11_b153 state10_b153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b153 : accumulate 1358034806 4194304 chunk11_b153 state10_b153 = state11_b153 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b153 :
    records 552 input153 = chunk0_b153 ++ (chunk1_b153 ++ (chunk2_b153 ++ (chunk3_b153 ++ (chunk4_b153 ++ (chunk5_b153 ++ (chunk6_b153 ++ (chunk7_b153 ++ (chunk8_b153 ++ (chunk9_b153 ++ (chunk10_b153 ++ (chunk11_b153))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid153 : (records 552 input153).all (valid 7) = true := by
  rw [partition_b153]
  simp only [List.all_append, valid0_b153, valid1_b153, valid2_b153, valid3_b153, valid4_b153, valid5_b153, valid6_b153, valid7_b153, valid8_b153, valid9_b153, valid10_b153, valid11_b153, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b153 : state11_b153 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered153 :
    accumulate 1358034806 4194304 (records 552 input153) 0 = mask 4194304 := by
  calc
    accumulate 1358034806 4194304 (records 552 input153) 0 = state11_b153 := by
      rw [partition_b153, accumulate_append, edge0_b153, accumulate_append, edge1_b153, accumulate_append, edge2_b153, accumulate_append, edge3_b153, accumulate_append, edge4_b153, accumulate_append, edge5_b153, accumulate_append, edge6_b153, accumulate_append, edge7_b153, accumulate_append, edge8_b153, accumulate_append, edge9_b153, accumulate_append, edge10_b153, edge11_b153]
    _ = mask 4194304 := lastMask_b153

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage153 (q : ℕ) (lo : 1358034806 ≤ q) (hi : q < 1362229110) :
    Reach weight (range 132) 7 q :=
  certificate 1358034806 4194304 552 input153 witnessValid153 witnessCovered153 q lo hi

private def input154 : ℕ := 0x20d9c88d32c5c89234c9c0902ed5b09032cdb09f44ada89c40c1a09348c590974cbd909e48b5888a58bd808a37188ea48444d7bf220c1f11958f8902a7c4696bd24aa5e92164e08db56e40023f30021f1840af8c1857c61073d30835e98118f4c4097a610a3c30c49e18324f0c4117861c8bc30e3de18532ecc21976620c3b3105dd98c2cecc5957663893b31e45d9803ae8c31c74618dba31465d18f2ee8c91674644b3a32059d19328e8c91474618fb931a75c99036e4c99a7264ccb932265c99530e4c9987261d0b830285c18e3ee0c81e70644eb832871c19536e0ca9a70660cb83008db98744dcc1a26e6290b731285b98842dcc6206e644fb732479b9963adcca9d6e65ce3733269b9834ad8c1256c6052b630095b18148d8c0246c6211b630a8db18346d8c5a26c62913631289b18844d8c3226c6350b631e81b18e40d8ca1e6c664e3633071b18050d4c2276a60d3b53049da9814ed4c5266a62533531691a99046d4c7236a6351b532489a99144d4c7a26a6590b532a85a99442d4cba06a668fb533679a99a3cd4c028686153b43049da1814ed0c6266862d33431499a1894cd0c426686392b431695a18c48d0c8a3686411b431e8da19244d0c8a26865d0b432c85a19542d0cc206866cfb43347da19c3cd0cd9e68609533302a9998452ccc1a9666094b3302a5998450ccc5a7666293b33129d99884eccc7a66663933331a9999924accc8a56663d2b332691999248ccc8a46664123331e91999546ccca236664d1b332e89999644cccc21666690333387d999d3cccc1ab646095b2302ad918056c8c42a6461d53230aa9918454c8c1aa646254b2310a5918752c8c329646154b2316a1918a50c8c4a8646393b231a9d918c4ec8c9266464533231e9991964ac8ca256464d2b232a91919448c8cb23646551b233089919b42c8cca16467103233681919e3ec8c1ac62609631302b1898756c4c32b626115b1306ad898256c4c5aa62629531312a9898854c4c3aa62619531318a5898a52c4c4a9626214b131ca1898c50c4c8a7626413b131c9d89964cc4caa6626513313269989974ac4cba4626592313328d899846c4cd22626750b133885899d40c4ce20626016b0308b1818358c0c12c60605630300b1818856c0c3ab606195b030aad818456c0c62a6062d530314a9818954c0c6296062d4b0314a5818952c0c82860639430318a181924ec0c8a7606413b031e9d81974cc0cb266065533032e9581964ac0caa56066123032e91819a46c0cca3606611b033689819a44c0cca2606750b03388581885cbcc32e5e61572f308b979835cbcc4ad5e6216af30eb579865abcc2ad5e62d62f314b1798858bcc72b5e6355af318ad799254bcc8aa5e64152f31ea9799252bcc8a95e6414af32aa1799450bcc9a85e64942f32e9d79964ebccaa75e6513af3349979984cbccda55e6692af33295799c48bccda45e66922f33a8d799c46bccda35e67512f33e85799e42bcc82d5c63d6ae31cb5718d5ab8c92c5c64162e31eb1719556b8ca2b5c64d5ae324ad719754b8cb2a5c65552e328a9719752b8cb295c6554ae332a1719850b8cda75c6653ae33a99719c4cb8cf255c67d22e33c91719f46b8d0215c64d62d324b1699158b4c82c5a63d62d32cad699556b4ca2b5a64d5ad32ea9699654b4caaa5a6614ad32ea5699a50b4cca85a66142d3389d699b4eb4cd275a67532d33c95699f48b4cf245a68112d32ead619656b0caab586515ac332a9619854b0cca9586614ac336a1619a50b0cca8586753ac3389d619b4eb0cfa65867932c33e95619e4ab0cfa4586811ac3428961a044b0cd2a5666552b336a5599a52accca95667542b338a1599b50accea75667d32b3409159a146acd0235668512b33aa5519c52a8cda95467942a33aa1519f4ea8cf275468132a3429551a04aa8d0a45468122a3448d519f50a4cf285267d3a933c9d49a04ca4d0a5526812a93429149a246a4d0a6506892a83449141a24c9cd1a54e6892a73469139a44a98c3bf40cfd02bf408fd01bf404fd00bf400fd063e416f9053e412f9043e40ef9033e40af9093d422f5083d41ef5073d41af5063d42ef10b3c42af10a3c426f1093c438ed0dbb434ed0cbb43ee90f3a43ae90e3a442e51039446e11138442e112b7448dd11b7444dd133644ad91236446d9143544ed514b4450d113b4456cd1533452cd1433458c915b2454c9173145ac51631456c5173045ac1163047ea0dd30274c05d30074c19cb0572c11cb0372c09cb0172c31c30b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb146cc4db3126cc65ab186ac5dab1a68c719b1f64c79931d64c818b2160c957b245ec8d7b255cc9173275ac996b2858c9d632954ceddd3b97

private def chunk0_b154 : List Record := records 48 0x7ea0dd30274c05d30074c19cb0572c11cb0372c09cb0172c31c30b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb146cc4db3126cc65ab186ac5dab1a68c719b1f64c79931d64c818b2160c957b245ec8d7b255cc9173275ac996b2858c9d632954ceddd3b97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b154 : chunk0_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk0_b154 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b154 : accumulate 1362229110 4194304 chunk0_b154 0 = state0_b154 := by
  decide +kernel

private def chunk1_b154 : List Record := records 48 0x1af5063d42ef10b3c42af10a3c426f1093c438ed0dbb434ed0cbb43ee90f3a43ae90e3a442e51039446e11138442e112b7448dd11b7444dd133644ad91236446d9143544ed514b4450d113b4456cd1533452cd1433458c915b2454c9173145ac51631456c5173045ac116304

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b154 : chunk1_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk1_b154 state0_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b154 : accumulate 1362229110 4194304 chunk1_b154 state0_b154 = state1_b154 := by
  decide +kernel

private def chunk2_b154 : List Record := records 48 0x7942a33aa1519f4ea8cf275468132a3429551a04aa8d0a45468122a3448d519f50a4cf285267d3a933c9d49a04ca4d0a5526812a93429149a246a4d0a6506892a83449141a24c9cd1a54e6892a73469139a44a98c3bf40cfd02bf408fd01bf404fd00bf400fd063e416f9053e412f9043e40ef9033e40af9093d422f5083d41ef5073d4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b154 : chunk2_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk2_b154 state1_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b154 : accumulate 1362229110 4194304 chunk2_b154 state1_b154 = state2_b154 := by
  decide +kernel

private def chunk3_b154 : List Record := records 48 0x30a1699c4eb4cda75a6693ad33a99699e4ab4cfa45a67922d34089699756b0cb2b586555ac328ad619954b0cc2a586654ac330a5619b50b0cd285866542c33a9d619c4eb0cda75867d32c33c99619f4ab0cf255867d22c3408d61a144b0d0225866952b332a9599b52accd29566654ab33aa1599c50accda8566753ab33e9959a048acd0a3566811ab34289599d52a8ce295466d4aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b154 : chunk3_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk3_b154 state2_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b154 : accumulate 1362229110 4194304 chunk3_b154 state2_b154 = state3_b154 := by
  decide +kernel

private def chunk4_b154 : List Record := records 48 0x3a89799f42bccf215e6416ae31eb5718e5ab8c6ad5c64962e320b1718f58b8caab5c6515ae326ad719256b8cbaa5c65952e32aa9719454b8cba95c6594ae32aa5719950b8cc285c66d3ae3329d719d4cb8ce265c6792ae33e91719e48b8cfa35c6810ae326b1699258b4c8ac5a64162d31eb1699656b4caab5a6515ad326ad699754b4cb2a5a65552d330a5699752b4cd285a66542d3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b154 : chunk4_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk4_b154 state3_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b154 : accumulate 1362229110 4194304 chunk4_b154 state3_b154 = state4_b154 := by
  decide +kernel

private def chunk5_b154 : List Record := records 48 0x308d819b44c0cd226066513033a85819c42c0c42e5e61972f30ab979845cbcc1ae5e6256af310b579875abcc32d5e6156af316b1798a58bcc42c5e6395af31aad798c56bcc92a5e64552f320a9798f54bcc9295e6454af320a5799550bcca285e64d42f324a179974ebccb275e6553af3289d799a4cbccc265e66d2af3349579994abcce245e66d22f33491799d46bcce235e66d1af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b154 : chunk5_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk5_b154 state4_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b154 : accumulate 1362229110 4194304 chunk5_b154 state4_b154 = state5_b154 := by
  decide +kernel

private def chunk6_b154 : List Record := records 48 0x289989934cc4cba56265d23132c91899946c4cc236266913133a85899c42c4cea062671031300b5818458c0c1ac60609630302b1818058c0c42b6061d5b030cad818556c0c22b60631530316a9818a54c0c4aa606314b0316a5818a52c0c4a96064143031ca1818c50c0c927606453b03209d818f4ec0cba66065933032a9981974ac0cb25606552b033091819748c0cd23606651b03

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b154 : chunk6_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk6_b154 state5_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b154 : accumulate 1362229110 4194304 chunk6_b154 state5_b154 = state6_b154 := by
  decide +kernel

private def chunk7_b154 : List Record := records 48 0xaa5918b50c8c5286462543231c9d918d4ec8c6276464933232299918f4cc8cb25646512b232695919548c8ca24646591b232a8d919844c8cda1646650b233881919b40c8cf1f6460d631304b1898158c4c3ab626195b1308ad898356c4c12b6262d531314a9898954c4c42a6261d53130ca9898c52c4c529626254b1310a5898e50c4c628626453b13209d898e4ec4cb26626553313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b154 : chunk7_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk7_b154 state6_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b154 : accumulate 1362229110 4194304 chunk7_b154 state6_b154 = state7_b154 := by
  decide +kernel

private def chunk8_b154 : List Record := records 48 0x367da19a3ed0ce1e6866cf34304a9998154ccc2296660d4b3304a5998152ccc2286662d3b33149d99894eccc4276663d33331c99998d4cccc925666452b331e95999348ccc9246664523332091998f48cccaa3666511b33268d999744cccb22666610b333481999c3eccce9e6660d5b2304ad918156c8c02b6462153230ea9918554c8c22a6460d532312a5918852c8c3a9646194b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b154 : chunk8_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk8_b154 state7_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b154 : accumulate 1362229110 4194304 chunk8_b154 state7_b154 = state8_b154 := by
  decide +kernel

private def chunk9_b154 : List Record := records 48 0x1a85b18f40d8c7206c650f3633271b19838d8c0286a6113b53069da9824ed4c0a76a62933531299a98b48d4c8236a6391b531a8da99244d4c8a26a63d13532c85a99542d4ca216a65d0353347da99b3cd4cd1e6a60143430a9da1824ed0c0a76863133431699a18a4cd0c4a66862133431c95a18b4ad0c624686451b43208da18f46d0c9226864513432e85a19642d0caa1686610343

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b154 : chunk9_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk9_b154 state8_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b154 : accumulate 1362229110 4194304 chunk9_b154 state8_b154 = state9_b154 := by
  decide +kernel

private def chunk10_b154 : List Record := records 48 0x2259d1902ce8c99474648a3a30c7dc98d3ae4c81b7264cd3932665c99132e4ca987264cc3930e85c18142e0c71f70640f3832275c19438e0ca9b70654d3833065c18046dcc3a26e60d13731485b98942dcc4216e6310373227db9923cdccb1d6e654eb732e71b99934dcc1a56c6092b630295b1804ad8c0a46c6012363108db18546d8c1a36c62d13631489b18944d8c4226c6191363

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b154 : chunk10_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk10_b154 state9_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b154 : accumulate 1362229110 4194304 chunk10_b154 state9_b154 = state10_b154 := by
  decide +kernel

private def chunk11_b154 : List Record := records 48 0x69962e4491a64e048176ad8481966d84fa256d44e2060d049a462c84ba65ec84f245ac4452c5ec0451b8c475242226bdf91060f88cac7c48153e234b5e92552f490b27046dab720011f98010f8c2057c60c2be30839e9841af4c08c7a6204bd30851e18624f0c192786208bc30e45e1871ef0c29976610cbb31061d9882eecc6167662cabb31c49d98f22ecc01d74618e3a30c6dd18a32e8c79774648b3a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b154 : chunk11_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk11_b154 state10_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b154 : accumulate 1362229110 4194304 chunk11_b154 state10_b154 = state11_b154 := by
  decide +kernel

private def chunk12_b154 : List Record := records 1 0x41b391

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid12_b154 : chunk12_b154.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state12_b154 : ℕ := eval% accumulate 1362229110 4194304 chunk12_b154 state11_b154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge12_b154 : accumulate 1362229110 4194304 chunk12_b154 state11_b154 = state12_b154 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b154 :
    records 577 input154 = chunk0_b154 ++ (chunk1_b154 ++ (chunk2_b154 ++ (chunk3_b154 ++ (chunk4_b154 ++ (chunk5_b154 ++ (chunk6_b154 ++ (chunk7_b154 ++ (chunk8_b154 ++ (chunk9_b154 ++ (chunk10_b154 ++ (chunk11_b154 ++ (chunk12_b154)))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid154 : (records 577 input154).all (valid 7) = true := by
  rw [partition_b154]
  simp only [List.all_append, valid0_b154, valid1_b154, valid2_b154, valid3_b154, valid4_b154, valid5_b154, valid6_b154, valid7_b154, valid8_b154, valid9_b154, valid10_b154, valid11_b154, valid12_b154, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b154 : state12_b154 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered154 :
    accumulate 1362229110 4194304 (records 577 input154) 0 = mask 4194304 := by
  calc
    accumulate 1362229110 4194304 (records 577 input154) 0 = state12_b154 := by
      rw [partition_b154, accumulate_append, edge0_b154, accumulate_append, edge1_b154, accumulate_append, edge2_b154, accumulate_append, edge3_b154, accumulate_append, edge4_b154, accumulate_append, edge5_b154, accumulate_append, edge6_b154, accumulate_append, edge7_b154, accumulate_append, edge8_b154, accumulate_append, edge9_b154, accumulate_append, edge10_b154, accumulate_append, edge11_b154, edge12_b154]
    _ = mask 4194304 := lastMask_b154

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage154 (q : ℕ) (lo : 1362229110 ≤ q) (hi : q < 1366423414) :
    Reach weight (range 132) 7 q :=
  certificate 1362229110 4194304 577 input154 witnessValid154 witnessCovered154 q lo hi

private def input155 : ℕ := 0x1835ab912495539102997b8108ad63313e8d63311ca173211ab1730128ad6b014c9d53012662311d450c902f7447da37254adb92c5ac8800a7c60043e30815f1831cf4c015786189bc3084de18820f0c60e7861cc3b3165dd98c2cecc7937664093b31e41d9863ae8c29d74610e3a30c6dd18c34e8c49a74638c3a31e5dd1932ce8c9167463cb3a32451d1883ee4c39f72624f3931e71c99036e4ca197264ccb932a61c98244e0c2217060d0b831481c18940e0c4207061d03832675c1923ae0cb1c70650e3832e6dc19636e0ca9b70658d383048db98146dcc4226e6290b731881b9953cdcca1e6e64cf3732e75b9963adcc2256c6092b630295b1804ad8c1a46c60923630291b18746d8c2236c62d13631489b18844d8c6a16c63d03632e7db1953ed8ca1f6c658f3632a79b1993ad8cc9c6c660e36300a1a9854ed4c2276a60d3b531299a9884cd4c6256a6292b531891a98f46d4c6a36a64d13532e85a99542d4cba06a6550353347da99b3cd4ce1d6a60543430c9da1854ed0c1a7686093b431899a1894cd0c625686491b43208da19642d0caa16866103432e81a19c3ed0cd9e6860d533304a9998154ccc02a666154b3308a5998352ccc129666054b3312a1998650ccc2a8666114333189d99894eccc4276664133331e99998e4cccc925666412b331e95999348ccc9246664523332a8d999446ccc9a36665513333085999940ccce9f666115b2306ad918256c8c0ab646015b2310a9918754c8c32a64615532308a9918952c8c3a9646194b230aa5918c50c8c5a86462543231e9d918e4ec8c6276464933232c9591954ac8ca256464d2b232e91919648c8caa4646512323308d919944c8cc226466d0b233a81919c40c8cda064678fb2306b1898258c4c02c626215b130ead898556c4c22b6260d5b1304ad898b54c4c52a6261d531318a5898a52c4c4a96263943131aa1898c50c4c927626453b13209d898f4ec4cb26626553313289989934cc4cba5626592b132a95899848c4cb24626651b13308d899a44c4cca2626750b133885899d40c4c02e606096b0302b581805ac0c2ac60611630306b1818258c0c0ac60601630312ad818856c0c3ab606195b030aad818c54c0c5aa60629530312a9818d52c0c6296062d4b0314a5819050c0c7a8606354303269d81914ec0c8276063d3b032e9981964cc0caa66065133032e95819848c0cd23606651b03308d819b44c0cd22606750b033885819e40c0cea06062572f310b979865cbcc22e5e6296af312b579885abcc3ad5e6196af30ab5798c58bcc5ac5e62962f312b1798f56bcc72b5e6355af318ad799254bcc8aa5e64152f31ea9799352bcc9295e6454af320a5798f52bccb285e65542f328a1799350bccba75e6593af32a9d799a4cbccca65e66132f33695799a4abcce245e66d22f33491799d46bcce235e67912f33a89799f42bccf215e6456ae320b5718f5ab8c72d5c6356ae326b1719258b8c8ac5c63d62e32cad719556b8ca2b5c64d5ae32ea9719654b8caaa5c6614ae32ea5719652b8cd285c66542e3369d719a4eb8cca75c67532e33899719f4ab8cf255c67d22e33c91719f46b8d0225c6810ae326b1699258b4c8ac5a65d5ad32cad699556b4ca2b5a64d5ad330a9699754b4cc295a66942d332a1699c4eb4cd275a67532d33e95699e4ab4cfa45a67922d34089699756b0cb2b586555ac332a9619854b0cd29586654ac330a5619c50b0cda85866942c33a9d619c4eb0cda75867d32c33c99619f4ab0d0235868512c34089619b54accd2a5666552b338a5599b52accd295667542b338a1599b50accf275667d32b3409559a048acd0a3566811ab34289599d52a8ce295467942a33e9d519e4ea8d026546852aa3409551a148a8d1235467d42933ca1499f4ea4d026526852a93429149a246a4d027506853283449541a248a0d1264e68d2a73469139a44a98c43f40efd033f40afd023f406fd013f402fd003f41af9063e416f9053e412f9043e40ef9033e40af909bd424f508bd420f507bd41cf506bd418f50c3c42ef10b3c42af10a3c426f10ebb438ed0dbb434ed0cbb43ee90f3a43ae910b9440e511b8444e110b844add1237446dd133644ad91236452d5143544ed51534452d1143444ed115b3454cd14b3458c915b245cc516b1458c515b145cc116b0458c11fa8374c09d30174c01d30672c15cb0472c0dcb0272c31c30b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb146cc4db3126cc65ab186ac5dab1a68c759b1c66c81931f64c79932162c818b2260c8583255ec917b235ec9573245cca16b275ac996b2858c9d632954cf1ddbba7

private def chunk0_b155 : List Record := records 48 0x174c01d30672c15cb0472c0dcb0272c31c30b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb146cc4db3126cc65ab186ac5dab1a68c759b1c66c81931f64c79932162c818b2260c8583255ec917b235ec9573245cca16b275ac996b2858c9d632954cf1ddbba7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid0_b155 : chunk0_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state0_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk0_b155 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge0_b155 : accumulate 1366423414 4194304 chunk0_b155 0 = state0_b155 := by
  decide +kernel

private def chunk1_b155 : List Record := records 48 0x31ea187885de21678855e2147884de21d76871da1b76869da197687dd21e74875d22172881ca2370889c22170895ba246e88dba266c895b2246c8a5aa286a89daa2a688a5a2286889da22b668a99a29668b1922b648b98a2d628b18a2b628b9822d608b1823f506e9813a6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid1_b155 : chunk1_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state1_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk1_b155 state0_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge1_b155 : accumulate 1366423414 4194304 chunk1_b155 state0_b155 = state1_b155 := by
  decide +kernel

private def chunk2_b155 : List Record := records 48 0x7942a33e9d519e4ea8d026546852aa3409551a148a8d1235467d42933ca1499f4ea4d026526852a93429149a246a4d027506853283449541a248a0d1264e68d2a73469139a44a98c43f40efd033f40afd023f406fd013f402fd003f41af9063e416f9053e412f9043e40ef9033e40af909bd424f508bd420f507bd41cf506bd4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid2_b155 : chunk2_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state2_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk2_b155 state1_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge2_b155 : accumulate 1366423414 4194304 chunk2_b155 state1_b155 = state2_b155 := by
  decide +kernel

private def chunk3_b155 : List Record := records 48 0x34a1699950b4ce275a6693ad33a99699f4ab4cf255a67d22d33c9169a044b4cbab586595ac32aad619954b0cc2a586694ac332a5619852b0ce285866d42c334a1619d4eb0ce275866d3ac33e99619e4cb0cfa5586811ac3428961a044b0cdaa5666952b332a9599c52accda9566694ab33aa1599c50accda8566793ab33e9959a04aacd024566851ab3408d59a144accea9546714aa3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid3_b155 : chunk3_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state3_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk3_b155 state2_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge3_b155 : accumulate 1366423414 4194304 chunk3_b155 state2_b155 = state3_b155 := by
  decide +kernel

private def chunk4_b155 : List Record := records 48 0x3c89799d44bccfa15e6790af322b571905ab8c7ad5c6396ae31ab5719358b8c92c5c64562e31eb1719656b8caab5c6515ae326ad719754b8cb2a5c65552e330a5719752b8cb295c66942e332a1719b4eb8cd275c6653ae33a99719c4cb8cfa55c6792ae33e91719e48b8cfa35c68112e34085719358b4c92c5a64562d32ead699656b4caab5a6515ad326ad699854b4cbaa5a6614ad3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid4_b155 : chunk4_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state4_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk4_b155 state3_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge4_b155 : accumulate 1366423414 4194304 chunk4_b155 state3_b155 = state4_b155 := by
  decide +kernel

private def chunk5_b155 : List Record := records 48 0x3a85819c42c0cf2060675030312b979885cbcc32e5e61172f314b579895abcc42d5e61d6af30cb579855abcc62c5e62d62f314b1798958bcc7ab5e6395af31aad798c56bcc92a5e64552f320a9798f54bcc9a95e6494af322a5799052bcc7a95e65942f32aa1799450bcc9a85e65d3af32c9d79954ebccd265e66532f33099799b4abccd255e67122f33691799a48bccea35e6711af3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid5_b155 : chunk5_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state5_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk5_b155 state4_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge5_b155 : accumulate 1366423414 4194304 chunk5_b155 state4_b155 = state5_b155 := by
  decide +kernel

private def chunk6_b155 : List Record := records 48 0x328d899846c4cd226266513133a85899c42c4cea062601730304b581815ac0c02d60615630308b1818358c0c12c60605630300b1818956c0c42b6061d5b030cad818556c0c62a6062d530314a9818954c0c6a9606314b0316a5818a52c0c8286063d43031aa181934ec0c8a7606413b031e9d81974cc0cb26606553303289981974ac0cc24606691b03328d819846c0cda2606691303

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid6_b155 : chunk6_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state6_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk6_b155 state5_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge6_b155 : accumulate 1366423414 4194304 chunk6_b155 state5_b155 = state6_b155 := by
  decide +kernel

private def chunk7_b155 : List Record := records 48 0x249991964ac8caa5646512b232695919748c8cb246465523232891919846c8cca26466113233685919d40c8ce206466d03233c7d918358c4c12c62601631310ad898756c4c2ab626115b1306ad898256c4c5aa6262953130ea9898c52c4c529626254b131ca1898d50c4c628626493b13229d89904ec4c7a76265933132a9989944cc4c9a66265d2b132c9589954ac4cc24626592313

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid7_b155 : chunk7_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state7_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk7_b155 state6_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge7_b155 : accumulate 1366423414 4194304 chunk7_b155 state6_b155 = state7_b155 := by
  decide +kernel

private def chunk8_b155 : List Record := records 48 0xaa5998452ccc1a9666094b3302a5998950ccc32866615433308a1998c4eccc4a7666213b332099998f4cccc726666492b332095998f4accc9a46664923332291999546ccca236664d1b332a89999842cccca066674fb3308ad918356c8c12b646055b2300ad918854c8c3aa6461953230aa9918454c8c4a96461d4b230ca5918552c8c6286462d432312a1918f4ec8c727646313b23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid8_b155 : chunk8_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state8_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk8_b155 state7_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge8_b155 : accumulate 1366423414 4194304 chunk8_b155 state7_b155 = state8_b155 := by
  decide +kernel

private def chunk9_b155 : List Record := records 48 0x1e81b1973ed8ca9f6c650fb632c79b1953cd8cc9d6c664e3633071b18050d4c2a76a6113b53069da9894cd4c4266a6312b531495a98c48d4c7a36a6351b532689a99742d4caa16a65d03532a81a99a3ed4cd9e6a670eb5302a1a1864ed0c2a76860d3b43049da18c4cd0c4a6686312b43248da19046d0cb21686550b433081a19740d0ce1f6866cf34306a9998254ccc0aa666015333

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid9_b155 : chunk9_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state9_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk9_b155 state8_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge9_b155 : accumulate 1366423414 4194304 chunk9_b155 state8_b155 = state9_b155 := by
  decide +kernel

private def chunk10_b155 : List Record := records 48 0x1e59d19228e8c41f7261cfb931279c98f38e4c81b72650cb932665c99530e4c122706110b830685c18a40e0c4a07062103830e81c1933ae0c91d70658e3832871c19736e0cb1b70654db832c69c18246dcc0a36e62113731485b98c40dcca9e6e650f3732679b9973adccb1d6e6112b630495b1814ad8c0256c60d23630491b18148d8c3a36c6111b631689b18a44d8c4226c6350b63

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid10_b155 : chunk10_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state10_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk10_b155 state9_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge10_b155 : accumulate 1366423414 4194304 chunk10_b155 state9_b155 = state10_b155 := by
  decide +kernel

private def chunk11_b155 : List Record := records 40 0xc1ad5c8924aa9c8814cbdc08456b1989f46b1988e50b9908d58b9809456b580a64ea9809331188ea2864817ba23ed1b92a56dc962d6440053e30021f1840af8c18e7a600abc30c4de18426f0c4107863073c30e61d98b2eecc6167663c9bb32049d98f20ecc31d74614eba30871d18636e8c61a74624d3a31c61d18f2ee8c99674648b3a3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def valid11_b155 : chunk11_b155.all (valid 7) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def state11_b155 : ℕ := eval% accumulate 1366423414 4194304 chunk11_b155 state10_b155

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def edge11_b155 : accumulate 1366423414 4194304 chunk11_b155 state10_b155 = state11_b155 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def partition_b155 :
    records 568 input155 = chunk0_b155 ++ (chunk1_b155 ++ (chunk2_b155 ++ (chunk3_b155 ++ (chunk4_b155 ++ (chunk5_b155 ++ (chunk6_b155 ++ (chunk7_b155 ++ (chunk8_b155 ++ (chunk9_b155 ++ (chunk10_b155 ++ (chunk11_b155))))))))))) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessValid155 : (records 568 input155).all (valid 7) = true := by
  rw [partition_b155]
  simp only [List.all_append, valid0_b155, valid1_b155, valid2_b155, valid3_b155, valid4_b155, valid5_b155, valid6_b155, valid7_b155, valid8_b155, valid9_b155, valid10_b155, valid11_b155, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastMask_b155 : state11_b155 = mask 4194304 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def witnessCovered155 :
    accumulate 1366423414 4194304 (records 568 input155) 0 = mask 4194304 := by
  calc
    accumulate 1366423414 4194304 (records 568 input155) 0 = state11_b155 := by
      rw [partition_b155, accumulate_append, edge0_b155, accumulate_append, edge1_b155, accumulate_append, edge2_b155, accumulate_append, edge3_b155, accumulate_append, edge4_b155, accumulate_append, edge5_b155, accumulate_append, edge6_b155, accumulate_append, edge7_b155, accumulate_append, edge8_b155, accumulate_append, edge9_b155, accumulate_append, edge10_b155, edge11_b155]
    _ = mask 4194304 := lastMask_b155

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage155 (q : ℕ) (lo : 1366423414 ≤ q) (hi : q < 1370617718) :
    Reach weight (range 132) 7 q :=
  certificate 1366423414 4194304 568 input155 witnessValid155 witnessCovered155 q lo hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem covered (q : ℕ) (lo : 1353840502≤q) (hi : q<1370617718) :
    Reach weight (range 132) 7 q := by
  by_cases t152 : q<1358034806
  · exact coverage152 q (by omega) t152
  by_cases t153 : q<1362229110
  · exact coverage153 q (by omega) t153
  by_cases t154 : q<1366423414
  · exact coverage154 q (by omega) t154
  exact coverage155 q (by omega) hi

end Tail88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
