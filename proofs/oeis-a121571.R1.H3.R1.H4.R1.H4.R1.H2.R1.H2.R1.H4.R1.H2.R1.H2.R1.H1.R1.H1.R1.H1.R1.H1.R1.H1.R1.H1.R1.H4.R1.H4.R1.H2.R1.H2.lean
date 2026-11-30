import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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



namespace Tail88
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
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


private def digits (payload i : ℕ) : ℕ :=
  (payload >>> (49*i)) &&& ((1 <<< 49)-1)

private def ids (code : ℕ) : List ℕ :=
  (List.range 7).map fun j => (code >>> (7*j)) &&& 127

private def weightTable : Array ℕ := #[10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386]

private def cachedWeight (i : ℕ) : ℕ := weightTable[i]?.getD 0

private def weightSlice (a : ℕ) : List ℕ :=
  (List.range 12).map (a+·)

private theorem weightSlice_mem (a i : ℕ) (lo : a ≤ i) (hi : i < a+12) :
    i ∈ weightSlice a :=
  List.mem_map.mpr ⟨i-a,List.mem_range.mpr (by omega),by omega⟩

set_option maxRecDepth 12000 in
private theorem checkedWeights0 :
    (weightSlice 0).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights1 :
    (weightSlice 12).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights2 :
    (weightSlice 24).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights3 :
    (weightSlice 36).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights4 :
    (weightSlice 48).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights5 :
    (weightSlice 60).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights6 :
    (weightSlice 72).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights7 :
    (weightSlice 84).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights8 :
    (weightSlice 96).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights9 :
    (weightSlice 108).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checkedWeights10 :
    (weightSlice 120).all (fun i => decide (cachedWeight i = weight i)) = true := by
  decide +kernel

private theorem cached_eq (i : ℕ) (hi : i < 132) : cachedWeight i = weight i := by
  by_cases lt : i < 12
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights0 i (weightSlice_mem 0 i (by omega) lt))
  by_cases lt : i < 24
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights1 i (weightSlice_mem 12 i (by omega) lt))
  by_cases lt : i < 36
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights2 i (weightSlice_mem 24 i (by omega) lt))
  by_cases lt : i < 48
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights3 i (weightSlice_mem 36 i (by omega) lt))
  by_cases lt : i < 60
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights4 i (weightSlice_mem 48 i (by omega) lt))
  by_cases lt : i < 72
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights5 i (weightSlice_mem 60 i (by omega) lt))
  by_cases lt : i < 84
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights6 i (weightSlice_mem 72 i (by omega) lt))
  by_cases lt : i < 96
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights7 i (weightSlice_mem 84 i (by omega) lt))
  by_cases lt : i < 108
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights8 i (weightSlice_mem 96 i (by omega) lt))
  by_cases lt : i < 120
  · exact of_decide_eq_true (List.all_eq_true.mp checkedWeights9 i (weightSlice_mem 108 i (by omega) lt))
  exact of_decide_eq_true (List.all_eq_true.mp checkedWeights10 i (weightSlice_mem 120 i (by omega) hi))

private def strictlyWithin : List ℕ → ℕ → Bool
  | [], _ => true
  | i :: xs, left => decide (left ≤ i ∧ i < 132) && strictlyWithin xs (i+1)

private theorem strictlyWithin_sound (xs : List ℕ) (left : ℕ)
    (checked : strictlyWithin xs left = true) :
    (∀ i ∈ xs, left ≤ i ∧ i < 132) ∧ xs.Pairwise (· < ·) := by
  induction xs generalizing left with
  | nil => simp
  | cons i xs ih =>
      change (decide (left ≤ i ∧ i < 132) && strictlyWithin xs (i+1)) = true at checked
      obtain ⟨here, tail⟩ := Bool.and_eq_true_iff.mp checked
      have head : left ≤ i ∧ i < 132 := of_decide_eq_true here
      obtain ⟨limits, sorted⟩ := ih (i+1) tail
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | rest
        · exact head
        · have bound := limits j rest
          exact ⟨by omega, bound.2⟩
      · intro j hj
        have bound := (limits j hj).1
        omega

private def checkRow (code q : ℕ) : Bool :=
  let xs := ids code
  strictlyWithin xs 0 && decide ((xs.map cachedWeight).sum = q)

private theorem row_sound (code q : ℕ) (checked : checkRow code q = true) :
    Reach weight (range 132) 7 q := by
  let xs := ids code
  change (strictlyWithin xs 0 && decide ((xs.map cachedWeight).sum = q)) = true at checked
  obtain ⟨order, hits⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨limits, sorted⟩ := strictlyWithin_sound xs 0 order
  have nd : xs.Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
  refine ⟨xs.toFinset, ?_, ?_, ?_⟩
  · intro i mem
    exact Finset.mem_range.mpr (limits i (List.mem_toFinset.mp mem)).2
  · rw [List.toFinset_card_of_nodup nd]
    simp [xs,ids]
  · rw [List.sum_toFinset _ nd]
    have terms : xs.map weight = xs.map cachedWeight := by
      apply List.map_congr_left
      intro i mem
      exact (cached_eq i (limits i mem).2).symm
    rw [terms]
    exact of_decide_eq_true hits


private def checkedBlock (holes : List ℕ) (anchor start count payload : ℕ) : Bool :=
  (List.range count).all fun i =>
    let code := digits payload i
    if code=0 then holes.contains (start+i-anchor)
    else
      checkRow code (start+i)

private def Covers (holes : List ℕ) (anchor lo hi : ℕ) : Prop :=
  ∀ q : ℕ, lo≤q → q<hi → q-anchor ∉ holes → OMA.S_oeis_a121571.Rep (240*q+88)

private theorem block_sound (holes : List ℕ) (anchor start count payload : ℕ)
    (cap : start+count≤1417710524)
    (ok : checkedBlock holes anchor start count payload=true) :
    Covers holes anchor start (start+count) := by
  intro q lower upper outside
  let i := q-start
  have inRange : i ∈ List.range count := List.mem_range.mpr (by dsimp [i]; omega)
  have item := List.all_eq_true.mp ok i inRange
  have same : start+i=q := by dsimp [i]; omega
  let code := digits payload i
  by_cases zero : code=0
  · change (if code=0 then holes.contains (start+i-anchor) else _) = true at item
    rw [if_pos zero,same] at item
    exact False.elim (outside (List.contains_iff_mem.mp item))
  · change (if code=0 then _ else checkRow code (start+i)) = true at item
    rw [if_neg zero,same] at item
    exact public_of_index q (by omega) (row_sound code q item)

private theorem join_cover (holes : List ℕ) (anchor a b c : ℕ)
    (first : Covers holes anchor a b) (second : Covers holes anchor b c) :
    Covers holes anchor a c := by
  intro q lo hi outside
  by_cases earlier : q<b
  · exact first q lo earlier outside
  · exact second q (by omega) hi outside

private def exclusions : List ℕ := (([5153,40115,52005,57959,60407,65044,110934,111325,111658,120100,128844,136183,161298,171090,174637,175272,181005,183201,190276,215467,217578,234942,262527] : List ℕ) ++ (((List.range 294).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0xb982d507ab06c7e02e23b98c98f1015a084840009c01107788607ac5831b8a83c4962bd0aa07105320930490808a4831432d8e282a88c442683a8c7a33913583a809c1ed0fc18b46fc5201370b6c06850b2d808100660aa0f717880ee3c22f604c04744870e588f0ac25d801183dc23a15b0132af44780411748cc11c419201983081222fd84d0acc06c05812685d84400102ec934c9500c610402d40640473301aa06c60170b28c3cb942492750da43c4364076816cba6092068a630e860010731c88ca63a674c04103264bc1299f4851438510a94a053c19e1b185c08fa3d45368bb94683ea04c847c16e65a35a3910bd00d1312843416c2be24a86e86e86150140184c44bc72e384541825e51cd09205441680c5856831608f07c01884ea6970628bcc0b820806e019c1bc40636c3d440c04ac354826915cc3e27a80e502871b00504b82864cc22b946082c28323c09bc8a22093fe8ef43c61283a101f076211e02703a01084502d8007843249b0b483a804e3f52c516792c853f512077578a09c53a056c330028143942c96e08e9f884f82be1cb1a615300286b60739cb0af89af38506cc01a0de18c04ac01a2192a8099425a1151270b996522da00e0ef846456e29025a04a81300ad959814a16b021047847641e2340bb021a087 >>> (13*i)) &&& 8191); (v,v::z.2)) (0,[])).2))

private def payload0 : ℕ := 0x9d365af42380dc82f56a40e06ec2786ca1005723b84620380bb0db2e426c055a0ed3a52c02e4674908030179eb94c90282b721ca6424c055a2e92a42802e4376b5014056663a2634100b709f33365815a92f90100a06cca72c8c93014664b424c800b529bae281c0d98d0cf191c02ad06cc15a2015283f4650983ad2e1b23a200d697057a74c1eec076b8601016e4b64a70981b719f1a22380de7ae911b2606dc48054a0603565482c40607b529d27080805994f8f151a02dc57aa4e94036a4b66a38180b709fad34240dd84f4a8d1222c4980b50130179f375638202bb05bb146200d88f0d61e1a06d497894d88054e840587c482af263273e3c1d49b110151402a51789cb96016a43b5e60a01bcfdb9510100db8eecc8a0402d4b6ca120c015a4c75484384a53e22b261c1d4a0ed9120c0acc480dc68b033a6cb5e84700b905ead481c05e7ce141b0c16fbb728d11405723384e78e80ab45d2b1210154a0f189a0a0284b94d128709625c03628181bb09e1b28400db8ce971a1e0ab4b8aa8c8405762395230202
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkedBlock exclusions 381667802 381923802 64 payload0=true := by decide +kernel
private theorem part0 : Covers exclusions 381667802 381923802 381923866 :=
  block_sound exclusions 381667802 381923802 64 payload0 (by decide) check0

private def payload1 : ℕ := 0xb52dd1c1e08054a4ecf1b1c02b52728c403016a43f1a2c500ab45e04060405c8af0a940c1274d96bd08e054274a325c381ad3df2526440559cf97a7440ee46709cf1d055a5c35ca8584a945e282e4c05c84fcf1c3212b4a82e0c0901524c666a0900b91dc23101c0d09b291190a02b4a8aa9298016a2c05094a80a92e1b9325805b90e53212606ad17495214036e2bb528ce82b331d131a080d6a0f511a2a12b4b86c8e88055e839584c680b11a22f2c04055951d21524028d088a929a015683660ad101b325eae32400598b056961c02acb8ab080301663405e68980b12dfa5301405f78e5307080eaca8c9912001427494e8ca80ad2e31f0e0405a94e938404067cd8ebd70901623c35878682bef1d161c1805e72d9a243e1ac4b806c48601624c05a80981af3dda2121015a90ed798280af3f6e54404056a3bf4078682a749f9f18180549d1070a1002a4d8880a8a03526c35264980b3120371a2c1598b11019060ad4b7470781016a5b65090601ad3df2622181dc82f18201a0e9d27c9d30907760385cb4300
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkedBlock exclusions 381667802 381923866 64 payload1=true := by decide +kernel
private theorem part1 : Covers exclusions 381667802 381923866 381923930 :=
  block_sound exclusions 381667802 381923866 64 payload1 (by decide) check1

private def payload2 : ℕ := 0xb911cab54980589700d890c0abca80e0b8d0f4e7c05a90a00a93612a445c05a92e591b0806cc486b900b074e93f3e30302bb09bac4e340d79ce582d3a02ad17810182015a6c22430505ad41da934281d996f0b942002cc776cd491014e83e6890a80b521f8d16280d595158990a06ec070b9686055283a6a6c800ad3a02818040569ef9293220695178d522001761b65c84d82ab41da74a5815992f169e3002dc376d4701015a5417060481a92633350480d5a0e97a430168cd8cc8d9701625bc589c480b5160284a540d4970dc992c06c4688bcb0201662c44064200b31a19e3238155a0d982b440acc974d0e8c015683b5094980bcf1ca9441405d80ed70c0406c4b8068a8d01625c03628200b139ca534140559914e8f0602b4b8c7c38201565c55840181af2a1ae427805b8ae1a930c02d496cd470305565464c89001a13a4a746540d893016a0260adc66eb541e01569395414200b525cb2361005f78e8b0e0c06ec26cc128f0976137589c680a9362202a28154a2f13972c0acca70c12930b525c84064605
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkedBlock exclusions 381667802 381923930 64 payload2=true := by decide +kernel
private theorem part2 : Covers exclusions 381667802 381923930 381923994 :=
  block_sound exclusions 381667802 381923930 64 payload2 (by decide) check2

private def payload3 : ℕ := 0xb525da83c0405a92f129b100e9d080b0f89077233a4840200ab41d321420054a4e17202002f396cd1408036a43f1e14080b71dd99140c05b8af54201c02a4f8084889016a4b9646c202a73a12d528405a8af99263602ec26eb138d055a73b5cb4585ad3dcb1504005c8ee1189020284d92b8907017dd366288300a949d9e36381588f095aa0202bce72c169d03762b82e4c480a732239182805f7ad939f2202b4e80a060201663bb66a4881b525b351c1005f78d951f1e3a94d8e9118f01528bc505c982b70ddb51c0805a98d8d080a02a498ccd41205525493830480a1365223214155a4e908a1002fbb6c9d31a01525c37264b02beedca5400405a90f168e0202fba70a52a2076e33b4880580a33a3ac0a0405a8afd88f1402ccb6cb548601623445e58101b31622032100d19d11c1b0c02d496cc158b0b5e83a5250600ab41da84a4c0de78e54a20a06cc680bcd1305625c03454681b12e01b14100de72d9a281002c4586d4a90015a5c63e1c101a92a49a321c1d7a0eca070a02dc570d4986037de3a2c38302
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkedBlock exclusions 381667802 381923994 64 payload3=true := by decide +kernel
private theorem part3 : Covers exclusions 381667802 381923994 381924058 :=
  block_sound exclusions 381667802 381923994 64 payload3 (by decide) check3

private def payload4 : ℕ := 0xab2a23154580529b195281c02a53743c60901427c558a0380a53a3a13a64055990d7920402d4976a0f020179fb64048804a34222e1804056a4e12140c067ce8ed0e110b3a6cc4e586009d325b740140da90fc7850402d477e80f0d074e7c15644480b919d2420100d5a0e990a1006a5270b9010037223956a9302b911c341c2c05b8eecc8a0606dc57aa100e03723b84624100b901eb346340539d098290202b4d844c48501623c256a8100ad2e31f0c140569ee58a820067cd92b518803565c55840200bee9b3144180d5a4dd5970e029d178ccb93017233a446898bb3121ad423405b88e5aa81a02ccc744c683015a7405030101b90df95221405499152a03c02cc480c152607626396290e80b325e2d3c6015b86eda8e0406fbb7295002016a43c5a38100a92a49c18240d4a4f0d0d06028ce8eb02820162444465c280ab35fb13828054a6e870d1606ec36eb8f06016a53a4e10180b719da4402c0d992e9a1d180ad457ec478a03665b65aa4301ad49c2428180589700d151a0a8ce88e0d8603566435e48080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkedBlock exclusions 381667802 381924058 64 payload4=true := by decide +kernel
private theorem part4 : Covers exclusions 381667802 381924058 381924122 :=
  block_sound exclusions 381667802 381924058 64 payload4 (by decide) check4

private def payload5 : ℕ := 0xb521bb5482c0df76dd5951202a4e84a8d1403662435c80584bb01dae180c0d39924c0b100adc07ec51a101761b95858780bef1ca60e140569718f870602e457684709016e2bb5868280ad49ca310100d595118aa2c068d088b860201529ba1e30481a13e2ac501c0d29d1d09d3206f3e6e9109f013e6c76890780a936221141c04e9b2d7222e16cca70b541c01723b742803009d366272c300d59afd7242012d487e3c282036a5ba383c180ad39f2f48740549f01091120aec4709908d0d4e74260a4100ad41f1c340405c88e1a0e1606e417ab5207075683a6084b00a93a1a6202805c80f59a31a06e457680b05034e6474e8ce00b519e34203c0569718f860a06acc8a74784014e6447230502ab2e2ac20100d6951931e281eb488ec0e01014e8bc665c981a9323212a301d9890d80d020284f88d1085016a4376a90580a545fb21e380549d0951a2802a4c8a9501e037603b5c30180b131cb148740df76d93a6340af3d7488d93075e9363444280b521e2d1c080db90e909a100ead16ebd006015a9394620200
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkedBlock exclusions 381667802 381924122 64 payload5=true := by decide +kernel
private theorem part5 : Covers exclusions 381667802 381924122 381924186 :=
  block_sound exclusions 381667802 381924122 64 payload5 (by decide) check5

private def payload6 : ℕ := 0xad2a2aa4a601d6911d81c0406a4b86e4c9607623c26268704b3121b01a080db8eecc8a0802d486ed520b054a8bf643c702ad41e223e200559cfd7980a02c4688bcb030375fbe5488d00b31212c4e6805f7cd921d2c02fbb6eaca8903565c6467c680b321faa36502d5a2dd7a00c0ad497c7c90e016e03f628d081bb0dcac2c3c0d894f59211402ccb70bcf0501722bb4238481b715dac34140d6a0d9a1d2002a5176ac80d01468445c30101beddb3254400579cf1814141a74d989cb0c0579f374884f81beedba9404c0549b1108a0e069cf82ac88905665b8569c600bb11c24463c0549b0d499260eb507c70d02014e8414e40680b52dd1c1e0c0d69cf97a43a06c4c6eb560f017203d668c682b1220af263005e7cd960d16029ca92c070a095a5c63e18282ab41d3042580cf9d1d7274a02d4580ad006015683b4e94b03ad223b0380805a8cf1a101e06dc87299093074e7c34854080b711cb5503415998e898d060a8d080c179b09566be6698c81a73249526200588d117960602c4c7aa098901427c46884281
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkedBlock exclusions 381667802 381924186 64 payload6=true := by decide +kernel
private theorem part6 : Covers exclusions 381667802 381924186 381924250 :=
  block_sound exclusions 381667802 381924186 64 payload6 (by decide) check6

private def payload7 : ℕ := 0xb90df9712200d69ee5a080806b4e80a0603036e33e3448500baf1dae5a900519f09a1e1e06b4a86b95a1035a54266a4d02b70ddb51c0c0df76e52a00602d4878b4703016253e6288300ab263ac3e040519d1d60506029cc90a4681014e6492a4c402ad41e9f3a5c05898f5413120ae4370d131101426c95c48305beedbab2a2415c8af0a940e02d47802c509016a3c01824284bafdf2a44680d79714a8d0a02fbe6c90e96037de394c1c282ab2e3233e340dc8aed08e120adc576b0d0505762b83238600a33a4992828357a0e950c0c02c4a7ac908a036663a2634200b715d2d4e6805e7cdd2213e0a8ce90a878101528bb5640681a92a424463405f6ed992a2006dc97074d0d01467446e80a80a92e2ad50242d69af999c3002a527868684015a73e5e90e82ad35f3414140558f19ba11a029d270c169d05721bf2e24400ad3dcb410100569d0140c0602ad074c109605626375ab0781a33e1343c3c056950d72b4202f3e6cb068b036e1bb6a38180ad2a0b830241d39f0d21504027ce8eb93a5036a2c05680301
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkedBlock exclusions 381667802 381924250 64 payload7=true := by decide +kernel
private theorem part7 : Covers exclusions 381667802 381924250 381924314 :=
  block_sound exclusions 381667802 381924250 64 payload7 (by decide) check7

private def payload8 : ℕ := 0xb911d31380805d80ed70c0806a4b8cacf9d137213d5c74b80ab1e337423415d8ae0b93120eb4b8c7c3840152548545c581b909e2e44200d697155190a06ec472a460503467c26878782ad2a1ae568415893016a02612bc98abcb81016a6363420283b719f1a24280dd78ed72d4806ac98eb0f820179eba4858700a7324291a08054a2f13972c12fbb729500303724364258800b52dd1c1e1005b8ced220160e8ce8eb0283035a83c447c402ab39faf30141519f098a54602e45785c90601721b86898881ab321af240c05a92ed41e0602ec272c080701525465e90500a941e3134142509f1d3920202bcb8a546850379cb668a0403b521f8f0a0c05996e179e0a0af3970d4a8c015a7404e50400a33a42a1e08054a2ed5901a0abd074a8606037623756487809d364b3508c05b8ae96a73406e47708c48301426496c60b01bb01dae181005495212231a06c4784ad503016a1c25888080a33a23740540d4a4f0b940202ad17814101017213c5c88400ad2e2aa321405d88e548c0a02ac78cdd08d03624415e4c602
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkedBlock exclusions 381667802 381924314 64 payload8=true := by decide +kernel
private theorem part8 : Covers exclusions 381667802 381924314 381924378 :=
  block_sound exclusions 381667802 381924314 64 payload8 (by decide) check8

private def payload9 : ℕ := 0xad263aa421c2d6a0f8e1a0602b4e78b5424015a6bf5c58880a34222e16242da92f519b1806c4c78a8b81014e74260a4181ad3611312141d69ef93110e02c4982a4b0d01664bd5c64804a949e1728080dc88e989c0406e4278b9108055a4476070180b51212a403005595193224012cc486c0683016253b6a48780af262af2e0804f9b1d7ae1212cc682a0c120175e3b5cb5202bb0db303a2405898e58a43a0ef3e6ea10870b6e23e5e24401beedca5400c15a90f168e060ac4a7cc510605564c7587c101bcf5d242c380da8b0509c0a02acd7ec4e0a07722ba5664700a332525425005a96e8e0f0806d4b6ea4d91136a53a4e14080b915e15281c151a11170c06028cf84c52a303427c74e48100af2e2951a1415a96e131e1402bcf768848501761396040381bcfdb95101404f9d291182802ec5706470c05529385c80803af41d2a181815a90fc7850606ccc744c6840579cb86a54601b525ea3363005c88f149a1c029ce84c14830152548488c682ad45cab304805a870962204028ce88dd015055293c2e50100
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkedBlock exclusions 381667802 381924378 64 payload9=true := by decide +kernel
private theorem part9 : Covers exclusions 381667802 381924378 381924442 :=
  block_sound exclusions 381667802 381924378 64 payload9 (by decide) check9

private def payload10 : ℕ := 0xb52dc263c281579eed1090a0aa4d888450707761385e7c881b31dfae201c05b86ed6aa4a02fbb7295004016a43c5a38200a74202a4a783519b1991b2e128ce8eb0284016a4bd466c602b131e2a2e080559afd4a84602b507c70d03035a73c5aa1201ad35fae2c440d5a0e98212c0e7cb94cd59705625bb5e9c300a3324ad4854053991d3a3380ea4b8cb0e8b01624c15258681a73e1a42a0c0569718f87080aa4e84990970d5e5435c84f04ad223b0380c0d69af9a090e02ad07c88f930b662436034181b129db5243c0d7931579704069517ec878e07663415060901b915cac42342dd86d981d1206f3d7490b0e05623455238300ab41da84c1c057a4d8d110a0ee486c84b10057603a5aa8980ab1e338326005a94e93850402f386cd149401525484c74d80b521ea84a3405199292a12806b4e80a060401566435e48182b525da83c0c15d84e58100e0aec270bcf9101528bc505c984b70ddb51c1004e9b31396180ed4b7098f0a035e7bb4424281a1365223214256990d4222c027ce9488c1403525c37264b04
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkedBlock exclusions 381667802 381924442 64 payload10=true := by decide +kernel
private theorem part10 : Covers exclusions 381667802 381924442 381924506 :=
  block_sound exclusions 381667802 381924442 64 payload10 (by decide) check10

private def payload11 : ℕ := 0xb11e12b54100d49f00f991602b4a88b9486036a43d5094682b131da93a7005d80f142412029d07ebd20f0146748543c180a53dfb550380da92e591b0a02fb76cc9510076e1bb6a38202b531b1a101425e7ce8e991e02fbb6ea5013076e23960ad40aa3324b03c2805a8efd09c1402fbb72a488d017ddb94a80201b521e2d1c100d5a2f02830202b50769ce13015e5bf60bc880a9223b7142405898f15170406fb76cd11860179f365834583ad3df26221c155990d7920802d4976a0f04013e7475c9d283b329bad564c05199256a42a06b488ec0e0305760bb4a60080bce5b34502025a90fc7850802c4a76d490f05722bc2c4c302af41d940e1425a8ef16261802b4d7cd0487036e13e6674680b131ea826241d5a2e169e2a2a9cf80b521409723b846242009f365282c1c0588f14b962026dc4806078701623c256a8200b11a2a91c180d695117290c02e4574acc8e054664a4a84a02b70ddb51a200558f19c193006d4a749c282034a7bf6aa0700ab3dcae587405a90f54251a06a5074d4d90095a7405030201
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkedBlock exclusions 381667802 381924506 64 payload11=true := by decide +kernel
private theorem part11 : Covers exclusions 381667802 381924506 381924570 :=
  block_sound exclusions 381667802 381924506 64 payload11 (by decide) check11

private def payload12 : ℕ := 0xb90dc344c441d98b110190a06e407e99223016a6362e48700a73a13052100d3a2f9725120684f8e9c903016a3bf4830400ab2e3243c38054971d4930c029517ebd2910f6e1bb6a34402ad223b0381005d8ae0c8e180ef3b70ad19601662436034200b711cb5503425898ed49d3806dc47cb8d12014e83f5e90781b51212b2a40054a6d94211a168ce88dd08701663bf5c40382b50e12c440c054a0ed9120e02a52785ca0301568bc0a0c100a949e1a1a101d1992581e1406d477e84e0a037ddb95244681b91dc22283405c86fcb89100eb4f72d0404075a83b4e70981b51deb0261c04f992d5a710028d088b8604017dbb6688c301a941e30326045d82ed2980402cc68680606015e8b9403c500b331ba83238055931d61f0602a537444406014e6485234180bcedcad221c0559edd9a83a029d08494488016e3bb3228203b31622032140549f010911212d4778b130c036e13b6a88080a745f2e4a2405d7ef9522340ea527684907015683b5098382b12e01b141404f9b294160e06ec074b5513056e240303c381
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkedBlock exclusions 381667802 381924570 64 payload12=true := by decide +kernel
private theorem part12 : Covers exclusions 381667802 381924570 381924634 :=
  block_sound exclusions 381667802 381924570 64 payload12 (by decide) check12

private def payload13 : ℕ := 0xb911d2d407c055951192614068d080c9611017de3a2e28481b915c2a4e7805a90fc70b1002a4e7eccd8a016a2435038480b529d270a0c0598cfd9141e16dc276d5102037de375444580b715d3232480d4a4ed0920e0ac4880c8f99017203f4c91181b531b1724380d495197a4140eacf7ca4f0d01427c74e48181b919d2420140539f0d2150802a4b8ea498603467c55274700b325eab4848056911d81c08068ce90a8783054e6492e40080bef1d15222005d88dd5921e0e74d92cd42307529ba202c300a1363b1507005a890959520069cd8c88c0a014a8c05884880b51dfa1382815a87096220606bce7aa9418015293c2e50181ab45e0506080d6a0ed39c260abcb7ec179105524476e28482ad3609e1c1805e72dda24020284f8ab1407095e4c55e5c180ab321af241015a8ef58130e06a4a88bd72401662c05ea0900ab2a2324c2805a8ef181b2226fbc745c5090179fb64050400b709db44a6005998e501f1202acb8a9d29901529ba2220301a7324291a0c0db84edaa20402b507c70d04016e2ba6464900
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkedBlock exclusions 381667802 381924634 64 payload13=true := by decide +kernel
private theorem part13 : Covers exclusions 381667802 381924634 381924698 :=
  block_sound exclusions 381667802 381924634 64 payload13 (by decide) check13

private def payload14 : ℕ := 0xaf49b1a20280579b00f0a1202e437cac90801666374874e01a33a42a1e1005998e890f0c0684c94ad39e01565446498502bce5c34404405896e9a9f2806f3f6c80a08055e5c26244580b71dd292e480df78e8a901602ad072d0c8b014684064b0881ad49ca3101405b8900b920c02ad17814201016e33e3248800b5121a81c240da94e93850606d4c6c5c90e05624415e4c604bef1baa222c0d09f1d392060ad477e906080562440647cc81bce1b34541805c8cdd3a60202e486c8888901567be5278681b52dca43c1c3539924b9004029cf8690a84034a7c05cb1005a33e2a93a380cf9925c120202d497a8cd8c076263c545c180b715f272a2005a8af97ab3c02b5172acc12076a1c25888182bb05da4362005c86fca901402e4474c4e03054e6c64460501ab2e2ac201405c84f571d2e0ec4c78990810179cb76890100a1363382a3005c8aed08e1212ccc6e90e9c015e7bc3058400b331d121e1805a98d8b131c02d496cd470503528b66a64c06b12dd353e500598d0d00c0c0abd1728078a056e3ba525c900
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkedBlock exclusions 381667802 381924698 64 payload14=true := by decide +kernel
private theorem part14 : Covers exclusions 381667802 381924698 381924762 :=
  block_sound exclusions 381667802 381924698 64 payload14 (by decide) check14

private def payload15 : ℕ := 0xaf3601d202005896ed7a70c0edc774a4b1303427c74e48200bb05da5300c05898f13210406a4c82c9510036e2402c4c300ab3229d1e140da96e519f0202bd0764c709036663a243c302b531b16263815e7edca0f1802bcd807850903721be5648401a13a3b23e180519d2150f0806dc774a4b92056e4b83a5ca00b3121ae402c2da87096220802cca7898c89015293c2e50200ab45e0508080549cfd99b140ae3f7cc14a301565482e38680bce1b3452501d19b198223c02e476e94a1201568395eac305b719f1924400d8910191f320ae447890f9c01723374e98100bb09c2f3e441d59ef949e1a0afbc6ea880c017de3a2c38380beedca440600589700d890e02ac98eb0f840156645365c080a7324291a10054a2d97ac2a169cc925c802034e93f3e30380af45c221a2c0529d1d09f0c02a527674e06036a4b7647ce00b131e2a2e0c0db8ee94962602d457cbd59e036653b5268780b131e264208054990592a2002ec070b968701566453a3c280a749dae4468557a0ec98e1202d4484a900c076e3bb2e3c681
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkedBlock exclusions 381667802 381924762 64 payload15=true := by decide +kernel
private theorem part15 : Covers exclusions 381667802 381924762 381924826 :=
  block_sound exclusions 381667802 381924762 64 payload15 (by decide) check15

private def payload16 : ℕ := 0xb31603318280d4931d8a52e1a9cb946c98e015e8b84434582a53a3a13e1815a94e93850802a507cb890b03529b94854406ad2a3992a2c05992ed7232c02cc480dc70a01566435e48203a9320b2544015d82f0e1b3002acc8a74785056a5b9467c100b131c341c2405990fd49e1a029507ebd71c0d5e9363440502b71201626180dc86f9592100adc776645050146748543c202b709db5440c05099295a73c0af3f6e5078c0379cb86880882b915b32322805197296a53202bd072a5281017ddb94688a059f363b254680539f092231202ccb767cc92016653c4c64481a949e1728100d9910101e2c02bcb84c480c0176239522c500ab2a4171c340d29efdaa81c0e94c946ca0801525c65870a00af262af2e10056a4d9221382684f8aad49e017223c487ce01b71dc2c38400559914d970402bc68add10c01662c06630500bef1d161c1c0df76e52203006c4b806c48703564c7587c201a92e236343c054a0f97121602c4c78a8b83056e2be4e54402b3162212240057a2e110d160694e8e84f8603760bb486c402
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkedBlock exclusions 381667802 381924826 64 payload16=true := by decide +kernel
private theorem part16 : Covers exclusions 381667802 381924826 381924890 :=
  block_sound exclusions 381667802 381924826 64 payload16 (by decide) check16

private def payload17 : ℕ := 0xab45bae443405998e898d0a06dc97080589035a9365270100b911e273a0805b88e9a240402cc580cc60a055283b6448383a53251c22200d98ef17ac1606e456ec0e8b01720be5e58300a92e2af4c4005b8ee14a53602f396ed1203014e5ca364c701b529c29485045b8ae1a911a32d4a749c284035e6c03a40402b525f201c34056951cc951606c497cc15a301722386674a80b31a1a018181d7a2e500f140ecc8807cf18015683a5e94300b91db292e2805898e1a0e1206cc87ea4f0d03567b766a0e83bcfdb941e30155931d78e1602cc58880c85076e3bb3228281af41ca94a0805b84edaa20606dc97074b94055a8b95660904b50e12c441015996d96a90e028cb94b529903567b76a7cf01a33a238361c04f9b1d92a3406ad07a95097015e4c1726c880a336330447815c8edd294240a9ce80d12a4015e5c26240601b331d131a1405b92e100b1202aca90605880d4a64a3650401a92e32c38500d793157970806fbc7458707054a64a3844400b31de2f582c056a4d949c0202e44789ce81016e23a6890080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkedBlock exclusions 381667802 381924890 64 payload17=true := by decide +kernel
private theorem part17 : Covers exclusions 381667802 381924890 381924954 :=
  block_sound exclusions 381667802 381924890 64 payload17 (by decide) check17

private def payload18 : ℕ := 0xab3df293c341dd82ed2980802bc982e4d91054e7c34854203ad49c24281c0d898dda1b2c027cc92e0903017deb8485c480a941eb022240d3a10529c2602fbc745488807623445e58280b50603548380539924b0f1c0294c947088805663bc5eb0582ad49b2938080dc88f139d0406dc474d1202036263c4c84180af39eaa50601d39728d931c0adc66ecc890015a5c63e1c280b905f2f2c180d39911aa53402dc770a529b0379cb76890181b325dae46581598901b8e140ac4980b50130b529b65640080bb05e1c366015a92f900e1a06dc7765890801662c06288e00b911c333a540de7ed9014100ee417ab111e01664403e78c01ab41d2f4a180da96e8e0f0a02bce7e80c8f016e13b6a88182a53251c202c05b8ae9919240ebcb88a8a0701722b66464502a32e52d4a6415d86dd71e0e02bcb80d4b0a0d3e6c764a8d029f3a524141805996ecf99240aad272a4a01015a9384850380a741fac50240519d11c1b0e06dc57aa8e87015283d6044480a732497200c0529928d94100a8ce90a0b95014e7406895201
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkedBlock exclusions 381667802 381924954 64 payload18=true := by decide +kernel
private theorem part18 : Covers exclusions 381667802 381924954 381925018 :=
  block_sound exclusions 381667802 381924954 64 payload18 (by decide) check18

private def payload19 : ℕ := 0xab45e05080c0d89ae91931002dc676a088b015a7405030280a13e2ac487c0dc80f1a982202ad16ebd00703627394c54881af35fa43c2c05c86fcb8b0202b4d80ac50901723374e98181ab3229b2e0c05b8af551d0e0a94f84b1388015e73864b0600a92e1b932582d19d214172a0ae476e85007013e6497048181bef5c242e240db84edaa208029d08294e130352743427c400b11a22f2c140d892fd6a730029cc925878e03721bf2a40503b325eae32402dc8add81d160ae417cbcb0605525c55e98802b131e26420c0de72dda24060a84d8ce0a8c076e3376644801ad41da92c50054a6d959004029cc88d529a036a4be4038682bef1d161c182d892f982b460ae4470cce9505624425094d15ab361981c240d69af1a9c0c02ad074bd286056e3bb2c484019f3a3315c6c0549d1070a1016a4b8e9500c01568bc0a10180a13a3b14a5005a890d40e120ed4b747078503427c55890f80ab35fa9508c255a2dd7a00e02c4e7298a91017603c5280d80ab49ca9280805d82f101a1202e466e9d3030146744706c382
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkedBlock exclusions 381667802 381925018 64 payload19=true := by decide +kernel
private theorem part19 : Covers exclusions 381667802 381925018 381925082 :=
  block_sound exclusions 381667802 381925018 64 payload19 (by decide) check19

private def payload20 : ℕ := 0xb91dc23121405b92e0e97280ebce7e80c1111666384870580b11e12b541405e74e58242406b527280d81015e7b85299181a749ea950380559520b8e1a0e94d908c8890379cb76890200b515f324e240589ce5315220ac4980bcd1701721bf2e2c100ad41c304474057a0d98992402e4078d4c1103664404854687bb05da530101539d153971e02d478030501017ddb94a80280b521e2d1c140578f15a950c02ec370a519f014a7c2589c401a9360aa486c053a4fcf8c0e0ec4688bcb0505723b74280381a7324961e38156951948a0e02f3d6eb078a016e2b96498a00bef1b2b2e18055a4e8e9b0c02c497eb5398035264164a8803ad41ea332480549efd29f1c02d4b728cf83017ddb74c88e00a93a20e161805a8b015a00e02ec57068101015e6c03c28483b5120322820056a0ed4962806a536cac8020379f385264386a13252b4e781db8eecb12100acc580c511c0552641688c300bce9cb04848054a4e15a24202bcf70a5323017de3a2a40583b52dd1c1e141529b211911202b52728c40507525c74a80601
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check20 : checkedBlock exclusions 381667802 381925082 64 payload20=true := by decide +kernel
private theorem part20 : Covers exclusions 381667802 381925082 381925146 :=
  block_sound exclusions 381667802 381925082 64 payload20 (by decide) check20

private def payload21 : ℕ := 0xb51602b401c154a4e1720201694f88a500b033e6497048200b71dd9914141db8af54201c16c4a7cc51070156548284c881a73a13052140588f14b962202ccb6ec4e06015a543687ca00ad49ca036080598efd5a22a027cd8ec951a074e7c2488c483b131e2642100588f095aa0a06e4570b90080d664404078b03b1160b83228053a4f54a81c067ce8cdcf8a01761375e88d00bce5bb448100da8af99271206bc98abcb8407627384c70400b51e00c140805b8ced4101802b526ca4e03017223c4e74180b711d34480c0529f09627100a9ce8a9cb8f03624bd6a94d81b711f2f160405a90f168e0a06bc78ad4a8603761b8528cf81b709db54410153a10178e1802ec074c1217015a73f5090588b125fad4e6015c80fd3244612acc86bc905016253c6848080b715cb24c500df78d95970c06cc780a0f8801565c64878704a92e3a926182529f114a01602a4f7e94f8e036a5b9467c181beedba644700d39924b900802aca9050991015a545509c600b911cab54982da8901914100684e8ec8f86075e8395294180
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check21 : checkedBlock exclusions 381667802 381925146 64 payload21=true := by decide +kernel
private theorem part21 : Covers exclusions 381667802 381925146 381925210 :=
  block_sound exclusions 381667802 381925146 64 payload21 (by decide) check21

private def payload22 : ℕ := 0xa94db2b200c05b8eecc0e0402dc6788cd0c015e7396a94600a34222e18140d2a10d52416029cb94708070d79f3a3e3c301b919ba74c100d59914d970802e407eb0d8e034e7c15644485b50a0363a500d59520a13220a9cd8c8ca01015a83e38682809f324b824100d09d218972a2abd072a5283054e8c04668900b515f2f56782539d098290a06c478a5cb1103569395250180ad2a1b43e500dc8af0b920e02cc77ead11503623c53054800ab49d211618056911d81c0a02cc97e78b90016a2be649c482b3121b01a140588b05c191406bc98e8088f053e7466e7c501ab49caa0c0405499152a03c16b4b8c74b910f625ba6a7ca04b139c2638200d59cf1a242602dc47cbc582015a9365270181b911e273a0c0db88e9a240606c4e7290e0101526c15490d82a72e51b26381d4a6dd48b12027cd90d0889016a53a4e14203a33e31f341805894f1a1204029d080bc70c03468445c30280af2e1303224058910191f3212f3e747c786016e3bb3038080b525da83c140dc80fd61b1c02fbb6e9911c056a1406c74a00
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check22 : checkedBlock exclusions 381667802 381925210 64 payload22=true := by decide +kernel
private theorem part22 : Covers exclusions 381667802 381925210 381925274 :=
  block_sound exclusions 381667802 381925210 64 payload22 (by decide) check22

private def payload23 : ℕ := 0x9f3252c52740d29d1d01f2a02c4c7c8cb9309761395e70984a94dba91624155a0f158b1202aca905c70d09467c63e68302bef1ba4440405d8ae0d0302028d088b860505527be6250481b51dd325420054a6d95900606e447aa090e01722bc2c4c380a545f334a800549d053223a02b5076a8b0601528ba5c8c580a736323280805d88e548b121aacc8a6cb84036a5ba383c283af39fa0323c1d894f98a20e0a94c947080b074e74260a4282ad41f1c34140d996dd89c0c0ab4a86d0f9405722b76070a00a74602334480d98b0198c121a7ce949050607626ba4260a80b71db313618056a4e12140e0e9cf8690a85016a5b9467c200b11e2982a400d5a4e908b0c06ad272a8302016e03f648c680b915d9d3260059890d80d0a06c4e7098e08055e83a5430382b719da820301598f0149e1206e44789ce83053e64a58a4e80b139ca4380805a90f951d161eace78d1213036e23e5e2c101ad2a137322805c82f97960c0ea4b8abd310077613d2c1c300af41baa505805d80e98242e0aa4f7cc4a0901526c3506c980
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check23 : checkedBlock exclusions 381667802 381925274 64 payload23=true := by decide +kernel
private theorem part23 : Covers exclusions 381667802 381925274 381925338 :=
  block_sound exclusions 381667802 381925274 64 payload23 (by decide) check23

private def payload24 : ℕ := 0xbaf9eb054340549511ba20402dc870a1006036e13b6a88203ad3222528400559d08c171406ec5705890f01569b63868480a74212516040588b09aa32202e476ca4b890d6253f5658a80a93dfa9202005996ecf992412fbc6e9110201762b8340c100af35d324e840569afd5a4160284e9468a8a01529b65640182000000000000519d2150f0a02ec2786ca81016e2b86a4c384a5421aa482c15a8ee992a1006d4774d0f9b115a9365270200b911e273a1005b88e9a240802ad27298f89015e6ba66a4900a945d2e462c0d39b191940406c468aa470701525c558a8580a941f2e242c2509f156243e0edc180a909501568b75e80383b91dc20361c05d80f14a0360ee437e5c58301760bc4068483bb11b274c6005c8300d150c02c478a60a90055693a422c302b135d2130540db8ed989b0c06d4872d4f06014e7c34854281b52dca33e100db90e14200c02c4986809900d569395418101ab3a1182e2805c8aece993006d4180d520e07525446e88080af41ca94a100579b00d172c0adc97074b94096e239689d007
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check24 : checkedBlock exclusions 381667802 381925338 64 payload24=true := by decide +kernel
private theorem part24 : Covers exclusions 381667802 381925338 381925402 :=
  block_sound exclusions 381667802 381925338 64 payload24 (by decide) check24

private def payload25 : ℕ := 0xb90601a2a1815892f982b4612e4470cce95096a5b85050100ad36113140405b88f978b0602d4878b4705075e3c56a54303b516120203c0509b1d8aa2a429cc90a46850356742305c502a945cb14a540d69afd7171e029d08494582015283e5489000b129e34240c05699112942006aca905c80601762b82c48781ab49ca9281005f6ed9a230e02acf6ed5195014a7474c3c600b129fab2c540d3a4e1aa51802a4e8838586077de374888101bb09e1b2a080559b017101002b4d7ead20b034274a3454501b725c2016242509f119a5140295182a4406016e4b93844800af3dda12848056a0ed5160c0ad4384b1105015a939406c180a949e17281405c88e989c0a02dc472d529e01569394c7c481af35d3352480d88f0589e3202c4e7098d9119623455238381ad2a22e521c0569d0140c0a0eec56c90a8f016e0c05484a81b325dae465825c8ee101b0e06c4d7484c15056a3c01828180ad3602b14241dd88d93a63006e418068a8603564c7587c280a53e12c4e201da96e14140202dc07ec918d05528b96294a80
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check25 : checkedBlock exclusions 381667802 381925402 64 payload25=true := by decide +kernel
private theorem part25 : Covers exclusions 381667802 381925402 381925466 :=
  block_sound exclusions 381667802 381925402 64 payload25 (by decide) check25

private def payload26 : ℕ := 0xb11e0b13c64157911d51d2202cc77cc139503567423258400a92e3a9261c055a4e55060602ec5706820101527be5888d80bef9c9a2c504569af5a931606b4d844c502016e33b5040603ab3df26445c0d89700b962602ac98eb0f8505627394870180b52dc2828080d79af96220c06cc8808cc15017de3a2c34480ab2e1af508c05a8b090101e06d487e385090d5a6444a50802bb01d30485c1dd8ae0b121e0ab4d7eb8b8f034e8424a2c101b71dd981c0c056a2d979a2802c4a7eacb1505565482e40301bee5c32345005d82e968d1402a53708501201567b76a8ca81a53a3a61e300d98d0d00c0e029d270d528c034e6492e40203a33a42a1e14154a6e88880e02acd80b880803762b8323c4009d364b3508c2d5971919e301e84f88cd28a037603b5c2c500b725c9c22400d79eed0942406bcc80ad31a016a1c25888281ad49ca0360c0d98ef98272a02b5076a0d9001665bb4250480b71dc294a6c25898e97241e02c4782c4f1903723b8406c382ad35eb5262c054a6d95900802b5070c111d07567be4c88b80
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check26 : checkedBlock exclusions 381667802 381925466 64 payload26=true := by decide +kernel
private theorem part26 : Covers exclusions 381667802 381925466 381925530 :=
  block_sound exclusions 381667802 381925466 64 payload26 (by decide) check26

private def payload27 : ℕ := 0xbcedc2c36600d3a30119a240ee437ab0989013e6c95a80d81a941e313418054911d8ac2602c4584dcc8e03722bc2e48383b31df304e5415497156a81402bd06ebcb81016a4be4040300bb15c1a08080509d19a9f1822bc88ea8e910379e394e8cb00af261b6363c054971d4930e06ad272a830303760bb4a58808a93df2c446c0d39d116200e1adc57ca088b0d527405a98500b711f2f160c15d86e9320223ea537440587015a83c466cd00ab49b2b4204054971d2a018129cd88ad22215664404660a81bef1d161a240d09f1d3901c02a507ca9120056253c6848182b32dda0323405b82f5a203602bcb84c0c8907721bf2e2c200bce9c331c1805b8eecc0e0606b516cbcd1403565c16699100b11a134223805f72e191a2806a4a909ce89014e6c64650180ab3602e202014f9925c12080edc570d488f0179db8586cc00a13e2334a2815898f15170a027cd92b501b016a3c01824300a73e0284e900588b09b991c02b527280d83055293c2e50282a536236384405b88e5aa53c0ae45768468b0179eb94c90300
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check27 : checkedBlock exclusions 381667802 381925530 64 payload27=true := by decide +kernel
private theorem part27 : Covers exclusions 381667802 381925530 381925594 :=
  block_sound exclusions 381667802 381925530 64 payload27 (by decide) check27

private def payload28 : ℕ := 0xb331d121e1c0d399214180402dc47cbc584016a43c5a38284af1e2b52a1825b8ae1a911e0abce76b929001526c15490d84b131e2a2e141559b091181206d478030486054e7c0509d202b712017241c05894f1a120802dc572c931409721bd584c481af41baf2e08054a0f189a0c06ec17694c05015a83d4664904af223aa3a4415a96e519f080ead17674b8c0179c3668a8380b525f2020180dd8ae0d040406a4f7cb111b056e2be503c700a92a237440c05e7edca101202bd072a521800000000000000a949d9d381c04f99296293a0ead26cad0820179d396090904ad49ca0361005991011982a0afbc745868905624434c90580a3323b44c4c05f78dd2220602bd06ea941607525484c74d85a93df3128241d69d0140b140284f8e9c80e036e3bb3038182ad45b2f345015996ed0191a06dc17ad101b036663a243c380b32de172a04054a2e58224002a516cd4c980f56645365c203ab2e0b34c880d88d09a111c06bce70c960c094e6485060080ab361223024056a0f8e1a0a0eec57064788055e73f3e68800
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check28 : checkedBlock exclusions 381667802 381925594 64 payload28=true := by decide +kernel
private theorem part28 : Covers exclusions 381667802 381925594 381925658 :=
  block_sound exclusions 381667802 381925594 64 payload28 (by decide) check28

private def payload29 : ℕ := 0xaf2a1ad4c240da8d0111f2a02ad272a8304014a7c2569cf80bb09e1b2a0c0d5a2e54a82616ccc744878705665bc2e54101a945cb0448015797149912002e44789ce840742747647c380b139ca438100579ae99a9240e9cc90a0c0203565456264300b32dd2b3250054971562a160ebce7e7cd1005427c83a60400b70602a42541dc86f5613120ae477080d87075283c6268302a9223b1584c15b8eecc0e0802c4a78d090403720c03454303a1365223218057a0dd7970406d4b70a0a0301760bb4a60281ab45d2b140405c88dd82a3842c4e7464a8b015a4475e84480a93a1a526440559520a132212dc276d5105016e13e6674685b715f281e380d3a10928b0602f3f6e50809035e8395290c01a53a3a13e1c054a4ece9c0e06b50788cd9a05625bf4a60300bb01e2b346405e78e54232602dc570b94a5115e5435a98480af3dcad4024055932151f1e02fbc6e9110303529ba2224080b705eb4406c158930179a2e12ccb785ca820179d386638302ad41c2e542405c8af0b130e0ecc87e9911701623426844702
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check29 : checkedBlock exclusions 381667802 381925658 64 payload29=true := by decide +kernel
private theorem part29 : Covers exclusions 381667802 381925658 381925722 :=
  block_sound exclusions 381667802 381925658 64 payload29 (by decide) check29

private def payload30 : ℕ := 0xbcf1ca944180da94e14223c02c4b7e94c06057603c5668c82b139ca534180d29d1d30f180ebca86b5309055e7b95a80482af41d940e1805a92e17a730069cc925c805014e6c15eb8400ad45b2d3e3c5d2a0fd7ae381ed468088f95034664b3c6c980a53e12b4e7c0d990fd3222e0abcf7684a1207526426874a86ab36199162015b88f978b080abcb8a4c890037223a6270283af3dda2140405b8eecc0d10028ce8ea12931b623c16278c83bce5bb44814054990972c1202b4a88b9487076e2402e48382b52dca43c20051a11170b1402ec47480901015e73a62a8f00ad36113101c3569b0898a0602ad174ac502015e8b9403c505b901fac36382509b291190c06f386cd1507056a5b85050181a7363232810054a2e58a52a0edc57ca078e056273a3254581ad223af42240d49d0d2932206b4c8894a100779e395288300bb15c16243c1db92e100c02029d0849458303627394a68300b31dfab44542529d1d09f0e06c48869920b05627375464600b525c2f4e60054a6e88890402d467cc510c015a6bf5690583
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check30 : checkedBlock exclusions 381667802 381925722 64 payload30=true := by decide +kernel
private theorem part30 : Covers exclusions 381667802 381925722 381925786 :=
  block_sound exclusions 381667802 381925722 64 payload30 (by decide) check30

private def payload31 : ℕ := 0xb921b982e040579afd19f1406a4a8ac930f036a2435038485ab2e2ac1c34055a4dd5201802e417cbcb07015e5c52a30580b725c2018080db8cd96a7484674c96dd006015e7b6628c980b919ba74c1405d82d98a43c2ed4a70a111e036a4b85e9cc02a52e4b04a5815a8cf98a2180ad487e3c301016634340303839f324b82414057a0eca070c06ad074bd287015a8b94c88f00af35f29488c0549511ba20802b4e76b968b0d529ba202c305a33259e364c0d39b1539e3a02bcf768850201627394870202af3202b4c681d898f13210a0295082c4b8d01665ba5664a02ad41da836401d49efd4191602fbc6e9110401762b83410180bb11d20240805e72dda240a06a4c84b960903529b65640203b531b1a101805a96e521e1006dc67c64a08016e03e68a0f81af39d3154780da96e1414060ab4d844c50303568ba5628101af35fa33e2805495159261e02b488ebd08905467475818080af261305c7435c8ed94961a02bd07648801016e4b84030100a742125160c154a0f9522400e9ce86bd19d074a747427c382
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check31 : checkedBlock exclusions 381667802 381925786 64 payload31=true := by decide +kernel
private theorem part31 : Covers exclusions 381667802 381925786 381925850 :=
  block_sound exclusions 381667802 381925786 64 payload31 (by decide) check31

private theorem group0_0 : Covers exclusions 381667802 381923802 381923930 :=
  join_cover exclusions 381667802 381923802 381923866 381923930 part0 part1

private theorem group0_1 : Covers exclusions 381667802 381923930 381924058 :=
  join_cover exclusions 381667802 381923930 381923994 381924058 part2 part3

private theorem group0_2 : Covers exclusions 381667802 381924058 381924186 :=
  join_cover exclusions 381667802 381924058 381924122 381924186 part4 part5

private theorem group0_3 : Covers exclusions 381667802 381924186 381924314 :=
  join_cover exclusions 381667802 381924186 381924250 381924314 part6 part7

private theorem group0_4 : Covers exclusions 381667802 381924314 381924442 :=
  join_cover exclusions 381667802 381924314 381924378 381924442 part8 part9

private theorem group0_5 : Covers exclusions 381667802 381924442 381924570 :=
  join_cover exclusions 381667802 381924442 381924506 381924570 part10 part11

private theorem group0_6 : Covers exclusions 381667802 381924570 381924698 :=
  join_cover exclusions 381667802 381924570 381924634 381924698 part12 part13

private theorem group0_7 : Covers exclusions 381667802 381924698 381924826 :=
  join_cover exclusions 381667802 381924698 381924762 381924826 part14 part15

private theorem group0_8 : Covers exclusions 381667802 381924826 381924954 :=
  join_cover exclusions 381667802 381924826 381924890 381924954 part16 part17

private theorem group0_9 : Covers exclusions 381667802 381924954 381925082 :=
  join_cover exclusions 381667802 381924954 381925018 381925082 part18 part19

private theorem group0_10 : Covers exclusions 381667802 381925082 381925210 :=
  join_cover exclusions 381667802 381925082 381925146 381925210 part20 part21

private theorem group0_11 : Covers exclusions 381667802 381925210 381925338 :=
  join_cover exclusions 381667802 381925210 381925274 381925338 part22 part23

private theorem group0_12 : Covers exclusions 381667802 381925338 381925466 :=
  join_cover exclusions 381667802 381925338 381925402 381925466 part24 part25

private theorem group0_13 : Covers exclusions 381667802 381925466 381925594 :=
  join_cover exclusions 381667802 381925466 381925530 381925594 part26 part27

private theorem group0_14 : Covers exclusions 381667802 381925594 381925722 :=
  join_cover exclusions 381667802 381925594 381925658 381925722 part28 part29

private theorem group0_15 : Covers exclusions 381667802 381925722 381925850 :=
  join_cover exclusions 381667802 381925722 381925786 381925850 part30 part31

private theorem group1_0 : Covers exclusions 381667802 381923802 381924058 :=
  join_cover exclusions 381667802 381923802 381923930 381924058 group0_0 group0_1

private theorem group1_1 : Covers exclusions 381667802 381924058 381924314 :=
  join_cover exclusions 381667802 381924058 381924186 381924314 group0_2 group0_3

private theorem group1_2 : Covers exclusions 381667802 381924314 381924570 :=
  join_cover exclusions 381667802 381924314 381924442 381924570 group0_4 group0_5

private theorem group1_3 : Covers exclusions 381667802 381924570 381924826 :=
  join_cover exclusions 381667802 381924570 381924698 381924826 group0_6 group0_7

private theorem group1_4 : Covers exclusions 381667802 381924826 381925082 :=
  join_cover exclusions 381667802 381924826 381924954 381925082 group0_8 group0_9

private theorem group1_5 : Covers exclusions 381667802 381925082 381925338 :=
  join_cover exclusions 381667802 381925082 381925210 381925338 group0_10 group0_11

private theorem group1_6 : Covers exclusions 381667802 381925338 381925594 :=
  join_cover exclusions 381667802 381925338 381925466 381925594 group0_12 group0_13

private theorem group1_7 : Covers exclusions 381667802 381925594 381925850 :=
  join_cover exclusions 381667802 381925594 381925722 381925850 group0_14 group0_15

private theorem group2_0 : Covers exclusions 381667802 381923802 381924314 :=
  join_cover exclusions 381667802 381923802 381924058 381924314 group1_0 group1_1

private theorem group2_1 : Covers exclusions 381667802 381924314 381924826 :=
  join_cover exclusions 381667802 381924314 381924570 381924826 group1_2 group1_3

private theorem group2_2 : Covers exclusions 381667802 381924826 381925338 :=
  join_cover exclusions 381667802 381924826 381925082 381925338 group1_4 group1_5

private theorem group2_3 : Covers exclusions 381667802 381925338 381925850 :=
  join_cover exclusions 381667802 381925338 381925594 381925850 group1_6 group1_7

private theorem group3_0 : Covers exclusions 381667802 381923802 381924826 :=
  join_cover exclusions 381667802 381923802 381924314 381924826 group2_0 group2_1

private theorem group3_1 : Covers exclusions 381667802 381924826 381925850 :=
  join_cover exclusions 381667802 381924826 381925338 381925850 group2_2 group2_3

private theorem group4_0 : Covers exclusions 381667802 381923802 381925850 :=
  join_cover exclusions 381667802 381923802 381924826 381925850 group3_0 group3_1

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro q lower upper outside
  exact group4_0 q lower upper outside

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := Tail88.answer
