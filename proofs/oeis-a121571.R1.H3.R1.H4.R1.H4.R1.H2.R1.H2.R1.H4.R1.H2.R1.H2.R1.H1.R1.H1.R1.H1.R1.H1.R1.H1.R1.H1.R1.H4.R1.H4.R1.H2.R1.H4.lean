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

private def payload0 : ℕ := 0xa53a1b738400d4a4d97a43806e467484e0f01721bf2e2c300af41d94101405f74e55a616067cd9488f9c017de365654800b50a0ad524c0dc84fd1160602acb86c541d01527441c28482ad3609d22301cf9925c120c0e84f8ab931203528b96480202b32dda128280589ad969918029cc88e4684016a2be649c503b8fde34520c0dd88d96140802ccc6c9d10501721bf2c34403a745db342401579714a12060af3b74a8c8f036a3bc5e84181ab35e315e101d6a0f52140606ad36c74a8f05529395e64882b529bad304405397199a72e06ec57068301015a4476070380a74202e305415d7eed7a20406cc486c0687015e5c454488019f364324464157951511e2402e417ca52a0096e3b95864180af2a1ab5260bd59b0519d2602aca906060503761b66264b04ad49c2424400dd7cf1a1c18029c990d531c094a7436e70800a949b2f48700569718f88040294d8ea4d1005566453c10100bee9cab4c2c05a94e9387080eec56e78b90016a1415aa4980b715f272844151a11170c0e029ce88bc985034e6c54e88781
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkedBlock exclusions 381667802 381927898 64 payload0=true := by decide +kernel
private theorem part0 : Covers exclusions 381667802 381927898 381927962 :=
  block_sound exclusions 381667802 381927898 64 payload0 (by decide) check0

private def payload1 : ℕ := 0xad49ca0361805f7add3910602fbd7288b8e095e5c52848200beedca72e580d795058a8060694e86dce10055683a6428480ad39db52e5005e72d9a281206dc670c5095017dd395698582b901e35304435d8adcf17200ad4282b5493057233a4270781b51e00c14180529d20c932202b4d844070d093e6cb3a5c6809f364ad46240529f09627101ae427e88b0303565c362a0e81ad49ca3120c1509b257121002f3b749cf1001526c35454902ad223ab543005996ed0941406a526cb9401014e6447234201bcedd2a323c15a8ef17a1060aec46cb0a04037213f463c680b531b1a121405699017a83e1295080d0e0f014e5c6669cb82bb15c1a0c0805d88e149a2002dc37ab541f0b760376a7c803a73e1a42a1c05a94dd6982206cc68674d0e09723b74a54703af3dc2e421405893016213222d4878a9311095e6c03a3c600ab2a418181415a90ddaa4161ebca8a88f12037ddb94e5cb00af2a0b1500c05d80ed70c0e0eacd828ce9303526c43a6c284bce5b34502405890fda9b1012ebe78d0e0c035283d6044504
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkedBlock exclusions 381667802 381927962 64 payload1=true := by decide +kernel
private theorem part1 : Covers exclusions 381667802 381927962 381928026 :=
  block_sound exclusions 381667802 381927962 64 payload1 (by decide) check1

private def payload2 : ℕ := 0xad41da44610055931d61f0e02b52728c484014e6485234380b8fde3452100549ef9894140ee457860788015a7b96824181b51203140640d88f096a40a0e84f8ab1408016a3bc5e84200b529b30242c456a0f52140802bd26c58a83014a7c53e30080af2e29424100d5971919f1a1ec4b7e8cf0c016a2be649c4869f363b6364c0559b0911814029cd8aaca0d016e3386284a81b525ea51a301df76e54172602dc8748898f0146748543c380b909fa22c0c15c86e98a72602dc47cbc586016a4b66a34480b31a1223a6804f9b256a31206dc576ad09307665bb4250502a949b2e500805b850141f260284d92b89080379dba4e78801ab49bab2e20055a2f03850202dc572c93140d663c05278503a92e3284e5c1dd86ecb1002028ce90a4a0f0b5a83d4664906b909fa31e340d49d1068c0802ec074c8e0c0b4a8406870781b51602b401c3578f199190202ec470a4d10036a2406450406a94dba916281dc86e97a54602b4f72d0483016a2406280c80af2a2a23c48157a0ec90e1a029ce8c60b8b01623445e58383
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkedBlock exclusions 381667802 381928026 64 payload2=true := by decide +kernel
private theorem part2 : Covers exclusions 381667802 381928026 381928090 :=
  block_sound exclusions 381667802 381928026 64 payload2 (by decide) check2

private def payload3 : ℕ := 0xbb0dd9620080df7cdd1941c2edc77660706035e4c55e5c380bb05cb03a340d2a3054890a12e427e88b0401466476e34509a736323281805d88e15171c027cc92e0906097ddb94a80383af2a1ad4c280579ee56a01402d4c6c6478b017de394c20280a94dd11140405c7ef1a290806c4e7460b010179db75e6c580bef5ba7220c1529f14f8c0402bcb8a5090405427c558a0401b51de2f42100d6990571e2c02b4c8894a8501526c44228400a32e4b6365c1db8ce18a12a0aa4a90a0d9201625bf4678601ad39e34323804f9b1db1b2606acd8488c0a034e6c55650681af2e0352c2c056a4d949c0c0edc87488a0b016253e5c9c080b71dcac32100589110f9e2002e4374c5393036e23e5e2c301b50e12c441c0598d0911d3406a52785ca0701568bc0e14100a949e1a1a1c254a4d97280406dc280a0f9303761bb2c40100b90df9426301db8eecc0e0c02f3f6e5080a01760b96074680b529bae28201d2a101a1c1e0a8cf84d0f0f0f5e3c66464100bb11c29344015b86eda8e0e0ea4e8834604034e7c34854382
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkedBlock exclusions 381667802 381928090 64 payload3=true := by decide +kernel
private theorem part3 : Covers exclusions 381667802 381928090 381928154 :=
  block_sound exclusions 381667802 381928090 64 payload3 (by decide) check3

private def payload4 : ℕ := 0xa945f203640056a2e559a1806fbc6e9110601762b83418180b725c1e32381dc90d8f1d1a16ebf76bd10305721bf2c38281a545e325a4405199257232e02ec172c0e8d055a83c447c480af2a0b33858053a2f97251416cc682a0d0c01565483030283af262af2e1c0d6a4e1212200eec17a70c8c017213f4458201ad39fa742740539b191940c06a5374445020171fbc68a4202b139d182c0805c88f919a0202bcf72b500a036a636323c581b529d270e140569718f880606d4778bd08405566453c10181bcedbaf362c0d88efd9284a0294f8a7c6020379cb860aca80ad223b038182d896fd19e180adc578a8f9601665bc3050600a93622114200d39b155941a0aa5172c90040752548506c901beedca82e4c15894f972704028ce90a8787054274a325c403b90dd314e4c1579701a961606d496cd4689053e74a482c080ad45cab343005795058a80802c48887cf10037deb74e40485b70a0283e4c15a87096220e06e437e58705015293c2e50381ad223af4228055931d7172c1274d92e4b88014e6492a4c480
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkedBlock exclusions 381667802 381928154 64 payload4=true := by decide +kernel
private theorem part4 : Covers exclusions 381667802 381928154 381928218 :=
  block_sound exclusions 381667802 381928154 64 payload4 (by decide) check4

private def payload5 : ℕ := 0xb331d111e34055990192836029d0849458601526425cb0501ad3dcb412100d19d24b9518067ce949058203527441e08080b131e2a2e1c0d2a30901f3046f3d72a10140b5e9362c54200ab35e315e140d4a2f901b200684d8ec930e01662c06634080bb09e1b2a18053a4f17992802dc96c98e08015e6414c80804bcf9d1e3204052a2f192d22068cc92b9197035e5454478903b31e0982e48057950599c2c06a5174b918b0d663415068601b915e15282005a8ee99a62c12bce7cacf97017223e4668100af3dcad40281569cfd3a13a06fbc729840505529ba2228101bb09e1b26484d799054970202f3b6ebcd8b054a6c74a78e05a73e1a13a400539f0951616027cd8ecd38c01468445c30383ad320ae3c5815699112950a0aec070d4d0c014a6c74c84700bce5c3056540d994e17a81402b4a8aad112016e2bc547cb01b32de1828300d49511ba20c02a4c84b960a015a7b96824200a33a4972a3004f9d2920b0402c4a7cb9382036263c545c380b12221f3c401519b198261622fbd6e9c88401566bc62bc280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkedBlock exclusions 381667802 381928218 64 payload5=true := by decide +kernel
private theorem part5 : Covers exclusions 381667802 381928218 381928282 :=
  block_sound exclusions 381667802 381928218 64 payload5 (by decide) check5

private def payload6 : ℕ := 0x9f364324464253952199b240694d8e9908e05624bf5c98e04b52dc2828180d695155a2240aa5172c52950d426c95c48403af45c212c340d4a2f51a01806ad1781c283017213c5c88481a949b2e500c0d69718f880802ec376588030179c375eb8d00b3161aa343805f7add391080adc96e7ce1501528be406c802a949d29424c0598b0198d0402bc78cc8c8301527be6068700bb05da5301c05b8900b911a029cc8e9d30101760b8589c480b515fab504405d84f0d950c069d278bcc94036e4b64c70401ad2a32732482d98d0541a180abcb88a0c96017223c4e743049d366272e142589700d142402ec272b900f01525493460680ab360a62c1405d84e58101002f396cd1409075e641525c100b911f2334080db83015212a1ab4e809ca09016a53a4e1c282bafddaf441005c86fcb8b0c0ebc984d150e036e0be686c785a72a43336480539f0d09d20069cf84a8b0b036a5b85050300ab2e1b150741db8af151f2c0accb7860a0c055e8b84258680a945ea34030053a4e96ac1802e4278b910901529365ca0180
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkedBlock exclusions 381667802 381928282 64 payload6=true := by decide +kernel
private theorem part6 : Covers exclusions 381667802 381928282 381928346 :=
  block_sound exclusions 381667802 381928282 64 payload6 (by decide) check6

private def payload7 : ℕ := 0xbb15c1a0c100569d01394120a7cd8ed8d930775fbb5e88202a136431463c0d7971151220128cf88b509901566406a74880b129f2e4e0c0519d2150f0e0ea4f808478d0156548302c500b329cb0481405b8ae58a54402bd17084b0d05623445c70600ad3df26222005c84f1722120aa526cb9403056663a223c682ab32032506c153a10928b0c0a94f82b939401568bc0e14181b525ea51e0405c86e99231602b4b8c7c40403761bb2c40181a94dca42a280598b0d51a1c06bd26c58a84056e4b73e70a81a7323a74c08054a4e94a12606bc88abd39a015e3c66464181a93df3034380dd82ed2980e06dc4805c88d0379f3a3c64101a9361a8383805a8afd5a82206dc972708900d663c1305c902b709db5441c05a8af9a922212ccc744870c01565c64c68980a53e29f180c0579cf959f2e0ac4b8068a1203427c83c5c080a92a49a30340d59b053160a06ec272c080803426c8628c780af320a92e080dd8ad92151e1adc2826c911015a7404e50481a73e12a2c2c15f7ae12161a02b4d844c50601663414a7c900
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkedBlock exclusions 381667802 381928346 64 payload7=true := by decide +kernel
private theorem part7 : Covers exclusions 381667802 381928346 381928410 :=
  block_sound exclusions 381667802 381928346 64 payload7 (by decide) check7

private def payload8 : ℕ := 0xb12dfa52c440569ef93101602acc8a78281016e13d5cb0581af41baf2e18055a4d96171602e467099215015a6415c78b03a5323b0467c0539b098264a0284d90c518f05663bf5c40400a73e0294e8c054a2e59200a02b4e78d0c8e074e7c1563c680a732497201c05a92f8f912002cc68294f9205467c460640809f3a524160c054991179e3002ad26cad08601527c0423c681ab2a41816280d994e58240a06dc572c52a2037203c6a5c985b11a22e38300d69ef93111006d497a9478201529365e90e04ad2e31f101015d86ecb10060af396ed1207014a7c15c9ca01ad35f34122005b92dcf9c2a0afba6cc8b0c015a5473058280a34222e181c257a2e10192802a4f7cc0d0e05760bb4a60382b7120172234153991d3a6040694d9074e1a015683b5098400ad49ca312101d4a6e888a0602e3f78d1484076273a3058180b915e181e201dd88e13211c02dc27ab960b01466c84a8ce90b12e01a28481509f20f170402a4a9268c0d0566341524c580ab2e326344c0d29f14f8c06069d17ea8e0d014e5c6669cb84
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkedBlock exclusions 381667802 381928410 64 payload8=true := by decide +kernel
private theorem part8 : Covers exclusions 381667802 381928410 381928474 :=
  block_sound exclusions 381667802 381928410 64 payload8 (by decide) check8

private def payload9 : ℕ := 0xbb05e9c32301d4a4ed09210029cc90a0c06037223d4880801b32dc30243c05e76e939e2012bcc82a4b8301568bc0e14200ab3229e0a08054a4d97280806d4878b468901761bb2c40200b11a1333a5c0d4a2d972b46029cd84c9394016e4365c08080ab3dcb446382d7a0dd7970c06e466e9d307015e3c66464200ad2a32916140559520a9314029cd84c1325034e7c34854384b11e0ac48800519f1181904027cc92e0907016253e5c9c182a73e0ab1e340d3a2f989c2e02d497c7c89003665396090282b31df32443004f9d2920b0606a4e883c18101569365684301bb09bad4c54055a0e57ab1002ec17a6cd0f0b6263c4c84380b90df961c141d29f05727280af3d7480f88016a4bd4a3c101b90dd32462c1539924a93120eccb785ca8601664404854700a52e3b932580569af9a091006e427aa941b017dd366458601ad2a3982c140d399214180c02e447a91010013e6ca5058400bef1d1714243db8900c0f1002e447c8cd03016e1bb6a34480a949b2e501005f78e53080a0ea53744450303623426674b80
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkedBlock exclusions 381667802 381928474 64 payload9=true := by decide +kernel
private theorem part9 : Covers exclusions 381667802 381928474 381928538 :=
  block_sound exclusions 381667802 381928474 64 payload9 (by decide) check9

private def payload10 : ℕ := 0xb725b2638201d996f0b950c0af3e7478c83034a5c77264b02bcedcad22200d894f97270802cc78260b92073e746705880fb719e21384c0598ef5a1e2002d477e9060901525c84250080a93dfa91e300dc88f919a060aa527684908036e3b75c74900ab3602e1e3005996e18121e068cc92c0e90014e83d66a1000b71dbae366005c8ce919914029cf8684e90075a5c35aa4d00bb0dd9620100dc8ce13242a0aad174ac506014e6c2649ca01b911ea7284c0519d11ba11002cc77eb880805723374e98381ab3229b2e1c056951948b0a06aca905498a034e6447234280b525f1f22401588f056244006ec46cb0a0501623455234500a93a20f0608055a4d95a10c0aec47470d8b016a3bd604c400a73a3192c280529f14f8c0802a517c80d9007625404878680b3160331a0c054a6e88890c02ad072bd588035a73b6a5ca04b131e26421c0de7ce8f19060295178c96910779db95a44400b331ba43a703df74d9916180ab4a8e60b0505665bc2e54301b3220242a380dd82f4e9512029cd86cce0e01527bf523c600
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkedBlock exclusions 381667802 381928538 64 payload10=true := by decide +kernel
private theorem part10 : Covers exclusions 381667802 381928538 381928602 :=
  block_sound exclusions 381667802 381928538 64 payload10 (by decide) check10

private def payload11 : ℕ := 0xb90dbb450500559b091940202a4e8834605016a4b8664c080a94dd11121815c86e1aa03002ec17694c07076e2bc508c080b521f8e162405d82e1627120eb4c84b4c1603661416e58a80b911e29304865994e172a1a32dc17cb54a4196e2402a50400bb05e9d2a2415497210940402bcf7688506015e8395294380a13e41e2e0c051992589a2c02cc77ad0f10037de365088480a13e1b352840dd88e14992602ad1781c284056e33c4460b80bb11d2024180569af98291e02ec37658804057de3a2a44480a741eb350800db8edd71b3006e46748cc8a035a6c22038685ad2e1ad52680dc8cdd3a60e0abc78cc8c8405568ba5628301bcedcad202c056a0e572816028ce88dd08803623c15891002ad3222622381559914d970e06a537444504016e4b84030300b139d182c1005c8af0c0f1012bd1708868b0f622c16e7c080b11a2a91a280d49d107830406b4c80bd41f0b7623a386c581b51e00d04040539d18c961406f3f6c80a09014e6474e98180b12a0243c340d699096982c02d4b728cf87014e93c5e64a03
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkedBlock exclusions 381667802 381928602 64 payload11=true := by decide +kernel
private theorem part11 : Covers exclusions 381667802 381928602 381928666 :=
  block_sound exclusions 381667802 381928602 64 payload11 (by decide) check11

private def payload12 : ℕ := 0xa53a3a6202805d80e172d1002dc97080606055e641525c200b911f2334100dc86f95921202c4582dcf8203566c24650100b529c28447835a92e19930402d4a72a910e016a4b86474a82b11dfb2509425b8af142304029cc8e9d30305527441a302819d325b73e44056a0ed2230a02e4370d5018035a9394624280b12dead483805c7ef1a290a02a4d86a0e0e07528b76680c09b30a0b72c540d990f57a71a32dc276d5107076e33c4270982b51de2f421405a8efd20c120ab507a90a0501527441e10080bcf9ca8283c058911119520028cc92c4d1603566c05c3c602a749f2942700529d156262602dc6789089001722b85c80500b719e22305c0d896f971c1e0284f9070d11016e2be4e544809f36430524c055911d91e1602e466cb4c1701760bb486c480a33a2374220154a0fd11a1e12b526ca4e07017223c4e74380af41d92201805e76e56901606b5072b940b037223e4668200af3dcad40282588b05b9f0402bcf7860b0901529ba2228201b725c2018180d69d0121f1802d477ac0988054e7463258502
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkedBlock exclusions 381667802 381928666 64 payload12=true := by decide +kernel
private theorem part12 : Covers exclusions 381667802 381928666 381928730 :=
  block_sound exclusions 381667802 381928666 64 payload12 (by decide) check12

private def payload13 : ℕ := 0xab223b23c2c1519f118190606ec17690d89055e6c03a40480b711fa51e1805b8af159a1e06bca82c54050172437305c301bcf5d1f3a648d49d0d2941c06e447c8cd0405565c55838686a13e2ab507c0d89ce13920c02ec070b9688036e3b85294d87a33a42834480549524d191016e437cac909035e73b6080780a94db2b201c0549d1068c0a0ad4970cc982037213f4458280b90dc3540601569705a97160294f8899214016a43f1c2c482a53641d38681da88fda191402ace80a118f01528bc5244705b921b1f32580579714a101c02cc87ea0f8d01566453c14180b12df2f2e2c0549d1078404029508894e8c01427c83c5c182a3324b1345815a92ed21f3c02dc86cb818101569395250380ad3609e1a280598b0198d0802fbc7458708017203b6a80b80b12e01b1220053a4f94a13806f3e7478c84016e33c4844801a33e230320c0559901a9d220e9d27e7c60801427c83868881b715e2b343c05b8ee56190a02e486e60b8601723365a60b81a93a1a528380588d1171c180eb4f7c9888807427c556a0f80
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkedBlock exclusions 381667802 381928730 64 payload13=true := by decide +kernel
private theorem part13 : Covers exclusions 381667802 381928730 381928794 :=
  block_sound exclusions 381667802 381928730 64 payload13 (by decide) check13

private def payload14 : ℕ := 0xb715c3526200de7add59d3402e45786468101625c03624402bb09d2b3a08053991d3a60806c4782b122007467c46064182ad3dcb41214053a4fcf8c100aa537290a890d6e2bc5668782b711ead463c05c90dcc170c0acc77cc910c077deb74e44280a92a4982e500509f20f17080284f8aad41f056a3c01a0c080bb01c2e5a2015898f13210e0ea4c86b549e01466c85088a85b90df2b24241569d013941212c4e709c906034274856a8880b529bac384c05d8ae0d07020294b8ee4c96074e548666c904af39db0403c0d4a6d95900e06d4b70a0a06093a64b6e7c882b909fa22c140d4a4dd81e1802b4b82d4b8b034a7c44c90a01b8fde34521415b86eda8d120ed447ed0c8a0356740508c781ab32032506c2529928d94120295082b9099016643f507c681b721b2e060805896f979716069ce82d0e11016e2b86a4c400b1222232a40152a1019233a02d497690f9e03722bb3e58881a7323a74c100569b04f0d1406cc580cc684037de3a2c38401b901db5405c0d89700d891006ec274ace8101720c03258600
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkedBlock exclusions 381667802 381928794 64 payload14=true := by decide +kernel
private theorem part14 : Covers exclusions 381667802 381928794 381928858 :=
  block_sound exclusions 381667802 381928794 64 payload14 (by decide) check14

private def payload15 : ℕ := 0xa33a23836200dd7eed7a20a02d4384b500b016a4bd4a3c201b71dd97222c0588f019291c02dc570d498805529b94854504b915e191a0805a90e56aa5006e447a9ca13076a3c01828380ab39db450442d6a0f129a1a02dc67a88301016e2bd4a90080a945e2342682d5a6d8e961602e418064b0c05526c35070704b1160b73e0c05f74d98a21002bcd8074809056e23f4a3c302bb11d1c362c1da8f0068304029ce8c64b0a074a7c53e30203af49b162a140598efd3a63c02d487aa521001529ba2224303b139c27241815d7eddaa8200284d90c518f09762b8341c100b1220ae325c05e76e5691100ebce76c100f056a33c5aa9080bee1bb33a3005a94dd61c2606e447c84e12016e3ba5454400a92e421280c0529f11324280ad4774cd3160b5293b4248403b32db2d52200559d014231e0aa526ec0f0c0346744706c400b31ddae5a7c0539924c0c0202d497a9478401625be5e5c582a33259e3838052a11129d180a94c946ca09034e7445c64b00b521cad54a005b90d97030406e437e5c587014e7416870881
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkedBlock exclusions 381667802 381928858 64 payload15=true := by decide +kernel
private theorem part15 : Covers exclusions 381667802 381928858 381928922 :=
  block_sound exclusions 381667802 381928858 64 payload15 (by decide) check15

private def payload16 : ℕ := 0xa93a20f080c0549d014a74806bcb88a8a0803665b65aa4402a5460a9140405a89054251e028ce88e0d8805663bb5cb4f82a73249818080d59af9a9c2602dc96c9c901015a9384850401b721d1e3a4c3529b1961f1602d457cd4a0b01525484484f00ab35fb13648056950da960c02c4780c948e035e8366264907b719ea20c0805b8af52a40402f3b72b480b075a8395ca0583bb09da3242c05b88f978b0e02b507894d0d03665385a9ce80b721ba8446805b92e100c0c0eb4b8c7c405016e23d5a8c782ab3229e0a100588b05b9f0606acd848ca030152549305ca02b525c33260c05b8eecb121202d478034182036e4365c10080b715e28460c05c86f15223e02ad36c6cb9501529b75230300b52dca33e1c1d98b095223402ebf6ed5410036a5375870982bb15c1a0e080d19f118190802acc80d4e91096253e5c9c203b519e30540405797115141002dc67884e13077223e4270901bb0dbae3c2005497210940606c4688b8e0c094e6493030100ad2623450442d996d96a91006b527090a08017de365480605
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkedBlock exclusions 381667802 381928922 64 payload16=true := by decide +kernel
private theorem part16 : Covers exclusions 381667802 381928922 381928986 :=
  block_sound exclusions 381667802 381928922 64 payload16 (by decide) check16

private def payload17 : ℕ := 0xb901db352040598d052a01a02c4b7ab520e074e6c64650380b135d23262405a92e97201602fba6cc8a8f156a33c60a8101af2e22a282015e76e95191e1695182a450201761b75c78402ad41ea428141df74e57970c02b527280d8705624444654803b51e00d080405d8ae0d060a02d4482a128f034a7455898983bafddaf441415c86f170d160294b92cc88a016e3bb2e44582b11e0325238155a4e55070c02a4e8684f89016a2be6a50581b71dc2e242c0588efd8af2802b4e78c531f01623c53258300ad41e25343415b8cf51060406dc57a9520203627394870380ab4db1d2c2c15d84ed1921606ec4729108d01622c16e7c182b329c2d4e740db90dd4223406c4684cce97095a5c63e20281a9320b2525405b90d97040402e436ed141407566c24650181b71dd981c1c057930da232e02dc77658909036e4395464780af45b233e7005b8af14230606e4378a911f03622c15eb5180b319fac54340598505b962a0ed4678c1502017dc376674602b525f1f224025c88f909c240a8cf88c0c8403525c84250182
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkedBlock exclusions 381667802 381928986 64 payload17=true := by decide +kernel
private theorem part17 : Covers exclusions 381667802 381928986 381929050 :=
  block_sound exclusions 381667802 381928986 64 payload17 (by decide) check17

private def payload18 : ℕ := 0xb721ca73c4004f9925aa51a0294d9088b01016e3bb3038382af261b4465c15c84fd1160a0ee4076cd4820162639666c080a73a2a63a480d7a0e1425364ac4582bd6a3056633f58a8682b139ca62c38054a4d97280a02cc6829500d035e5c52840703a736323281c0d88b05b9f0802bcd806cb8c01527441e10182a5422253a301dd88e8e1b1612d478034202016633e62b0b80b5120a84a3c155a4e54940e0efba72bcb8603662c06634203ab223353c3805b92d93920406e486c8878d017613a5674180a53632c3e2c1588f14d141e02dc472c5806014a5c96644501b905db23648057951511e2416d4778ad50b0152743427c481ad2a329142005497210940802c477ec5794035a73c6298f81b11e2992c180d4a2d9a9b1c02cca70b539d056e4375088d02a741f3540380569718f880a0a9d174c171f136a2406450480b51602b40200559b09194060aec56e78b900b6a4b8664c182b71dd96242415499059292a06dc86cb8202034e7454c74900b90de2a447c15b8eecc0e0e06bc986d1197035683c5630300
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkedBlock exclusions 381667802 381929050 64 payload18=true := by decide +kernel
private theorem part18 : Covers exclusions 381667802 381929050 381929114 :=
  block_sound exclusions 381667802 381929050 64 payload18 (by decide) check18

private def payload19 : ℕ := 0xa945b3536381529d157a124068cf8aa0f17014e83e6a80702a9321ad52781d98cf97aa4e5e74d9891011016a2c05680402a5364222c080579ce582b4a06fbc6e91107037613c3654380ab2e2a84c480d898e599b04027cc92d528d033e6cb3a5c685b325f2b3864054971d4911e1aad078ac606057203b66a4101a745eaf4c6c0509b2571210169cc926060301626ba464c482b525ea4303c0589ce53161c06b4a82cd590014e6c26688e00bb0dd9620140579309c180c0ac4e7098e0901566c24650200bee9caf2e1815a92e1993080295080d0e0f0b722bc3234180af1e332321405b8af142308029cc8e9d30407720bd56a8480b90de2e1a2c1559119a9e1c069d07ea94a31b72436443c681bb09d2b3a0c0d49d0d09f120ac478a68a0f036e3386454680a92a237441c05c82ed91b2406c478a64b06056a3bc56a8581a53a2af4248053a2ed9250202a4b9084a04035e544568498dbce5b3450242dd88e52211a0aa516cd4d8e03627384e48303af39cb0569405f78dd2220e02ec5706838301565c55098900
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkedBlock exclusions 381667802 381929114 64 payload19=true := by decide +kernel
private theorem part19 : Covers exclusions 381667802 381929114 381929178 :=
  block_sound exclusions 381667802 381929114 64 payload19 (by decide) check19

private def payload20 : ℕ := 0xab41b344a640589ce8c160a02ec27a58406014664862a0d80b90dcb156740d98b10f99220284f8ab14080b4a7455e84902b721b2e080c05992ddaa81606c4688a52a0016633d5ab1380b521ea948401d39728e10101ac4b7e8cf0c0b467c55078b81bef1ba4441c15d8ae0d07060aacb8aa1312053a6cc48808819f324b54a3415a8cf182a0602c4a7cb9385013e6c860a4984bb09e1b2a1c0db8ee9515100ee4378b0d1801526c43a6c300b31a1223a682d992f959c3206ccb6cb548807627394c58702b915e172420053a2f57a63606cc776b969f074e6493030181b1160b73e1015c8ce91172c028cc9678e0e076a5395090580b711f2d382805d86ecb100a06cc67cc561705627384c70481a93a20d162805f7ce4d192202d4970cc984036e33d4418180b715ea5480c0578f199190a06d4b70a0a07016a43f1c2c484b905eab54240dc8cdd5223002b4f72d048507721b962ace80b919b2c36684da8ef15aa160adc47ab518f074e8bb6494100b325bb5502c053a10928b0e0294f8a7c60501427c83c5c203
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check20 : checkedBlock exclusions 381667802 381929178 64 payload20=true := by decide +kernel
private theorem part20 : Covers exclusions 381667802 381929178 381929242 :=
  block_sound exclusions 381667802 381929178 64 payload20 (by decide) check20

private def payload21 : ℕ := 0xad35f341608054971d41a1606dc67a88303056e2bd4a90182ad3dc304e7805a8cf98232602b4d844c507036e23e5e2c383b911f23341405f78e519c1402aca88c5223015e8b65248781a94dd1114140d5a0d9a253206f3d70acd0b016a3ba64a8480b911e2a2e280529f14f8c0a0a94b90c1612016e3bb2c48483b525da43e7825f7cd921c3402e45785898801623445295001b319ead589c0ce9b31220220ae4076d501709662c25488d03bb09d2b3a100559b052981e02ec2786ca87054a7482e58300b129f31442015798f99aa2a027ce9490585016253e5c9c281b71dcac3214252a30548a0602ad36c70b140179f374c90880a93621d36180d39924c0c060a84f8aad41f096e4b64e48180ad49c2428201dc8af0b921006b5074b110c01761bb2c40282b50e12d402c1d3a4fcf162002e467488b9603623c064a47039f364b1280405b8900c8d0202e457864683055a4c65e7c700ab39f342e540569b0898a0e02b4d7cd0581015a83c4a68683bcfdb94221805b8af52a40606bd16ca490f01529ba2228280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check21 : checkedBlock exclusions 381667802 381929242 64 payload21=true := by decide +kernel
private theorem part21 : Covers exclusions 381667802 381929242 381929306 :=
  block_sound exclusions 381667802 381929242 64 payload21 (by decide) check21

private def payload22 : ℕ := 0xb11a1b2342804f9d257151606d4b6e951141579f3a3c64280b915c30182405199257232e16c4588bd29c03663c04c88b00b7120191a080d59520a921a06b498cbcf8e055673e685ca82b116133545c0569af9a0b0406d4c6c6850101527bf5240480a949bb03c30255a4d95a10e02a4d8884586014e6493030200af320a92e1405896ed7a71002fbc728ce0a03762b73e38580b31621f324415d88d94a51402a4c82c94950779eb85668581b51dd3254240dc88f15171406cc67ab5627054e6484e64980b915e191a1005c80ed9a90602fbe6c90e1a03528bc5064780bb0dd961e2c3588b057ad460ecc67eb150d07527434a50688b519e30540c1588d1548e1002acd8294c0f035e73c54a0f08a53a4172c180d1a1059213802d497a90a9401723b8406c400a93a20f0a0405a8f00684060295182a450303569b63858a019f3a4ae2a2c053a0fd4a74a1ae4572b4f1413566be6a70983b725b27240c0d88b117a538027cd92c4a02016e2403234100ab2a415243405495211213c0e9d27e78b100366243588c800
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check22 : checkedBlock exclusions 381667802 381929306 64 payload22=true := by decide +kernel
private theorem part22 : Covers exclusions 381667802 381929306 381929370 :=
  block_sound exclusions 381667802 381929306 64 payload22 (by decide) check22

private def payload23 : ℕ := 0xa3363323c18051991d6ac4602e477080d88055a6be62a0880af31fb232280509b256952602ccb7868901016263c5070080b31dfa74c78253991d3a60a029cb9468c1103662c06634281b12dd324e7c0588d0d91a1406bc98c9cf1901565482a48682bcf9d1e32140dc8ae180c1206d4678c150401761bb2e38500b531b1a140805b82fd69e30029d176c928301663433860b00b519f30464c1588b099aa2e06c4b7e90d8a017223e4668282beddb34462005595118a4460aad26cad08703526c4422c301ab3602e202405799054970a06c4b76bd388034a6c84458180b91dc231418052a3054890c02f3e708d01d016a4395aa9404b131cb3360c05996f0b950e02dc478c4d94014a6c74c84705b719ea20c1005b8af52a40802dc76cc0e8f017613a5674202a732428301c0539b191940e0e94e905cb06056a4ba5c80583af31f33545414f9d2920b0a0aa4e883c282015a5445ca4400a5460a9140c155a6d8e16280a8d082c909c036a4bd4854a01b91dc2036200d39728d182202cc580cc685015e8375e5c380
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check23 : checkedBlock exclusions 381667802 381929370 64 payload23=true := by decide +kernel
private theorem part23 : Covers exclusions 381667802 381929370 381929434 :=
  block_sound exclusions 381667802 381929370 64 payload23 (by decide) check23

private def payload24 : ℕ := 0xb325f9d2e4c05b8ed981d1e0ae4470d068c035a44660a8500a73a0b344481dc8ce14212802ace8464b09016a4bd4a3c280b521f8e18040539b099a2380ee466ea520a01525c7524c400b32de1a240805898f141c04028cc8eb5623036a4b8664c203ad35f3150440d3a10531c100284d92b4a93035a8b75a3c581bef5ba72028055a2e958a0e02ebf7cace9601722b86030482b31612a446825896e99273e06cc780991160579d386094a80b519e34243005b8ce19151a0ee4176b948d014e8bc6470d80bb01dad2c0405a98d8d0a040695182a4504014e6c45894a80b31a19c30580d09b1d8a73a029cc926060405625bf486c501b725b27241005f6ed9a231006ec56e7c70b057de374888383a94dd11121c05a8efd09b2402ec57064789013e6496a94683a5364222c0c0dc8ee118a0c069cd8c7cd9501566c14a54a00b901db3520c15c88e1a0d1802b507894b94016e23c626ca01b325f9e30300539728e0f1802dc2826c98f016e23c6270880b11a2a91c201529b2118f1a02c477ecd59201622c16e7c203
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check24 : checkedBlock exclusions 381667802 381929434 64 payload24=true := by decide +kernel
private theorem part24 : Covers exclusions 381667802 381929434 381929498 :=
  block_sound exclusions 381667802 381929434 64 payload24 (by decide) check24

private def payload25 : ℕ := 0xb51dfa1364815894f98222e068cf88c0c8501566406a748859d366272e180529b1978f1406c4b806c581016e3b85c48584b911c341a3015992f571a1602c478a64b06094684258a8f80a72e51c1e301579eed10a0e02d487e3860201529385e6ca86ad2233054280d79af15aa3c02e4670a109403567423258481b525ea51e140cf9b258940602dc48064683017623a4048380a92e3a926200d996f0d120406c4c78a0e02035a6be682c180a7323a74c1415d7cf5a121e1ad4974c068101465ca5c94980b52dc28281c1d4a6e880b1002a5074d10980175fbe5674b01a7324253e0405a8cf182a080aec076b4b02015e4446a88888af3601d220405a8cf1a121806dc9708060701720bb5ca4681ab2e12e569805896fd21b140ab4d8278708014a8c15228201a73622c4a540d896fd2980e1a84d8ec539d03566c05c40482b129f30445c05b92d9392080694d9088b0305723b84628302a53632f1e28053a2f19991e02d477e84d9203762b8323c481af2e0a84e9405b88f189b280acc97cace19074e6c63e6ca81
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check25 : checkedBlock exclusions 381667802 381929498 64 payload25=true := by decide +kernel
private theorem part25 : Covers exclusions 381667802 381929498 381929562 :=
  block_sound exclusions 381667802 381929498 64 payload25 (by decide) check25

private def payload26 : ℕ := 0xa52e43058481d69b04f0e100acc67cc56170975fb86a94900ab3619916240539b098264a16ac88cbd68f0d6a43f1e1c300a73e0294e8c2dc88f13211406ec274ace84074a6c65e3c502b12e01b16080549b017a72602a4f76c140b01720bf4280780bb09c2e44380549d107850602ad26cad0860b4e8bb6494200ab4db1c2c501de7cdd324220ed4b7294c96015e6bb5e98f08a34212c547c0d59d08c96120abcf7688507036a43f1c30101ad41d2c44301dc8cdd4a4140af386cd1508014e93f3c58803a5364222c1005f76dd595141a7cd92c4a03035a6406848580b525d301a0805898e599b0802ace7cd0b95075293b3a70400ad35f34160c0dd7ef959d2c0a9cc9094f8201567b860b0780a33a3ac0e18054a6e888a0a0ebcd8074882015e83b2440380bb09e9610181dc8cdd59b34067cd90d078d017603b5a581019d3653242304559b0cb911806c497ec5112016e4b84030381b721b2e0a04055970972b4c06ccc7448788015a6c13c38401b911e264228055911d91d201aa498eccc0f0d529ba2224382
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check26 : checkedBlock exclusions 381667802 381929562 64 payload26=true := by decide +kernel
private theorem part26 : Covers exclusions 381667802 381929562 381929626 :=
  block_sound exclusions 381667802 381929562 64 payload26 (by decide) check26

private def payload27 : ℕ := 0xa53a3a13e200d79ee56220402b4b88a922301665b66090581ad39f2e4c780568f198aa4602bca8a94a8a03762365294503b139c27241c05b8900b131002a4c8aa4e9401723365c64600b529b2e404805998e890f100acc77ac151d01626ba4070700a3324ac4a640559b0cc8b120684e8ec8f8801721bf2e28406b521f8f0e180d19f118190a0a84f9074c09013a6cc4e5c302a945b3536344588b1191c1602a4d80bd393034e7c05a84e80b331b2b263005d84e17221c06a4e883c283034a7455e84904b1260a53e5805a8f0068502027ce92b8a8b076a5b94a64b01af35e2b547815891096182802c4982a4b8b01622c45e94e03bce9c331a2805d88dd3a12c02ec26cc8e13016a241547cf00ab2a418181805a8cf599a2802b4d7cd0583056a6363428180ad32034242c0da92e980d0406dc2827080c014a747427c400a949d9d38200dc90dcc170e02ccb6cc120b01467475098700b1161334c8405795152951402e4278b1215115e7b95888080a73a22f261805b92e100c0e0adc86cb8282013e6c8683c681
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check27 : checkedBlock exclusions 381667802 381929626 64 payload27=true := by decide +kernel
private theorem part27 : Covers exclusions 381667802 381929626 381929690 :=
  block_sound exclusions 381667802 381929626 64 payload27 (by decide) check27

private def payload28 : ℕ := 0xa749e2d3e280dd80ed6960602d4c6c68503056e0bf5a78c03b719e21384c2d09b21823300294e8e84f8805525c84250281b921b982e1c15996d9824160a8ce8ea130e05762375084980b711fa51e1c0d5a0ed5232a469cd82bd709015e83b2820300b919d222e582569cf97263c068d088b4b01016e2403234200ad49c213a180589ce13920e06dc48058988035a7be427c500ad35f34161005a94d9720240694e8ca911601663bd60a8e81b71dd981a2405e7edca8a02029cc90a0c070742747647c401a93602f4e4c15c8cd95270202c4582dcf85016a5b94878480a93a20f0a0c1569511729100ec4588c8e0b036a3c01a14100a73e0303a0405998d959318068cf8c80c0b114e5ca3460883b11dfb15c6c058930529f2c0684d8ed0c9803528b762a8a0db901e32487c9539f0179e3802c4884b0c14034e93c5a7c500bb09da036484de74e198d1406ec46e9d09603761366470981b5120aa3e780d59520c0c0c06a4b9084a0501664be5670c84b531b1a140c0dc86f1696180adc672bd213016e23f4a3c380
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check28 : checkedBlock exclusions 381667802 381929690 64 payload28=true := by decide +kernel
private theorem part28 : Covers exclusions 381667802 381929690 381929754 :=
  block_sound exclusions 381667802 381929690 64 payload28 (by decide) check28

private def payload29 : ℕ := 0xa7460213c0405c8aecf971e06bc984d5296034e6c16c70680b5160a41804053992129f060294d8e9cd96035a5c45e70080af3dc2e42180db8cf51070202d4678d090c076e2402a50405b905dae52341dc82f97961002a4e883c284017ddb95248480b11a1b2324005d7eed89b1e0284d90c119803426c7629ce83b70deb32e4c7569711524460adc96c9c904075a73e5c98f02a34222d2c0805c88dd7294802a537444487074e6c15eb8481af41d9410180d5a0e97a51002d4c6c64801013e6c96250201b7120191a100d6a4e109d0c06c4d7480e0e0579fb72a28100ad3df213e280d69af9a0b0806cc97e78c0c0772336549c100beedca53e4405a90fc70c0602a537444505094a6c8463c683ab321aa4e54051992192520029cf80c0e82016a6363424300ab36123281405b8cf8c941202d4970cc985015a8386474300b915d9f2e3c0579309aa52c02dc578a1185014e6474e98283b12212c30501529b1d39b2c02e4274c5595015e7b85c84300a72a4b01c2c05d84d991c260a9cf80bcf1c03565483030302
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check29 : checkedBlock exclusions 381667802 381929754 64 payload29=true := by decide +kernel
private theorem part29 : Covers exclusions 381667802 381929754 381929818 :=
  block_sound exclusions 381667802 381929754 64 payload29 (by decide) check29

private def payload30 : ℕ := 0xa949e18203c05c86f95921216d4c6c68486053e74a4828401a92e41e38240da92e19930a0a9d18084f0201722bb3e5c782af261354a58156950982e1e02d4582906020175fb762c0687ad2a1b52c1c056971179c0402a517c8c78c016e33d441c100b50e0b132240519d158a736229cc9094f83035a7bd4e64c07b11a2a830280559cf182a4822dc38098d01017deb64e80407a136430466015b90d97050602e417cbcb08034a6c7506c980beedca924240d88d0d9192006ebf76c4d8f033e7495c54584b71dd9916040539b057ae120abd0765040605722b85c80505b531b1920080598cf99aa2202a536ea460701625c0362c1809f36430524c2d5911d91e1616ad074bd288035a6be682c202b531b1a14100529d195222c0acc97e74b93075673f5e5c780b719cb0423c056911982a140e94a92d870a01723385084a03ab45e070c0405f76e529f22067ce949050801525c83c70480b919ba948281d5990d5272a068cc90c9290034e7c06074101b531b1a12180da96e13971802dc67c64a09036a4ba6034180
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check30 : checkedBlock exclusions 381667802 381929818 64 payload30=true := by decide +kernel
private theorem part30 : Covers exclusions 381667802 381929818 381929882 :=
  block_sound exclusions 381667802 381929818 64 payload30 (by decide) check30

private def payload31 : ℕ := 0xb725c9b2a180dc88e591f3406d478034283016e3396084782b52dca532581dc86fcb0e0c02d477ac090c13568bc0e18101bee9caf2e1c051a101b261606d4380d0e12034a7c16284d01bb15c1a0e14054a4f0c101e0694d9088b0407723b84628304b52dc272e301569901a12160ed4974c0683054e8c04278101b32de172a1c254a4ece9c100eb4a84c170f036a2c14830101a92a49c1a04056950da960e06fbc729840601528be463c601b70e026340805a87058991206ebf7ab8c9301527405e8c600b905f2f2c201569cfd4241802a4d8880a8b01623436464802b32de1a241005898f141c0802dc7766458201569395250385a94dba82a480598b0198d0a12e44789908a07569b63c50800b911bae529015d84e959d0a02f3e7478c85095a6bc6a70400ab41d2f4a20156a0e95292e02f3a72c5193016e4b93654300b911cb23e68053a2ed9243002ebf76b920c05664bd5c68583a93a1a528382da98d8d0a0806ad1781c302017ddb94a7c882a3420364c2c05a8701a1c240294f82c509a014a5496c38501
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check31 : checkedBlock exclusions 381667802 381929882 64 payload31=true := by decide +kernel
private theorem part31 : Covers exclusions 381667802 381929882 381929946 :=
  block_sound exclusions 381667802 381929882 64 payload31 (by decide) check31

private theorem group0_0 : Covers exclusions 381667802 381927898 381928026 :=
  join_cover exclusions 381667802 381927898 381927962 381928026 part0 part1

private theorem group0_1 : Covers exclusions 381667802 381928026 381928154 :=
  join_cover exclusions 381667802 381928026 381928090 381928154 part2 part3

private theorem group0_2 : Covers exclusions 381667802 381928154 381928282 :=
  join_cover exclusions 381667802 381928154 381928218 381928282 part4 part5

private theorem group0_3 : Covers exclusions 381667802 381928282 381928410 :=
  join_cover exclusions 381667802 381928282 381928346 381928410 part6 part7

private theorem group0_4 : Covers exclusions 381667802 381928410 381928538 :=
  join_cover exclusions 381667802 381928410 381928474 381928538 part8 part9

private theorem group0_5 : Covers exclusions 381667802 381928538 381928666 :=
  join_cover exclusions 381667802 381928538 381928602 381928666 part10 part11

private theorem group0_6 : Covers exclusions 381667802 381928666 381928794 :=
  join_cover exclusions 381667802 381928666 381928730 381928794 part12 part13

private theorem group0_7 : Covers exclusions 381667802 381928794 381928922 :=
  join_cover exclusions 381667802 381928794 381928858 381928922 part14 part15

private theorem group0_8 : Covers exclusions 381667802 381928922 381929050 :=
  join_cover exclusions 381667802 381928922 381928986 381929050 part16 part17

private theorem group0_9 : Covers exclusions 381667802 381929050 381929178 :=
  join_cover exclusions 381667802 381929050 381929114 381929178 part18 part19

private theorem group0_10 : Covers exclusions 381667802 381929178 381929306 :=
  join_cover exclusions 381667802 381929178 381929242 381929306 part20 part21

private theorem group0_11 : Covers exclusions 381667802 381929306 381929434 :=
  join_cover exclusions 381667802 381929306 381929370 381929434 part22 part23

private theorem group0_12 : Covers exclusions 381667802 381929434 381929562 :=
  join_cover exclusions 381667802 381929434 381929498 381929562 part24 part25

private theorem group0_13 : Covers exclusions 381667802 381929562 381929690 :=
  join_cover exclusions 381667802 381929562 381929626 381929690 part26 part27

private theorem group0_14 : Covers exclusions 381667802 381929690 381929818 :=
  join_cover exclusions 381667802 381929690 381929754 381929818 part28 part29

private theorem group0_15 : Covers exclusions 381667802 381929818 381929946 :=
  join_cover exclusions 381667802 381929818 381929882 381929946 part30 part31

private theorem group1_0 : Covers exclusions 381667802 381927898 381928154 :=
  join_cover exclusions 381667802 381927898 381928026 381928154 group0_0 group0_1

private theorem group1_1 : Covers exclusions 381667802 381928154 381928410 :=
  join_cover exclusions 381667802 381928154 381928282 381928410 group0_2 group0_3

private theorem group1_2 : Covers exclusions 381667802 381928410 381928666 :=
  join_cover exclusions 381667802 381928410 381928538 381928666 group0_4 group0_5

private theorem group1_3 : Covers exclusions 381667802 381928666 381928922 :=
  join_cover exclusions 381667802 381928666 381928794 381928922 group0_6 group0_7

private theorem group1_4 : Covers exclusions 381667802 381928922 381929178 :=
  join_cover exclusions 381667802 381928922 381929050 381929178 group0_8 group0_9

private theorem group1_5 : Covers exclusions 381667802 381929178 381929434 :=
  join_cover exclusions 381667802 381929178 381929306 381929434 group0_10 group0_11

private theorem group1_6 : Covers exclusions 381667802 381929434 381929690 :=
  join_cover exclusions 381667802 381929434 381929562 381929690 group0_12 group0_13

private theorem group1_7 : Covers exclusions 381667802 381929690 381929946 :=
  join_cover exclusions 381667802 381929690 381929818 381929946 group0_14 group0_15

private theorem group2_0 : Covers exclusions 381667802 381927898 381928410 :=
  join_cover exclusions 381667802 381927898 381928154 381928410 group1_0 group1_1

private theorem group2_1 : Covers exclusions 381667802 381928410 381928922 :=
  join_cover exclusions 381667802 381928410 381928666 381928922 group1_2 group1_3

private theorem group2_2 : Covers exclusions 381667802 381928922 381929434 :=
  join_cover exclusions 381667802 381928922 381929178 381929434 group1_4 group1_5

private theorem group2_3 : Covers exclusions 381667802 381929434 381929946 :=
  join_cover exclusions 381667802 381929434 381929690 381929946 group1_6 group1_7

private theorem group3_0 : Covers exclusions 381667802 381927898 381928922 :=
  join_cover exclusions 381667802 381927898 381928410 381928922 group2_0 group2_1

private theorem group3_1 : Covers exclusions 381667802 381928922 381929946 :=
  join_cover exclusions 381667802 381928922 381929434 381929946 group2_2 group2_3

private theorem group4_0 : Covers exclusions 381667802 381927898 381929946 :=
  join_cover exclusions 381667802 381927898 381928922 381929946 group3_0 group3_1

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro q lower upper outside
  exact group4_0 q lower upper outside

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := Tail88.answer
