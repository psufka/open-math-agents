import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

private def payload0 : ℕ := 0xa3421332c2c25a94e921e0c0ea4f808090e17566c24614200b719f1912100519d1d3a61802e4178c4e8c094e7455038302a92e32e1c2c05a96e53152602e4176b541a017623a3a60700af39fa11a080d79501c122002ad36c7880303624434e7ca81ad41d2e3c1c05b8ced3910202c478a6878503567b8669c100af2e02e52940d1a101ba010029d17abd19f0b666384674504b921b9826280d3a4fcd99240adc27ead181017ddb65290b01a3325292c4005a96e8d151006d4b6ea0d95035a7bd4e68981af262332c501d898ed5201402bd07620304015a83e3c3c481b51203212140d09f20f131202b526ca8d0c055683664a8e80ab360a430540598d054151e06a4c8aa4e84035a83c4860b80a73dfb14c0c1529d1d21912069cc88e0b1001662406890d01ad39daf529015697116220a06f3f6e44382015e5c52038283a7363230e140d6a0f51192622bce70cd4a001466c56a6c180bb09e911c2015399249910c06b498ea508807721bf2434580bb01c352a3c0529d1959c240acc282d8f98055e73f4234100
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkedBlock exclusions 381667802 381668826 64 payload0=true := by decide +kernel
private theorem part0 : Covers exclusions 381667802 381668826 381668890 :=
  block_sound exclusions 381667802 381668826 64 payload0 (by decide) check0

private def payload1 : ℕ := 0xab2e1353e381d19d24c8b0c02ad172ad208015e7b75c80f00bcf5c293e540d5a4e141b2416e4670a1084077df374450880baf9db536142579ce19a9400a9cc9250701015e73c602c301ab45d2a3a2805893015264002e437e4868b056e43a4068880ab361230a100db8cf8c8908068ce8e9d30c036e33b467ca83af223a93c30056a2e919c28029cf7ec5304016e33b4e44100bef1ba91e3805994f10a02202dc37cc110b01569365484e82ad49ba03c74056a0e971e0e06b4e7cc8d08036e1bd5ea4784b709fab4608058930cf920602acb84b9620016a5ba3454402b52dba836541569ef539a260aa4a8ac928b0b6e2b85cb0101a13e41b341425199294962006dc67c60687016e23e5690686b331ba13e748d69cfd3a41002c4a78c540701528b76864880b1161b052800579cf9613160284f9078989034a74748644829f3253148180559b052182a06cc67cd50921d79eb8527ca80ad41e24305c0d4a4e171d301a9cd8c8c385054e6447058801b139d1824241d593215901a02bce78c058601622c26e54580
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkedBlock exclusions 381667802 381668890 64 payload1=true := by decide +kernel
private theorem part1 : Covers exclusions 381667802 381668890 381668954 :=
  block_sound exclusions 381667802 381668890 64 payload1 (by decide) check1

private def payload2 : ℕ := 0xaf32126322c0d894f18a80e0aec36cc4d0f03622c360a5002bef1b2940300509b217a62a02fbd7288910013e64a6290302a949d2546700d1992cf971c02ad36c70b0501527434a38284b131e2640403df72dd6a73e228ce926458603567414020380a7324941c080579cf180b0c0ab478cd4f13014e5c660b0603a33e1b04c5405994e961e3802acd848c284056e33e32242029f364b10a04055a2e951d1406c4980a932003566c3283c500b529c274c1c05c82ed6a8340aec47474c0e057623a3e28380bcfdb910c14057911d49e1806b51748ce1403566be6888800b719da722080d6a0f109f2402ec46cb0301016e1be6088581a3420374020156a4dd01e3a06b4c88948070b79eb95080303a949e15200c05b84fd5a304068ce88e478301565c25cb1001ab321303a200559af5aa31002bc988bd50e015e6424c64580b131daa402815d86d989a1e027cc96ad19f0d5a6c05278980a13e41e2624152971dc992426b4e7e9d208035293a4a8ce00a945bb432440d2a1058940a02bce7cb098b02000000000000
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkedBlock exclusions 381667802 381668954 64 payload2=true := by decide +kernel
private theorem part2 : Covers exclusions 381667802 381668954 381669018 :=
  block_sound exclusions 381667802 381668954 64 payload2 (by decide) check2

private def payload3 : ℕ := 0xa939f305e6c0d19b15a9b0806e437aa130701566426074402ab35eb546201539d0d81f3602cc586a0e07014a8415a8c500bb0db31343c15a96e121f0606b4d80a4f1305623c256a4380ad3a02636181de7edc8870602ad07c98b0c0152544725c583a5420b128141569509aa22202d497a90a85017deb94448801af2e2920c0405896fd2172a028cc967cb8e03622c260b4a00b909e2e42480598505b1f300ebce7e84683016273a3244500ab3a0a0101c0d39924a0e04067cd92c4282015a3c66a78981b12602a4c801519f0d8262a06cca74b0f1c03525c84050800a7362a93c5c4d29f14f14101accb78509910f5e4475278602ab361941e280d59cf57ac1202bcf785ca05073a6cc4878b80bb11b2c0c0805a92ed5180a02cc6829cb131d5a9374078e82a12e533501c05f7cd919f1e02b507884f92035273e60bcd80a3362b53610055970972c400abca8a94887077613d242c283b529bad2a303d992ed5aa1e02c478a6490a0146744723c181b52dc243e0c055990981d1006ad36c78804015e4c45ea8701
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkedBlock exclusions 381667802 381669018 64 payload3=true := by decide +kernel
private theorem part3 : Covers exclusions 381667802 381669018 381669082 :=
  block_sound exclusions 381667802 381669018 64 payload3 (by decide) check3

private def payload4 : ℕ := 0xb525daa30141559eed71c0c12dc570b9603036643b6864800a5362b2323805a89019090a0ea4f7cad40c01466c56a6c202bb09d26447c0dc8ee500f0202a4e849510503526455274203b32db323018056a0f13141402dc478c4d8501721bd5098381b31203448681d7950d89c10028cd9280c15015e6433a68680b329e2436040539b191870a0eb4f72c538f0d7de365280602ad3a025364c05f7ae5112200abcb8a48302015e5c45248800a33259f2e3815e7ed8f901602b507a90301016e13d668c800b329cb22a4805b82fd4a73602c4b7e90b950375f3b62acc82b1161305a500dc84f17212406c4884b0c04075e73f4234181b521daf2e3c0529f0d7960e0efbe6e7cd19013e6c96214101b709db3523405a96e5318160eacf70cd38301663424a58880a93dd344a7005d88e54141202ec4747c5070579fb72218282a749f9b32481db8ae172c0602ace7abd60903568b762445809d366243c5c0d98f0149c1e02d4976a8c05037613a4c88f80a93a12444601d49d092a20a02fbe6c8cf8f035293c2a40182
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkedBlock exclusions 381667802 381669082 64 payload4=true := by decide +kernel
private theorem part4 : Covers exclusions 381667802 381669082 381669146 :=
  block_sound exclusions 381667802 381669082 64 payload4 (by decide) check4

private def payload5 : ℕ := 0xaf2e29118280559ee19a7060a84e9458a87017203f5a44401b319fad4e2c05c90dcd0e161694e8e8cd88035a8b65a74b00b331b24447805996e57981006ad16ec488b05665b656a1110b31e029383c156a4e12080a12ec3764888101723b9403c100af2639f1c140529b159191c06ad16ec480c01527be56a0601b30a0b546243dc86f54260e0a84e946498b03566c14a54280a73a1b03e6c1579aed8a13a02cca7890d82016e23c626c281a7322382c401d59d0500902028ce926070801466c94060a81af3219d34340db84fd6960c02d457acd29d09664bd5a6490fad41ea40c08055a4e90111402a4990bd08d01567bc5098b80af2e22924400d4a4f0a900802ec17a748860146744723c200af35e2c501805994e59152406dc17ea539b036253c62a0305b1221a73e541d98f04c150c0ec4a7eacc0101623c5343c283b12e01926381d98cf18b01402e407eb4888015e7b66468580b90df2548482d29d1d19b1002ad16eb8f9a0d6e13f568c180b32dcaf30200549ee9a253806ec472a0a090379fb63e44402
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkedBlock exclusions 381667802 381669146 64 payload5=true := by decide +kernel
private theorem part5 : Covers exclusions 381667802 381669146 381669210 :=
  block_sound exclusions 381667802 381669146 64 payload5 (by decide) check5

private def payload6 : ℕ := 0xbb0dcac28140de7ed8e9a1802bc88ea4f0c075a8ba4670a03a9263b32a1c0da92dd9221e02a4f7cc450601762365818180ab39db542700dc80fd691100af3f6e4438401624405ea8807a745db43230057971488c1406dc27ead183054274a2c54381ab2e12e58801d98cfd6a71606cca72b938e11721b86894700bb0dd92220805998d92223c06d4b6c9d20a015e73f4234200b719f181a1c1d49ef95a8180afbc744c6080b5283c5c78e80b91dca01e080dd84f490a1002c4586c14a0075a5c15ab0d00b519db5122005b88f189b0a0a7cc94c520607567414024100ab360a52a140d19b250182a0abcd76c509d035e73a6a38500af31fac4c7c6dc8ce14210a02dc2826c585014e6492838180af39e3016181dc8af0a101202dc27eb4b0603527bc58a0d80bcfdb1f202c156a0f52060406a5076bd11c01761b95850280ab3de284c5c0de7add51f3c1aa52785480403524c76654380b129fab300805a96e121f0802c487ecd305095673b6a84e00a53a4191a1c35f7cdcf9a320ab5074b8f07076e33b4e44181
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkedBlock exclusions 381667802 381669210 64 payload6=true := by decide +kernel
private theorem part6 : Covers exclusions 381667802 381669210 381669274 :=
  block_sound exclusions 381667802 381669210 64 payload6 (by decide) check6

private def payload7 : ℕ := 0xb915e14202415c88f12221e06c49868068101762b82848080beedb2c2224457a0ec40704027cd92c4283034a7482e48501a94dca230540559b0ca0f140ecc67cd1312017603d4e80c00a945cb328200d795116152002b4d7ccce8d015a5c45888284a9360314658658950111f1e0284c94c4d1501527be6228301bb11b2c0c0c0d09d28b150e0ad4b6e911940179fb7221c201b715f272218053a2eda191806ad07aa0e0a01666364888f02a33a4291e1c0539d098a71412acc84c0e8807566bd6a8c403b90dc344a380dd86ec9110406b51729901f176a5b64e90501af39fa11a100d29f14e93240294f86bcb07094664a5448884a941e2e3c740d4a4e92a3380e94f8a6cc1301567b8669c200ad2e0ad58680da8ceda8910067ce8ed0d880146749322c303ab3a0a012080d4932181a3202dc570b960401467492e3c705b911e24443c05c86fc98c0c02e4670a1085036e141362c281ab32131305c04f9b25885060294e905c90a01624c05499003a93de2c506c0dd82f4e910c0a8ce88e4784055e83b101c080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkedBlock exclusions 381667802 381669274 64 payload7=true := by decide +kernel
private theorem part7 : Covers exclusions 381667802 381669274 381669338 :=
  block_sound exclusions 381667802 381669274 64 payload7 (by decide) check7

private def payload8 : ℕ := 0xb325f2b3c0404f9d1da1b100abcb8a48303035e8b6505c481a926430346415b84fd5a30806e4278b9092077223c4888782b1261a01a0805d8ae0a120402b4f7c9470701566426260b829f364b10a0c15b8cdd7a81e02b5172a90090156644546c700a13e41e262425a8cf599a0a02bd0762038203566c14860a84bcfdb1d3430154a6e51182a06b5070b948a0162739427c880bb01ea740600d894f57aa1402b4d76d5101015a6be6674681ad41b34383c45e7edc887080ac4a8088f8f037dc36668c700af2e03524300549cf982f360ed4282b5416016a5b7488ca01ab45c2f2c3005b8af93910c06ccb785490d015683d5070501a7362ab182c056a4e101e1602bce7e84684055e4c55880587b529cab305c058910d39f2a12a5078b8f1d056e33b4e44200a53a41626280589700c931c1294f8a74992036a33b6a24402bef5ca224401d797149060602bd16ca0b89014a7c53660981b709fab461005f76d94a42c12bce74d470a057dd36569d100b905eb12e2c04f992d6231202a4990c0d19036e2b85cb0201
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkedBlock exclusions 381667802 381669338 64 payload8=true := by decide +kernel
private theorem part8 : Covers exclusions 381667802 381669338 381669402 :=
  block_sound exclusions 381667802 381669338 64 payload8 (by decide) check8

private def payload9 : ℕ := 0xa13a3b324040588d0d9160402b4e809c502014a7482c4c502bb11b2c0c1005990fd51b1002cc97cacf0201525c56434501af2e2920c0c157a2d9417120a95180ad29201624415c68880ad41ea40c0c0d59b0c9920202d4a7490f07016a6362c080809f325ac462415497158a11416bca80c17950d6253f5660180b921b1d365035a89015274c02ec57050902035a7be4a38381bef9b9f34641d894f18a80e12dc66ebd40f035a6bb6894c00a93dfa63c400598cf9a26240ad467accd0503762395050483ad35db5440805b8ce189f3202f3d70a4f95095a8385ca4501af35f2b4c5005994f119e1602d4678c540c013e749509ca00a7324941c1005a96dd223280ae477280783017613c3458780bee1b3346380d79701a921806a4c8aa4e85016a1415aa0b01b325e2f303c055a0f151d1802dc37cb14170d6a3404480080b71dbaf301805994f121b0602b527080f0b036253d6660800a53e29d264815b88f94244202a4b8ac868a01623436458080ad3a027140405c8ee10961802acf70cd384055a83d4818180
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkedBlock exclusions 381667802 381669402 64 payload9=true := by decide +kernel
private theorem part9 : Covers exclusions 381667802 381669402 381669466 :=
  block_sound exclusions 381667802 381669402 64 payload9 (by decide) check9

private def payload10 : ℕ := 0xa7323303a24054991549d0a0aec06ed4e96033e6c96214201bb0dd94122005e76d981e180684e8ecc902016e3b75e60302b329e24360c15898f14970e068cd9284c07037dc376670500af35db2365805992fcf141c02c4686c8b020376036669cf80beddb334a5c0559eed71c0e02cc87ea8d88035e83b1208080a92642f42341db8cf8c890a02c4c76aca12195a8396288380b1220ae34440db8504c961e02cca7a9070a036a53a4878381b12212c301415c82e99a72002a4c82b561e016e2402840407b129fab300c0de78e13a42c02d4480a93a6036633c62c0503b519eb334141539f095121802bc984d148e014e93f3a50800a7324941a20052a2fd6a536029cf84a4b0b0179f3a366490db129eaf54281569aedaa204067cc92c169c01761bb2444180bb09c31222c3579af95a628069518298f06015e83b10182809f3a4a84e500dd80dda9d2c027cd92c428401723b9403c181bcedb303c3005a8d011200402ccb6cc8c0607526455274281b131e292e1c0519b250980e02ace828048301665bb4228300
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkedBlock exclusions 381667802 381669466 64 payload10=true := by decide +kernel
private theorem part10 : Covers exclusions 381667802 381669466 381669530 :=
  block_sound exclusions 381667802 381669466 64 payload10 (by decide) check10

private def payload11 : ℕ := 0xb12dfa42e5425c86f951e1e06d4576d15160179e385090980ad39db52e180d39b1558d0c02cc978bca94016e1bd6284f81bb01bb53a5815499116a22202ad17670a90134a6c84448481af45c9e2c2c0d3991981d120674d9894e89015e73b5a98680a3364a1301c1598b0d49a1c02ccb768450605427476648101ab39eaf58242579ce9a8e140eacd829888e016a5b84480d00bee1bb338280db82ed82f1802cc97e78a0e03722bc2840483bb01b334e7c0df6ed99a52e06acf76b8e07036e2bb5098b88af41d880e0c05a94e921e0e0adc67c6448503626386484d00ab45bb03224054931d9950e0eec36cbd088014e7bf6298280ad45bac30380559cedaa1380ea4a8cb519d01526415ab0f01b12602f2c509d699018a81602fbb748060801527bf4c78802a13a5162a1c1dd82f4f0c0a02bcb8a48304015e4c268a4701b90df2a3c3c05d84e188f1c02dc67a7cb92015a73b6a5c300bcf5ca8401c05a8cf18a8180adc37ac509f013e64960b4e01b11e036222c05c8ee500f060a94d9088909015e8b93c58580
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkedBlock exclusions 381667802 381669530 64 payload11=true := by decide +kernel
private theorem part11 : Covers exclusions 381667802 381669530 381669594 :=
  block_sound exclusions 381667802 381669530 64 payload11 (by decide) check11

private def payload12 : ℕ := 0xb129f2b4e880df76e900c100abce78b4e9b0f5a7404a6c984bb05e9e18141519b15a9b0a02dc57c9c88607721be5478782bb09c311e3815989097a42802b4e76d4b86055a5c5506c380b705fab4a5405b86f58a13e0ab4a86cd20f0b569b63c40280b129fab30100529b21112120a9cd8aac686034e8c04070b00ad45d26243c4db90e910b0c02a4c88b511103623c06c40600a72e51b04040569d0131b0e02cc68494b11093a6cc4a74481af39dad4c340d4a4f0b870c02cc586a4d0e035a6444668b80b712014202405c8ae179b121eec06ccd39f057223d4a74080bb15c14240c05e7edc80a0c02dc176c178c03723b9403c200b719f1912141579ee17201c36b5072c5107056e13c5ea1306a73a1b22430057a0ec4070606f3e72a068c0d79fb63a68603a33a2b2484805c84f18181202cca7890d84016253e569d100a93dfa73204056a2dd6181c06c4784ad48709525465a8ce81ad2a0b826400579309a291c0ab4c80c540b037ddba4030401ad41ea40c100539f09496160aec17a78605035e5c52418201
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkedBlock exclusions 381667802 381669594 64 payload12=true := by decide +kernel
private theorem part12 : Covers exclusions 381667802 381669594 381669658 :=
  block_sound exclusions 381667802 381669594 64 payload12 (by decide) check12

private def payload13 : ℕ := 0x9d325b356200559520a0e0c02acd8294a8509467456490902bcf1bab425405d88e15122006d497889008036653e3c48300bcfdb20140404f9b294121602c4e74609090b5a541704c802a745fa938340df70d99a31c0ebcb80d490c075a83d4818202b50a0ad50581d493217a11a12dc670b1491016e13d6878605b51a022400c056951cc111c02ccb7860606015e6414e68a00b529bab426805b82fd5a52a06d4a72acc1707568b85c70707b11a1b22c0c0569d0138a060294e9064701015e6c03464705a74602038580d992f959e06029d27ca9181014a8c1504c685a73e0a7423804f99297291c02b4e8098d87034e6492644380a1363ae566c45c88f529d0402d4c6c58181013e64b588c483bb0dd92221005b8900a101206cc876d0c90094e7455038380beedbab222005d8ae0a120606d447ec9208015e83b101c182b91dca01e100d6a4e1195222ac4c70c909a05568b76064482bb11c2a244005a92f11201002a4f7e9cc82015a6bb6a88180af3219d2e500519d159242406e4278c0c09034e8bf5270680
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkedBlock exclusions 381667802 381669658 64 payload13=true := by decide +kernel
private theorem part13 : Covers exclusions 381667802 381669658 381669722 :=
  block_sound exclusions 381667802 381669658 64 payload13 (by decide) check13

private def payload14 : ℕ := 0xa749e2f321805a96d93a414129ce8aa0707057ddb75644402bef1d13162845a88fd924100aa5078b8f1d095664538345819f3a5222e3c0d69aeda25300edc28268a8e03722bc2a20300b525e22402014e992d9ab1006f3f6c80502015e6433a5ca02a949d9f2a2c05e78dd5a12a069d17ea4e0d056653c4678583b329f1e24180d3a300f9c30067cd94a090b035a9374c64889a9360323460054a2d99a61a02a4f78b141b096e2be4a70900b31212f4850157a0ec4070802bcc8680589016e33858a4881b11e1ab40703d09d1d9920602e4572b101201665bc3030301a53a4191c0805d82e16a528029d18080e16056e23e5091083a749f2a46080588d0d9160606b4e809c503035e7bb3e64701ad3a026361c155a4e8f182602bd0762418101624c33e48280b531b1606080539f053a11c067cc94b948e037213d52a0d80a732493221c0d4a2dd9242a1ae447a94e8203762b82848182bcfdb90141815d86ec9110806acc8a7068b013e74a445c780a73a2a81c1c0db8504d151c02cc78260a87016a23f6490401
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkedBlock exclusions 381667802 381669722 64 payload14=true := by decide +kernel
private theorem part14 : Covers exclusions 381667802 381669722 381669786 :=
  block_sound exclusions 381667802 381669722 64 payload14 (by decide) check14

private def payload15 : ℕ := 0xaf35f2f34300d7a0ec4830406dc07ec1396016a2c14650301ab49b2c26300d6a0e58a20e0ebce78c0587036a2425648700ad45cab2c2c05f7cdd1151202d44869c681016e1413628401a9320ad58781d3a4f17990c067ce9488b8f055a4c5609c700ab3a02b32040598f04c150e0aacc84b8f9e0f760bc3a64c00b12e01a2418053a4fce94200ee4570a139f01466476a84080b915e1510180cf9d1da1b1012a5074c94160179fb64028101af45ba42e1c0569d013890c0294e90589890d7223c4888784b1261a01a1005d8ae0a120802c4a78c521f01760376a74b039f364b10a101d49b0191a3006a516ccd30d036a3404480182b715f2538480d996f0c0c0c0ad497894b95015e643402c481bcfdb1d343025996ed08a0c0e94c8eccb0b013e64a6290380b325cb5464005996d97271e02ec56c80d9a015e6be5e68600af41d890608053a4f95230406d45828ca060156936584c6009f3252e52381579cf180b0e02a527854805015293a5084b00a33a2391e14057a0d96a23002dc2826c50801761bb2444202
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkedBlock exclusions 381667802 381669786 64 payload15=true := by decide +kernel
private theorem part15 : Covers exclusions 381667802 381669786 381669850 :=
  block_sound exclusions 381667802 381669786 64 payload15 (by decide) check15

private def payload16 : ℕ := 0xab3611f36400d2991d996160aec070d4b0b016e2b85cb0280b911ea53a0c0529f057270c02e446cbd61a036e0bb60bc603a33252a282c0519d24c8b0e06a51788d10901466c75880681a13a4a842640d4a4f0a900a0aa5274a1096056e03f609cb01b5121a71a0805a8d011200802ad16ec0c89075e5c45068780af3202e385c0549efd3990602ace80acc8201466c84c94780a92a32d46741d88d0d9160802b4e809c5040179fb7221c280bb01dad2424051991daa10402cc97cacf0401760bd3c30283bb05e1d32600dd88d96070202cc682a0b0b01722b8509cf81ab262b612040569ceda970c0ef3d72a1007076a6362c10080af39fa11a14057a2dd2170e06b4e809c4860379bb662c0500a5460a53c4c05b86f99091002aca86c5692016253c6290f81b11e1312e28057990d00b120aec37650488074e5ca360c080a13a3b3240c15c8ae5620240aec07a9d01809568376a5c980ad35db5441005c88d97ac3402bcd76c8d96074a6476658581a33a499161c0549ef589e30028cd8eb100d01427495084c80
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkedBlock exclusions 381667802 381669850 64 payload16=true := by decide +kernel
private theorem part16 : Covers exclusions 381667802 381669850 381669914 :=
  block_sound exclusions 381667802 381669850 64 payload16 (by decide) check16

private def payload17 : ℕ := 0xb719da722140529928d8a0402c4b806498e0b4e93e548c180ab49b2a42742df78e501f0c02ad074c500f014a6c75064b01a92e41f2e2405b84fd5a30a02ad06ed4b9305761ba5434080b911b2f5868156991119a2e0edc48050809075e5c5241c080b715c2e58140d3a4e99a12c02e4578508810179fb72028303b529c29482805b90d95a20202ec27868b0f09528bc4688481af45c203218054991549d0a12d4484ac90e055a8b95658582bef9ba22a241569718f131a0284e8ecc904016a5ba325c080b90df921c280589110f1d2c02a4f7e9cc83036e33e2e44500b701fb0504c054971590d1412c4686c8b040376236581c100af2a038282005d80ed6921206ac98ad8482015e83b1210080a941e31284835a98d8b040402ec17874d8d01426ca4630300af31f305a4805e78e1424260ea4b8ea0b070d624c34034202a9361aa28240579cfd08d0a06fbe7264b8e13526445a88883b11a22b485c0539728d83040294d8ea0c96014a64a3628080ab3dc334e140588f098971406cc67ec878801662c35268703
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkedBlock exclusions 381667802 381669914 64 payload17=true := by decide +kernel
private theorem part17 : Covers exclusions 381667802 381669914 381669978 :=
  block_sound exclusions 381667802 381669914 64 payload17 (by decide) check17

private def payload18 : ℕ := 0xb719c2c52441d89ce13182c02b4f74c0f8e015283d5e6c800ad2a2ad18200dc84fd1111c02d4a6ead09a07665b66460380b139ca52a380d98d0921b1402e4174b14a83b5a83c3e74e00a53a4191c0c0db8ced3910a0694c946c50203665bb4054500a749f2a460c0dd86e950d0402fbc7280f86035683a6280781a545fad4a6c25797149070402dc27ead185037223d4a74182b915e142208056a0f52070202f3c70acd95016e4365688100ad45b2c42444d4a2f11a2120abc98e78c09016e1bd6654789b511fb248201da94e14a41406acf72c94920379db66078604b51a022401015a96e8c970402ec372a528a015e6405c70b82a93dfa7320c15e7ed900a0602b4b8c7898d03427476648201a741fae4a4005f78e880f1a02d4a70acd9a017603b5a48482b719f1722280d7a0ec4840402bce70cd4a00b466c56a6c283b139ba640500579501c141006cca769ce09015a5455a30400ab3619324100d6971541b0e0ecc58690f9c01627394a54700a13652318180d798f982d2406f376cc580a054a7483238180
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkedBlock exclusions 381667802 381669978 64 payload18=true := by decide +kernel
private theorem part18 : Covers exclusions 381667802 381669978 381670042 :=
  block_sound exclusions 381667802 381669978 64 payload18 (by decide) check18

private def payload19 : ℕ := 0xbb11c28325805c88f529d080294f82b541201568bb3a48781b705db05e3024f9b2ce9404029cc9250705035a8ba4a54781ab45d9b303c0d994ed39c120a9cd84c9386037223d4e4c300a94dc2622280df76d96111602acd829890a01467484a7c600a7324272e3805d86d97a11012a4f7e9cc84016e33b4e44282beedca3442005d88d96060a02cc5869ce8100000000000000ad41e1f3a700d5a0e98a01e0a84e8ecc88c13760bd3c2c500b709fad2c1c05497119254002cc68298d9a015a83d481c100bb09c311e3825f7ae51141002bcb8a483820379eb95080384a749d33425815d82f4e910e02a4e7cc9611015e6bc58a0380b721b2b44080cf9d291171e0ebd17278b0b095e4c73c60481b31e0982a1c1d499059a52e0274c96cd58807565482838303a72e51b08040509d1d992080ad4b7464b82037223b5658600b12221e3a5815994f8f120c0ed4676d4581016e03f60a0982b325f9e28382539924a0e0a02b517494a8f01568bb3660780ab3ddae381c2539b099270c02bd07624202033e6cb3a50080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkedBlock exclusions 381667802 381670042 64 payload19=true := by decide +kernel
private theorem part19 : Covers exclusions 381667802 381670042 381670106 :=
  block_sound exclusions 381667802 381670042 64 payload19 (by decide) check19

private def payload20 : ℕ := 0xa92e4210c0805a890190a0202ec46cb0383015e5c52418280b915c284e7c1d59315b090602cc68494b8f034e5c85a9078db531b16080c05a8ceda8b0406bd26c5488e017213c5c74e01a7324941c14155a6d8e9218028d088b4909016a43b5e60400a745eb13e74055990d5a42602ad36c6cc0c013e6c860a0b00b139c2630581569ee981f1c0aa507abcd90054a7482c48680b911ea726180d7931ce162a3efbb6cb088b036e3b754a4580b3161a73a080539d18d0f1402fbb7478c1001527bf4e64201a7362a8420405f76e51a21006ec46cb030503625be5e4c601b5160a328181d5a4d9613180eebd78cd3150d5e73c602c383b90ddad402005e7ed90090c02a4b88c92a0036a2434e34180b71dd292a20054a2f8e9b3002fbd7288a08035e6424c64585a7362ab1a182559d015990602ec17a74887035273e64b0881ab3dc353868055a2dd8181a1e9cb946c202015293a4a8ce05a3323b5420c0598d092971e02a4b908430101568bb385c507b519db5160805a90e56a95002e4278b8e9c014e83f5c94802
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check20 : checkedBlock exclusions 381667802 381670106 64 payload20=true := by decide +kernel
private theorem part20 : Covers exclusions 381667802 381670106 381670170 :=
  block_sound exclusions 381667802 381670106 64 payload20 (by decide) check20

private def payload21 : ℕ := 0xb52dd192e0c05a94dd7080e06bcc80b8e17076653c486c280b51611f182804f9b2cf121202b51748500c016a2406428100ad3a02714101d29d20c8e0806ec076b4909076e2402a20301af41d89080c056a0f52060a02a4f7cc45070379f39503c300bee9b2e4878055a2ecd952802ac98ad8483036e2be4e443809f3a4ae22240549afda1e0202bce7e846850752743407c880ab3612130483de6ed98b0140e9d27ab0f0101468445a48481a53251b140c053a2f589f3a06acc86ad21303569b63660601b719cae4c2c0559b05312140a8ce9094f8c054e6484e5c702a53632c386405b88f95a330029cd8aa1082015a5455680d00baf9db536180588f0d7130202e4378a511f017ddba3c60801a3363ac40341dd84f0d901006cc584a511a01721b768a0300ab361230c040598d0531b340ab52708cb8c05720bd6254886b529bae101c05a8cf18290202bcb88a4a08017df374454483a9360ad162405b8ee94951006a517c74d98035e4c36880e0ea53a4191c1005693158271c0edc48054406014e7c34070b0b
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check21 : checkedBlock exclusions 381667802 381670170 64 payload21=true := by decide +kernel
private theorem part21 : Covers exclusions 381667802 381670170 381670234 :=
  block_sound exclusions 381667802 381670170 64 payload21 (by decide) check21

private def payload22 : ℕ := 0xb915e14220c0db90e54991e06a536ca8f0b01566c24618101a945b334c342569311b222402cc67eb148d037223c5444800b519e3052080d29f113240c02f3b74a4c8f0b526c15a2c482ab3a0a0121405a96e8c970606ec3764c781014a7483238202af2e2901c1805a8b08f8c14067cd9678909035a8ba4280601b51203214080d992f171b2a02f3e708d116013e6c95c80b00a7460203c40055990d7172802ad272a438601526bf6878100bcf9ca81e180df74d97243c06ad1766ca94035673c5cb4d87a749eac3c0805894fd5980a02ad17670a91014e8bd627ce82a945f21302c055a6d8d98180adc87484b01017223b5088301a5363a832581d29928d8a060694e905890d05527434a38300bb0dd2a1a0c05b8ce57261606dc76ea948b05623c35c4c100af2e2920e0c0529b1961c3206dc47cb8b9101722bc2844180b721ca9323c05d7ceda9b0c06acd848c30201721bc5288f81b91dca01e140598cfd6291a02ad17495208016a33c60a4100a53a4191a2005c86fc98c0e06d44869c683056e3ba5254402
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check22 : checkedBlock exclusions 381667802 381670234 64 payload22=true := by decide +kernel
private theorem part22 : Covers exclusions 381667802 381670234 381670298 :=
  block_sound exclusions 381667802 381670234 64 payload22 (by decide) check22

private def payload23 : ℕ := 0xab41ea4463405896fd11d2402d4a6eb848101761b66068c00b331b2444782db8900a110202c4b7e88d98015a83d481c181ad45bab424405b90d95a2060aad2747c90f017df383c507009f364ae3e60055a2e92a4100aad16ec480c0b529b65478581b52dba932543539728d840602b4988d9112036a5ba325c182bb0dd931e08057a2e0f1b220294f8899206036a33b6a2c180b31212e486c0559d050090a06ec37650581017dcb66684581a53251b1218057971480e0c06bcd7cbcd0c095e83b12101829f3659d280c05a8b051940c12cc978b8d95036e1be5e940809f364ae40580d3a30101e2006acc86b8b94035a4c75660480b5121a71a100589ce52951c0ea4e8680f91054e93c5e64304b721d212c08053a4f561e0406ace80acc84016e3b75e60380af1e32e4680354a2f90981606e407eb48880b6653a5a78b80bcf5ca54658051991daa10802a4b907cb89074a6c65870c82a93a1a51c180dd86e950d0606b507a903830175f3b6a6c302b11e1ae26080dd86ec9110a02bcd76c8e8d016e23e5c5c881
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check23 : checkedBlock exclusions 381667802 381670298 64 payload23=true := by decide +kernel
private theorem part23 : Covers exclusions 381667802 381670298 381670362 :=
  block_sound exclusions 381667802 381670298 64 payload23 (by decide) check23

private def payload24 : ℕ := 0xb329d2f30500539b154210602dc76ebcc07053e6ca4478e80b3161a73a0c0d4931d7a82e2ecca74b4f1705665bb4228381b529bae12080539d059261202ec3764480e016e2402844100bb11b2c0e100d3991582a1202e47727c98101564c56c24201bb0db3034600d79aed91d1a0aad07aa8b8b016e4b74068c00a939f3258441d6a2dd5a12206f376cc580a096e33a568cb80a53251a2a340529928d8a0802e417e8cd9301525c84218180a53e226481815c90dcb141a2a9cb946c20303567414024282bb0dd94160805d86ec98f0406bd17078d91037223d4874c00af41d29182005989097243606cc482c8d8e0175fba6870800b905eab522405d8ad921302027cd92b9016054e8c04078802ab321ae2e50152a30531e0e02bd0762038501627384c60b03b90601a1e3005797056a50e02d4484ac90e097213f4444703a73e02d482005a890d38d0806dc670c111201662c34e74180b51ddac505835b90e90960406ccb7684507013e7495870700b71dbaf301c0d996ed015140eccb785c8080176236581c200
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check24 : checkedBlock exclusions 381667802 381670362 64 payload24=true := by decide +kernel
private theorem part24 : Covers exclusions 381667802 381670362 381670426 :=
  block_sound exclusions 381667802 381670362 64 payload24 (by decide) check24

private def payload25 : ℕ := 0xbb05e1f301805895012962a0694e88c930f01723375288c01a92a2ad548c0d2a3017951a02cc67cd13120b5e7bc2e50300a13a33440780569aedaa20a02c4786b8983014e746343c503beedd1e30401dd88e8f891002c478a6090e015e7b860406009f365223c740d59b091860602ec46cb0384055683d488c682b91dc9f260805a94dd7090406d4678c1483017de365074e00b905fa61a040509f20e162002c487ecd306015264456a0780ad321aa404c3d5a4e8f921e0afbe7078a0e055683d545c581ab39f3430300529f14e932416d4480c850301623445690b84af2e22a10180529928d151a0694c946c50403720bf466c981b32dcac420405d86e950d0802d4676d458305662425c90d82af35eb03a2805797149070802ec470a0c9607762b6484c100b915e142210058930d00d0a02ec5705090501723b84438080b12a0252c5405c82f55a91206e466ea511801525455aa9180a3323b4486835c88f53930c0ed4a6cbce0b015e83b101c2819d36627243405a96e8c970802bcb82b5287035e6405c70b84
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check25 : checkedBlock exclusions 381667802 381670426 64 payload25=true := by decide +kernel
private theorem part25 : Covers exclusions 381667802 381670426 381670490 :=
  block_sound exclusions 381667802 381670426 64 payload25 (by decide) check25

private def payload26 : ℕ := 0xaf2e2920e1015b8af93910e0e9d178c111f05526bf6878181ab3dbb05c440539d0d8222606b498accc96016e43a4258180a749eac3c0c0d59901b191e06cc978bcb92014e64468a8681b11dfb15e180529b1d5141002dc672b930b074a7446498781b721d22161c05a8ef9702020295180bca8d036e3bb283c380b519db5161005894f199d2602f3b74a0d8f01565455e7c700b90de29447c1da94e159b3412dc66cd0a08015e7bb4244680af3dc3020300cf9b2ce940802e417e9868201527406270480bcfdb90141c05c8ee4f930406d468089005017deb94268080bef1b283a700d894fd3a31602a4e84a8d08016243f6698301b915e13242c05e7ce540d181ec4686c8b05015a7404e28280bce1bb058500559cf9a181806ccb72b108201664be5678280b715ea93a201d894fd52020029cc8eace8c015e6ba62b0080b709fab46142569718e93222ea4d7ed0f03015a83d481c200b531b160a0405c8ee110e0402bcb8a48384034e93d5878180ab32036323c05a8af9a8b0c029cc88d150d014e843345c480
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check26 : checkedBlock exclusions 381667802 381670490 64 payload26=true := by decide +kernel
private theorem part26 : Covers exclusions 381667802 381670490 381670554 :=
  block_sound exclusions 381667802 381670490 64 payload26 (by decide) check26

private def payload27 : ℕ := 0xb325e2f2c4c0598b0d39d0806bd0762428201664bc5c6ca83b70df2f4a0c0509d28c140402bcd74c560203566435c5ca03bef5b2644340d691199232002e427e8890a036a6362c14101b71db2b4e6c0588b099a92e029d27ab0f0305566406c64782b11e29a1e1805996f0c0c0e029d08668b89055a4c56664b01ab3dea8484c0529d119261e0aa536e84f9d01664bc5e5c901a92e4210c100588efd8af0c0694d8ea8a0803427466880f02ad35db54414156a4e510d0e02bcc8680601016a3bc6064a86b331b2a385c05b8ee95110202d4480c8486014e745487c700b31621f2c28056a2e92951e12e477280785076e3366850401af3dda122340df7ae509a04027cd9674a0403720bf4c34101a93a03138240d39d18c901e02ec56e70c8e01761bb263c180b909fa2223825994f121b0a0e9cd8c8c38601527425468401b3161a73a1005894fd4221e02b50787ce9c09623436458281ad3a02714140d79ae98ac0402ccb7680a8a097deb64c88680af41d890a0405c84fd1121402d4c6c58282014274a3050080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check27 : checkedBlock exclusions 381667802 381670554 64 payload27=true := by decide +kernel
private theorem part27 : Covers exclusions 381667802 381670554 381670618 :=
  block_sound exclusions 381667802 381670554 64 payload27 (by decide) check27

private theorem group0_0 : Covers exclusions 381667802 381668826 381668954 :=
  join_cover exclusions 381667802 381668826 381668890 381668954 part0 part1

private theorem group0_1 : Covers exclusions 381667802 381668954 381669082 :=
  join_cover exclusions 381667802 381668954 381669018 381669082 part2 part3

private theorem group0_2 : Covers exclusions 381667802 381669082 381669210 :=
  join_cover exclusions 381667802 381669082 381669146 381669210 part4 part5

private theorem group0_3 : Covers exclusions 381667802 381669210 381669338 :=
  join_cover exclusions 381667802 381669210 381669274 381669338 part6 part7

private theorem group0_4 : Covers exclusions 381667802 381669338 381669466 :=
  join_cover exclusions 381667802 381669338 381669402 381669466 part8 part9

private theorem group0_5 : Covers exclusions 381667802 381669466 381669594 :=
  join_cover exclusions 381667802 381669466 381669530 381669594 part10 part11

private theorem group0_6 : Covers exclusions 381667802 381669594 381669722 :=
  join_cover exclusions 381667802 381669594 381669658 381669722 part12 part13

private theorem group0_7 : Covers exclusions 381667802 381669722 381669850 :=
  join_cover exclusions 381667802 381669722 381669786 381669850 part14 part15

private theorem group0_8 : Covers exclusions 381667802 381669850 381669978 :=
  join_cover exclusions 381667802 381669850 381669914 381669978 part16 part17

private theorem group0_9 : Covers exclusions 381667802 381669978 381670106 :=
  join_cover exclusions 381667802 381669978 381670042 381670106 part18 part19

private theorem group0_10 : Covers exclusions 381667802 381670106 381670234 :=
  join_cover exclusions 381667802 381670106 381670170 381670234 part20 part21

private theorem group0_11 : Covers exclusions 381667802 381670234 381670362 :=
  join_cover exclusions 381667802 381670234 381670298 381670362 part22 part23

private theorem group0_12 : Covers exclusions 381667802 381670362 381670490 :=
  join_cover exclusions 381667802 381670362 381670426 381670490 part24 part25

private theorem group0_13 : Covers exclusions 381667802 381670490 381670618 :=
  join_cover exclusions 381667802 381670490 381670554 381670618 part26 part27

private theorem group1_0 : Covers exclusions 381667802 381668826 381669082 :=
  join_cover exclusions 381667802 381668826 381668954 381669082 group0_0 group0_1

private theorem group1_1 : Covers exclusions 381667802 381669082 381669338 :=
  join_cover exclusions 381667802 381669082 381669210 381669338 group0_2 group0_3

private theorem group1_2 : Covers exclusions 381667802 381669338 381669594 :=
  join_cover exclusions 381667802 381669338 381669466 381669594 group0_4 group0_5

private theorem group1_3 : Covers exclusions 381667802 381669594 381669850 :=
  join_cover exclusions 381667802 381669594 381669722 381669850 group0_6 group0_7

private theorem group1_4 : Covers exclusions 381667802 381669850 381670106 :=
  join_cover exclusions 381667802 381669850 381669978 381670106 group0_8 group0_9

private theorem group1_5 : Covers exclusions 381667802 381670106 381670362 :=
  join_cover exclusions 381667802 381670106 381670234 381670362 group0_10 group0_11

private theorem group1_6 : Covers exclusions 381667802 381670362 381670618 :=
  join_cover exclusions 381667802 381670362 381670490 381670618 group0_12 group0_13

private theorem group2_0 : Covers exclusions 381667802 381668826 381669338 :=
  join_cover exclusions 381667802 381668826 381669082 381669338 group1_0 group1_1

private theorem group2_1 : Covers exclusions 381667802 381669338 381669850 :=
  join_cover exclusions 381667802 381669338 381669594 381669850 group1_2 group1_3

private theorem group2_2 : Covers exclusions 381667802 381669850 381670362 :=
  join_cover exclusions 381667802 381669850 381670106 381670362 group1_4 group1_5

private theorem group3_0 : Covers exclusions 381667802 381668826 381669850 :=
  join_cover exclusions 381667802 381668826 381669338 381669850 group2_0 group2_1

private theorem group3_1 : Covers exclusions 381667802 381669850 381670618 :=
  join_cover exclusions 381667802 381669850 381670362 381670618 group2_2 group1_6

private theorem group4_0 : Covers exclusions 381667802 381668826 381670618 :=
  join_cover exclusions 381667802 381668826 381669850 381670618 group3_0 group3_1

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q lower upper outside
  exact group4_0 q lower upper outside

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := Tail88.answer
