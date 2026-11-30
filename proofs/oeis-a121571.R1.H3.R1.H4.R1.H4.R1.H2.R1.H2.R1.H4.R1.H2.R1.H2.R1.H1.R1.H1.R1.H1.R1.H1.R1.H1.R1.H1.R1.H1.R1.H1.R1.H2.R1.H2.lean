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

private def payload0 : ℕ := 0xa54602e38280d39728d850202bd26c5490a016e1be642c0809d364b64c040539b191870c0ae45785440701623c35c4c200af2e130283c0559b0c9901c02a4b9080a81014e6c55084201beddb334a5c2d3a1091962a02acd848c3040175fbd5c5c700b909fa2242815b86f97a5060684e9460a02036a33c60a4200bb09c2c484805990f591a2c02b488cc919003567b760b8882a945f1d366025b8ed95a73606c4584cd497035a7bd505c909ab3a02b32101d88f14d0f0c06b5170acd91016a2406428200bee9c2d40240559ef54242606f3d7295196076a5375c24180af321a0180805497210860806dc48050883016e3ba5444100b129e333a4c155a0f12a13802b52728868703624be6898b00af35db23a341de7ad969b1c02bcf768488d056a2406424301a73a2a43e380d399119ab1e02a4e80c4e09054a8c05c70500bcedb303c302da8d011200a0afbd7284d02034a7c44c90303b129fa7462c15e72dda9c2a029ce8c6480f03761bb282c180ab2a4141c1c0588d0d9160a0a9cd8aa1084014e6c6461c301
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkedBlock exclusions 381667802 381670618 64 payload0=true := by decide +kernel
private theorem part0 : Covers exclusions 381667802 381670618 381670682 :=
  block_sound exclusions 381667802 381670618 64 payload0 (by decide) check0

private def payload1 : ℕ := 0xa935fb43c100db92dd01a300efbc7090e0901664404844680b721d212c10053a4f561e080695180b8e0a054e5ca3614100a5420b1281805b86f990b040274d92d9302015683d4c84581bce5bb538541588f098961a02ec3765058305625c03448380a92e4202a0805b82f5a9a2c02e447a94e8501762385450400b91dc221c0c05797098141e06acd864c80e03762b6484c181ad3a027121c0598b094a23412a4b9078c16017603d5608080bafdeae2e380dd7eed723281ee41806878c076e3b6569cd82b519e3052100da96e14070c0284f86e410101527bf4e64280b32de18181c15b92dd1911802a4a8cb519d0b4a8444c68a80b32dda1141c1d4a6dd09f3a0aa52785c40101563c66e80900b51203214100dd84e15a63a02ad07a9118d07723b93e4c180bef1ca42c3805a8b051940e02dc67a7cb920b526bf6878200b71dd2a22080da89019090c0aad0789509c03662c43e58502a749eac3c1005f7ce0f141c0ef3d6cb4d8e034e93c5e64380b909e311e28055a6d8d981812ad07a9908b01724363e68783
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkedBlock exclusions 381667802 381670682 64 payload1=true := by decide +kernel
private theorem part1 : Covers exclusions 381667802 381670682 381670746 :=
  block_sound exclusions 381667802 381670682 64 payload1 (by decide) check1

private def payload2 : ℕ := 0xa52a4b52e0405b86f97a50802a4d888088901760bb485ca80bef5ca1340c05f78d941d380e84d8cc169d01720ba6890901b121fb34c181d499115a81e0ec4e6cacd09114e93d5878202a34212c527c0529d20c8e0a029d278bcc87056e4b73c74a80b32202422340d3a4f95230a029517acd58a01623c06c40605af35d31580c055a6d8e160c02dc37cc8582033a6c96c98101b719e232c2c3da98d8b050602c4784c4b0d035e5c26050782b12e01a241c0d497210150406dc17ad4d1603625bb5e8cf80bb11c2a28200dc8ee110e06068cc9684681013e6c96218080b919ba944601d69d013890e06d4678c148405525c83c60b01b321eb2345815c84f5799282674d989c90d074a64a305c780b51df2e060405c84f18181216d437ed510c013a6cb6260503a949e171008056a2e159b220adc96e8c88c037dd385a80482a54222634540d49511c1c1202b498ca939f01467446a88f80ab1e33740480dc82fd30d0602e4174d1212014e64560a8483b91dc9f260c0df78e52161c06d45828ca07033e7495c44484
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkedBlock exclusions 381667802 381670746 64 payload2=true := by decide +kernel
private theorem part2 : Covers exclusions 381667802 381670746 381670810 :=
  block_sound exclusions 381667802 381670746 64 payload2 (by decide) check2

private def payload3 : ℕ := 0xbef1ca03e1c05a86fdaa2180adc774a8883016263e4468601b12e0172a2005d86eca0b080694a92d4b8201762b6484c200a93a125441805998e519a1c02bce7cb090e036e23a6a70a80b331b264270058930ce992402dc37cbd28403526c44044481bb05da42e540df7ae509a0606c49866cc98015e8b84064380b915e15120405f78e121c120acc8809088d057dcb66291100b11a1b22c141d79ef0d0d0e0294e9064705034a8416250302b725b9e3a540d7a0ec4850602ec36ead30c0179c3668a4400a13a518280c0579ae98ac0606ad36c70b06036e2402844200b705eb53458155970da1a2c02d4c6c5828303723b84438182a3325a11a0804f9b25886040284d948c607014e93e566cb00b12ddaf467c0db8ee55242a02ec1787cc06073e74a4460401ab4db1e1c340d3a10cd8d1426d477cb8182014a8c05e54683b52dc280e181579ef0b940c0ec4c7c88d0c0179fb64028280bb0dd94161005d86ec98f08069508898d15055a6bf586ca80b11e29824381d79cf96121c02ac78cdd012056e33d3e5c80e
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkedBlock exclusions 381667802 381670810 64 payload3=true := by decide +kernel
private theorem part3 : Covers exclusions 381667802 381670810 381670874 :=
  block_sound exclusions 381667802 381670810 64 payload3 (by decide) check3

private def payload4 : ℕ := 0xa7460232e440d29928b952802ec3764880a01761386060700a94dba13e741db8cf8c8a0402ccb72b108401722bc2a20305a945bb430480d29d1162b4202f3f6c8050505564c75c64700ad3de2a2e5805f78e501f0e06a52785470d01760bb4c3c500af39f2c243815c8ee110e0802cc5887cb0a07527bb647cc00b711dae4e400549d092a20c06ccc728cd0e037deb94268182b711d3538540db88f189b0c02e457854482016e2402648580b521ea74a3005d80f93981e02e4572b10120b624c33664c01a3421ae4a280519b2510f1c06dc96e78e95056253f5088783bee5b3148880d7a0d98192a02c4c70b958c015e6ba62b0182ab4db1c2c1815f7ad93221a0ebd0762428303761b75698601b91dc9f26100509d28c140606ec36cc0d18097213d52a0d85b71201422100d896fd11b3012acb86d0d16034e8c0465c880ad262b332581d79ce98a83e02e437e4478c01426ca4630381a749f2b36580db8504d151c16dc772a921503528b76860900b12a026322c0559520a0e0c1694c9460b8f056e33e3228080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkedBlock exclusions 381667802 381670874 64 payload4=true := by decide +kernel
private theorem part4 : Covers exclusions 381667802 381670874 381670938 :=
  block_sound exclusions 381667802 381670874 64 payload4 (by decide) check4

private def payload5 : ℕ := 0x9d365b032580df7ae509a0802a4e82a101a03427c3720c100b11dfb54c340549f00e9a2802e447a9c987015a4c46a90588af39d31507c15c86fc88f180a8d082d0789115293c2e20180bcf5c2b2c2005a890190a080e94c945ca9403761bb2440501bb11b2c0e140579ae98ac0802dc67c6450203564c56c24280af2a2294c3005b8ee9511060ad4c6c5828401625c02e54402b1260a926300569ef15172c06ace827c888015e4c73e38300bef9c992c4005d8ae0a120a12a4a908d11901666364c84e02b331c9f3c5405b88ed7272006e466ca538101527c0404c609b70df32160c04e9b25b260602dc478c4d8603722bc2a24101b52dc243a6405a8ef97040202ec07c9cc0f03525c84054180af1e2b52024051a10d7251406cc978bcb13075e6be5e68605af41d890a0c156a4dd1201e02a4b8ea0b08013a6cb6064b00a73a0b24c242549d054203402ec07aac181015a446648c803a7361324e1c05a890d38d0a02dc76cad39b07622c266a4b83ab3203442681509f0dc8302029d27cacd9605567405664280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkedBlock exclusions 381667802 381670938 64 payload5=true := by decide +kernel
private theorem part5 : Covers exclusions 381667802 381670938 381671002 :=
  block_sound exclusions 381667802 381670938 64 payload5 (by decide) check5

private def payload6 : ℕ := 0xa541fb3541c0dc8af0a110a02dc2826c586034664b42341809f364b10c0c054971d416100aa4e868cd8a035a7be4864581a93a0a840681559af582e1402a4e80c4e0909567413e40580ab49d201e3405a8d011200a12d4b7464b85015a6bf5a68500a13e1b906080d88efdaa61a06a4f8074d140379db85091000a5325172a501509d28c921c02ec270c0c0e0579c3760b0a04a949e17100c0de7ae15961006bd07624284015a5c36090b00a53a22c56841509d28c140802bcd74c560403720be5e48580bafdbb54e3c05795114a61806ec1769878a05529b8427c580bcfdb20121c05893054931806a4f76c8f98056273a3048500b919b294e0805f7ce4c96200694c946c50501567bd566ca80b711e313618155990d4a72a02dc4804c90b056a3be5c10100bb01f27303c15b86fd593240274d92d9303034a83f66a8380b919c28421805497210870202bcb84c0a0f0756545569cc80a9360ad18040549d0d19b1402b4f7c90c8b014e8424658a83bb01eab060805d7ef57171c0eec372b0a0601525c75058401
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkedBlock exclusions 381667802 381671002 64 payload6=true := by decide +kernel
private theorem part6 : Covers exclusions 381667802 381671002 381671066 :=
  block_sound exclusions 381667802 381671002 64 payload6 (by decide) check6

private def payload7 : ℕ := 0xad45d252c2c054a6dd09f3a12d458478c0201569b63858303ab3a11a1e240d49ef19181e1adc4805440703761ba5434281b3120354204057990d00c0806f3e72a0787014e7416680d00b71dd2a22100d69ef9219160a9d27e74a81016653a5c6cc00a3325a11a0c0cf9b258860606c4582e0a0f0d565c6486ca0abef5ca1341015c88ed4220e02acd7ac170a03623bf6a98682ab3a09f202c0d5a4e900f1a06ec3764c784076a5ba325c281ad35fad34280d39b191870c12a52785c4030579eb85658402af3dcaf32440529525a97060284e946490e0375f3b6a6c380af35d315810157a0e55241802cc67ccd491015e5c51e34600ad2e1b048580da98d8b05080ae436ed140701566c2461c080b905f2f242c0d896e9a9f1002bc98e7c706056e14054705009f324b05e2405e7ed90090e06dc87484b04077603e4e54a00b139d1824280dc8cd94a7040695082c4a060756742343c480ab3deab36540db8900a880e02ec374a868501525c8421c100b51611e30040589700d120e0ea4d82b4602016e3ba5444200
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkedBlock exclusions 381667802 381671066 64 payload7=true := by decide +kernel
private theorem part7 : Covers exclusions 381667802 381671066 381671130 :=
  block_sound exclusions 381667802 381671066 64 payload7 (by decide) check7

private def payload8 : ℕ := 0xa13e1b90808057a2e10190e0ee457854483033e64960bc482a53e226481c0598b0d39d0a02ec07c9ca94056a5b94a68780a949e171010056a2e159b2212ec1788470a015e5c52038380af222b31a2c0d6a2e92961606dc47cb8c8101723b74a48400b531b14242405a87095a62802dc774a888405565c36868b03a749f9d2a08055a2ecd9724028cc96846830579f39503c381a73a0b340680d3a4f959b2c0ebc98e78c090b66340529cd80b519eb334180598d0539a1202ace827c80b054e5ca3614200b719f19140c05b86f990b080274d92d930401622c36a4c587b131f2234301da8ceda8b0a02fbd6e8d001015e4c17070b80a92e4202a100569afd61b2a0ed4a70acd9a0b5e73e5848703a72e5182c4005c88dd92626027cd9674a05016e1be5e94203baf9db5361c0d59b091870402e45767ca0c017603d5610080af2e28f1a300dc8af0a890602a537084f8b05721b768a0381b116133525c2000000000000284f86e4201014a7c45478880b70a02a38280cf992582f1206acf7aacd95055e4456634580
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkedBlock exclusions 381667802 381671130 64 payload8=true := by decide +kernel
private theorem part8 : Covers exclusions 381667802 381671130 381671194 :=
  block_sound exclusions 381667802 381671130 64 payload8 (by decide) check8

private def payload9 : ℕ := 0xa3325a11a1004f9b258860802dc476b93900772336529c180ab49c2446381569ef13212c06bcd7e84f97016e2402a24080b915e15120c15b8900992160ed477cb8203015a9365074080b52dc280e182509f0dc84040694f88a8f11054e6c55084280b725ba3223025a90d9aa71202cc5869ce85035a8ba4a58582b711f2e3208054a4f0b880806bc986d4f0a014a64a3624380af2e2901c1c0d497119254016e47727c98407662406a84101a92e32c382005a98d8a121206f3c72acc910175ebc5eb0b07b12a0214054553a4fce950406b4a82dcf13015e73a62a0f83ad3dea53a680529f0d523441e9d278bcc8709468426298800b31a0294e6c0d497210860a02cc6829cd09035e3c65c8d007bef5ba340080559cfd7941802dc37cc858403567413a68600af320a9262805c8af0a880e12d4676d458503527434a38381af260b8385c0d497210150806ebe76d4d8705666394668703ad3de26425805d80f55840402e446ec9313033e6cb3a50281a54619a325c45c86dda280e0af3f6e3c60801722bb3e50601
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkedBlock exclusions 381667802 381671194 64 payload9=true := by decide +kernel
private theorem part9 : Covers exclusions 381667802 381671194 381671258 :=
  block_sound exclusions 381667802 381671194 64 payload9 (by decide) check9

private def payload10 : ℕ := 0xb131c333a400d59315b090a0ee4274c9410015e641524c502a935fb43c140539321c1b2602ec17880b07015e5c25e70b00a5362af4c580d3a4f561e0a02d457cd0e1a015a7bc4c84b02a9322a93a1815b8900a8904027cd92c4304033e6c860a0b05b919b294e0c0d6a4d941d0402bd06cbd010016a4be3a5c780b325eae2c200da92e57282226a4b9084383015e8b64884080b11e1ae26140549b0568c0602c4a7ea5081015293c2e20202a7362a842140dd86dd3a5440294a92d4b8401566c24618280b719f19121805b88f97190406ec46ea8f12017623a3e2c080b519e30521405c82e9a242412acf70d120e01624425860302ab45d9b2e48154971961c1006b526c9ce171179e395664881b915cab466c6d59d015990a0efbc6cac98b015a83e3c3c500b51203214140569ef529d3406bcf6cb940101626386674800a3421314c400ce9b25b26080aa4b9084305034a74458ad083b519db516141529d1d2191402a4a9260b87014a6c55e98b00ab49bab243805799054931406ec470a8a08094e5ca3058802
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkedBlock exclusions 381667802 381671258 64 payload10=true := by decide +kernel
private theorem part10 : Covers exclusions 381667802 381671258 381671322 :=
  block_sound exclusions 381667802 381671258 64 payload10 (by decide) check10

private def payload11 : ℕ := 0xab262b43a6c0df78d9593160abcf785ca07016a2406428282af3de1a1a1c2579ed97280406c4c70cce90055e83a4884686af41d890a101d49b0191c0202f386cd148809427c83c4c501ab361230e0c0549524c170e0a94d8abd316057613d242c380ab2e1b434582549afda1e0a0674d92e490e01627394280400ab41d30406005b90e90960a029d27ab0f05036a2be6870d01a53251b14141d79afd09f2e0adc480544820356643529ca83b719cae4c2c2d7a2d92210402b526ca0e82035e5c45420380b129fa94208052a0fd9aa0e0e9cd8aa108505525c8421c181bb05e1e345405987098aa2602a4d82b460303569395220080bcf5c2a400405d88e8f8b0402b498cc470b016e4b64878900af2a22c2e2005b8cf8c890c06ec17690b95094664956a8880beedb29447005a8cf18290a06e45785448401564c56874d80b911ea7261c1d69505b9e260aad072c9209115a7bd4a74d02af3db2e50080568f19a203a1e8d084c5310057de36564c581bb05e9e181805a890190a0a0684f907898a015e6ba62b0203
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkedBlock exclusions 381667802 381671322 64 payload11=true := by decide +kernel
private theorem part11 : Covers exclusions 381667802 381671322 381671386 :=
  block_sound exclusions 381667802 381671322 64 payload11 (by decide) check11

private def payload12 : ℕ := 0xb919b294e10057971131f16068cc92ad511057ddb65288e02b711e31361825a8af9a8b0e06ac88cbd619017deb74680180bb05e1f301c0dd86eca0b0a02a52749d11401624415684e81af2e2901c182da92e18261a02bcf72bcc9107526c06470100a3362b536180509f20f13140adc37cbd285015e8395490603bb01eab080c056a0ed4961002bce7e8460b01526bf6878282a726438364c1559b091870606ad36c7880601427c37210180bb09e92161c0d3952579930027cc92c1789073a6c97248701b139ca140200d5a0e98203006dc87484b0503529366458407b129fa64a380509d1d8a51002b5076a890b016e2402a20383bb0dd2a1a141d98901aa10602dc28264b8d01623c35c4c282af2e22a101c0d5a4e54880402f3d70a9002014e93f3a54180bb0dba74a8814e9b298a33c02a537290888016e33e3224302af2e2263e2c056a4e12080e06ec4747c582035a4c66238581b515f35161c05795116171006ad2748078d07760bc3e60380a3324ab54440dd86ec98f0a02c4882ad09d01722bc2a24201
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkedBlock exclusions 381667802 381671386 64 payload12=true := by decide +kernel
private theorem part12 : Covers exclusions 381667802 381671386 381671450 :=
  block_sound exclusions 381667802 381671386 64 payload12 (by decide) check12

private def payload13 : ℕ := 0xb719d2c3a4c15a90ed6210402ace7abd60a0179eb9507c8809d365314678154a6e5211100acc878cca91035e5c44c7c582b915c2c42600d98d014a7360eccb72ad31001623c5343c380ad26422402c35c8cd94a70806ec1787cc07056e1be642c203bcedca84c6805891055a13a0a9d27e7898f01525c8421c200b715cb24c200579ef0b940e0aa4d82b4604017dd36644c480bb15b242614054952139a3002d4970c130d03722376498983a93603238080da89019090e0274d96c0c960979eba4668680b915d9f28301dd80f55840606b5076a4b08035a6425874500b1221294c4004e9b25c921c0ab4e78d0a8b01569b63c40301a13e1b9080c0d29f1151e220eb4b88b1107016e3b75e60385a53a1b54838057911598d160eb517494b0b076e23e5c64180b51611e300c15a94dd7090a0284e8ec5288035a83b5448581b712014221405c82f97911a2acc480d5083036e141325c681b30e131544c15990f19952202ad272a4402036a43b5884080a749f9d2a0c0d6931988e160a74d94c519e03529b94844401
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkedBlock exclusions 381667802 381671450 64 payload13=true := by decide +kernel
private theorem part13 : Covers exclusions 381667802 381671450 381671514 :=
  block_sound exclusions 381667802 381671450 64 payload13 (by decide) check13

private def payload14 : ℕ := 0xa13a5192438255a4e11213c1aa5274acb8b015a6c05080780bb11d1f160c054a4f0a900c0294f82ad32501720bf4c34280b921b2030400559b091870802ec472a0a0a0175fb76a9c784b919d23283c05d86d96a41426e427e84b91015673d5eb0501bcf5ca83e440d2a3053952202b4f7a94e9a075e7b65ca0180a53251a2a342d1a1098a6200eacf7aacd9509665b95884280b11e29a1e1c0d591197ac320ad458478c04015673f5e50603bb0dd94161415e76e542634069d27e78a0b017de375064680b50e12f3430052a30ce161e02e477088705014e7462c50780a949b322c2405d8ad92130a06cc67eb1418017603d5610182b712015120c0579cfd08c160ae4178b921501565482644400ad49b283a0c0579711509020284f86e420305623bf6a98684a745e2a52a005891094a6200694f8899207075a73c6854581ab49c273a283da96e529a1e0eb527090481015a5c45888381a72a4af36340529d0daa41c06c49867c9060176236581c284b331ca4243c05c8ee4f930a02d4a6eb8485036a1c25698a03
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkedBlock exclusions 381667802 381671514 64 payload14=true := by decide +kernel
private theorem part14 : Covers exclusions 381667802 381671514 381671578 :=
  block_sound exclusions 381667802 381671514 64 payload14 (by decide) check14

private def payload15 : ℕ := 0xb51df2e0a0805a92f8e971e0eb4b8c70c0b134a8416250380bef5ba34010057a2d92210606ad07a9ce8901722396294d00ab49ca9100c05e7ae15200602bce78c0509014e8424850681a52a4b52e101d5a0f93170202dc67c64486075293a565c581b325dad483c0559b015a22202fbd7284d05014a7c15699281b31e0962a4405a96e121f0c02acd848c38403526c34a84080b12dd353e2025c8ce91941e06bd26c60101017213f425c881ab2a413202c053a4f959d1a02acb88c110101625bc626cb80af3db2e500c0d5951d09d1202bcd74c56050179db95098d02b32dcac42140d3a4fcf131e0acc480d5084016a2c23c60201af3dd29424c0549b0568c080afba6cc8989054e93f3c50581a749f9d2a1005b84f19a51e029518670b0f03761b75e58680b50a0363a20054a4d99161206f3d748cd0d055e5c45424100af35fa13e5c1db8900a890606b4c84b0e8a05720bc5c90a81af45b24420c05f76e51203602d477cb8281016253f5284180ad49c24120805b88fd09e16029d08490a0d014a7436a90702
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkedBlock exclusions 381667802 381671578 64 payload15=true := by decide +kernel
private theorem part15 : Covers exclusions 381667802 381671578 381671642 :=
  block_sound exclusions 381667802 381671578 64 payload15 (by decide) check15

private def payload16 : ℕ := 0xaf39fa11a180d89ce50a0100eec36ebcb0d056a1406c74402bb15c151a1c3539b191880402e437e4480901567b8669c300b31a0a7342425b90e541b1e068cd8cc520d035e8b64884182b911ea7223c057990d00c0a02dc570b9606015a543687c402b71dd2a22140578f15a910202ec17878d15075683e4c5c1009f3a3b1488c054a0f961b0202f3d70a9003034684354a5100a949e15201814f9d256971c02cc6849899203724364060802ab361230e101549b0d2a104027cd92c4381017deb94268281b915e1512101d98f04b152206d4b7090f8603526425ca1286ab2e2304408056a2d971c263ef3f6e44386016e33c426c780bce1bb058502d595209901606a4d80c8e03015a8ba4a58584b711f2e321005f76dd49f1c0284e9460a0501527be6224400b909d3250401d3a4fcf14160afbc6ea0c8d055e73f4234300a54619c2c3c1579ee94a12606ace828050101529366458482b515f3438681d3a4fce950806dc278cd28f036e2402a24182b721ca8363c0519b198a41a02aca904c888054e6c64620080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkedBlock exclusions 381667802 381671642 64 payload16=true := by decide +kernel
private theorem part16 : Covers exclusions 381667802 381671642 381671706 :=
  block_sound exclusions 381667802 381671642 64 payload16 (by decide) check16

private def payload17 : ℕ := 0xb525daa301c0dd88e8f8b0802b506eccc9601527424a88380bb01eab0a0405c82fd2921e02d4676d450803525c65870404b325db038380dc8ce52a31a02fba6eb12900d427c37214080a13a3b04a5c0578f159a13802bcb80b94a50d6253e644c480af3db2e50100549d0d28d101e9cd8c8c4020346841683c580b709fab461805b8af531f380295082c4a07055e3c56a44100b525ea42a1c05c88f53911e06bcc8680605035283e586c100b521dac420c05b8ee95110a06c498498c0f01568395e95200a73a2a53c2404f9d1d8a44606bcb8898f8b07664bb5a907829f364b10e0805b8900a8908027ce92b4b8e03663c12c54882a749bb54a70056a4d941d0802a4d869508203761bb263c283a5323363a2005898f901d160a9cd8c8c3860b565482640582a749f2b3a341598cf9aa03202c4b78c4d97056a4bb5460380b719e21363c0d79ae98ac0a0abcb8a4070709526c06470181a7323a7485c55a8ceda8a1002fbb6ea4f8e03664bb6070700ab3a0a0140805d84f490b0e0c0000000000014e93f3a54202
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkedBlock exclusions 381667802 381671706 64 payload17=true := by decide +kernel
private theorem part17 : Covers exclusions 381667802 381671706 381671770 :=
  block_sound exclusions 381667802 381671706 64 payload17 (by decide) check17

private def payload18 : ℕ := 0xad41cad4c740549721087080ea4d80c519701623c35c4c284a7324941c18055a4e54880802f3d70a9004015a8b6568ce81bb0dba74a88256a0f8e151c12ec07aac282016a2406424383b519db5142015e7ae919a1a0ebcb88a8483014e8c04664080b525b2f566c0509f0dc850402e417e9490f037213968a4980b711e31361c0579eed09210027cc96b118a015a9384824180b719da722180d4a4f0b880a02bc78acd09c036a2406428284b129f3226240d79ed97280806c4c70cce90094a6c65878a00bee9b2c4a8005497157a33602dc57a98f9c036e3ba5444282af1e2b522080da92f52150e06f3e7474a8d013e7476291182a941f2c36080da90ed62106068d086a94a205624c24c60781ab41caf4a900d39d1529e1206d4b70a0401014a8c05c70505baf9eb050603d69cfd3243602dc37cc8585013a6c96c98280ab2232f58641d7a2d92210802b526ca0e8403564466c68580b129fa9421005497210150a02b516cad19d016a4b86098683b521b354e242549b0191c060acc67cd5019036e23e5c64202
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkedBlock exclusions 381667802 381671770 64 payload18=true := by decide +kernel
private theorem part18 : Covers exclusions 381667802 381671770 381671834 :=
  block_sound exclusions 381667802 381671770 64 payload18 (by decide) check18

private def payload19 : ℕ := 0xb3121af345805a96e14080406a52749519c0d723385638080ab320b13e5405b86f990b0a0a74d92d930505527bd6084600af45b2442101588f098961a16ec076b488e036253f5284202a92e4202a14156a0e56a63a06b516cbcd0801526c0628cb81b91dc221c141d1992d08d0a027cd92c43050179eb85480201bb11d1f1610153a3011990402bc98e7c7070175f3d6094f80b70deb32c300559520991100eb4a8e68609076a3be5c14180a53623636200559b052950e0284f86e428203427476094b82ad41e252e1c05b88f189b0e06bcf7684908033e64b588c501ad49c24120c0dd82d97a5422ea52785c40503526c06470200b32dda112200509f20f131412ccc729090f076a4bd4854382a92e1b7425805f74d96254006a4b8abd19b034e93d5a68880b906019262405893093181e0aad072bd2a4057213a6a64580b52dc281008057a4d8c030202a5272ad301014e93c5e64385b71201512101588f14d0f0e0ead07a9908b0b4e9376a94e02ad49b283a1015d80ed6911c02b4e7e9921b036e1be642c281
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkedBlock exclusions 381667802 381671834 64 payload19=true := by decide +kernel
private theorem part19 : Covers exclusions 381667802 381671834 381671898 :=
  block_sound exclusions 381667802 381671834 64 payload19 (by decide) check19

private def payload20 : ℕ := 0xbb01e25447c0d893093152806bc984bd72101527415654080af2e2901a240d39b059293402ec372b0a07036e4b9305898baf49b1806080dc8ce158e0402aca904c80b074e93e5674683af2e12f3c400529d1d28e02029517acd58a0b565474274483bb01dad2238155990589f2a069d18080e92195a8395a98e82a94dba8282405a85055a84602bcf74a509307567414028180ab49ca9101015a90ed62108029d27e74a84077df393630480b511fad528805996d991622028cc9684685033e6c96218281a736323100c0579711509060abc88cbcb9601568b85e5c080baf9eb04a7c0dc8300d110202a53709878d01761b65a84e00b51df2e0a0c0d5a4e521d3602acd8294a87036e23f4278583a949e171014156a0f12970e06ad07c98b83014a5496a5c280b70a09b161c0569b014201e0e94d8cb0f14057603c4a88f80b1261262a5005996ed0891006e486c80c10075e5c52034480a9361a5420c05d86e56140e02e46748ca0f075e936300c100a949cab4c0805c8300c931206c4e728500809565c46088180
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check20 : checkedBlock exclusions 381667802 381671898 64 payload20=true := by decide +kernel
private theorem part20 : Covers exclusions 381667802 381671898 381671962 :=
  block_sound exclusions 381667802 381671898 64 payload20 (by decide) check20

private def payload21 : ℕ := 0xb12e0172a202d5a0f9317060ae477084b8201723b9403c300b725ba0380405c8aed0121606ec0789511f05624c24c54a02b122223262c0549d055950402dc86cb480c015e5c454242009f364b10e0c0d98b0d41c0e1acca7890d8601662c3545c480a53e1284e940569cf1a1516129cd82c949a034a7474a38100ad49c2412100579701a930202a4f7cc0b89014a6c84448500bafde2c3a70053991981d1402a4f7ac108c05627375450800b32dd2b2c4805d86eca0a1002e436ed121f01624c3403058000000000000057951159f2e02d4282ad423035a4c75280a88ab3a0a0140c0d894ed9a03a02d4876b1084034e93e566cb05bef9c9b18240d5a2e17970402ccb6cc8b1103720c03444100af41d8a04040539b191880606dc67c64505016263e4070a00ab360a52a1c152a1058940e0ebc78ad488301529b84c3c681bb0db3038040578f196a72802a507cb0d83015a6bf586ca85b915da0242c0579cf96121c16a4d80c8e04054a64a2e58980b91dc212e0405b8504d8b0e06cc976b520f073e6c9621c180
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check21 : checkedBlock exclusions 381667802 381671962 64 payload21=true := by decide +kernel
private theorem part21 : Covers exclusions 381667802 381671962 381672026 :=
  block_sound exclusions 381667802 381671962 64 payload21 (by decide) check21

private def payload22 : ℕ := 0xa1363354a3005996e95991002e466ca921e01568b7623c700bb01f272e480d78f15a91060ad497a90a8707761b66070101bb0dd92221805d88e8f171a02dc96e80e020179f39487c781b905e2d44780d5a0e57a5480ead16cb919e016a5b85020180ad26421405805c8cd94a70a027cd92c4383056e2402a24203ad41e26282835891111931606a4e82aca8203567414024300b51df2e0a1005d80f93981e1694c8cd8e88075e5c06a4c100b3161aa2e240d29f094274a040000000000015e5c25e78802ab49ca4422c05f78e898c1202d4480b141701527be605c481af35f2a506805d80f55850602d4280cd1a1013a6cc4a745009f36432463005996e95962406ec3765050803721b76890f81a13e1b90a0c0559cf57ac1412bd070b0c13016a23f5aa5102b32db322c441579ce98a83e16bd26c60201016a23f629cd00a53e0b1442405791197972c0aad170bcb82037603e4e5c900b90601a22080d4a6e130f1a0aec36cc0e02016e33e3228281b131f2038500d991012121002f3e7290f8f01720bc5a88f00
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check22 : checkedBlock exclusions 381667802 381672026 64 payload22=true := by decide +kernel
private theorem part22 : Covers exclusions 381667802 381672026 381672090 :=
  block_sound exclusions 381667802 381672026 64 payload22 (by decide) check22

private def payload23 : ℕ := 0xbb09d9f345805f7ad949b2002a4b86e0d96015e7bb42484039f325ac46281d6932109f3002dc4805080a036e33e2c48401a541fb05a380d39b1181b1402ec07c9cb92054a5c76c98c00ab41cb2482c0d09b19aa51806ccb74acc8803723365490f01ab45bb11e380de7ce521f1e0afbd707ce1a015e7ba5284984ab3a0a0141005d86ec9110c06ec47478b8d03529395698180b709e334a3c255a2dd890181a9cf84a898101568b65c8cf01b52dc28100c0d39b191880802e466ca5385036e3386448080b70df3216141d994f121b0c0acc586a8b89054a7c2509d282a92e4210e140509f20f121a02c4a7ea508407526c15a30280af2e03526080d49ef9817120aa4a8cb5296015683e4c5c200a7323303a2815d80f93962602a52785860901468445a44700a746023320c0579af95283406ec07aac28303524c76288f00a9322a93a1c0549b0d2a10802c4e7090f120f723394a8c683af49b18080805b8900a101402dc67c58908014a83f60b4700ab2e230441005894f9913120ec4c76aca1301568396490580
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check23 : checkedBlock exclusions 381667802 381672090 64 payload23=true := by decide +kernel
private theorem part23 : Covers exclusions 381667802 381672090 381672154 :=
  block_sound exclusions 381667802 381672090 64 payload23 (by decide) check23

private def payload24 : ℕ := 0xa941f2c36100d69d0129c1c02d467e9d18d035e73f4054680ab45c2f2e0c05b8edd7962202e418068883015e83b140c080a3422a62a2c04f9b258870806b4b8aa4c88017603a6288c00b712014202815d84ecf9a2c06dc67694e1201525c3706cb01a742122362445898ed594260a94d8e9ce0c01426c66a94602b32dd2b322015397253233a02d4380bd3a3015a5c36090b05a745e323e04054a2e96a32402acd848c385016e33e3224380bb11d1e2e3415c84f1818140ae418064989077deb83e70d01a73e12a26080559d0500a080694c8ccd1a1015a4c84280b02b919c2b1c0c05b8ce19120402ec57054701016e439506c784a336331483425d8adcf141c029cd8c8c404036a2c23c60280b705f324a2c4db86fd59324169d174bd625055e3c56a44200a936031465c1d79505627480284f907890d035283e586c200bafdd31546805a8cfd3a31a02b4f7c90c8b0b662c25678780ab41f262e100d7a0ec4070c02ec07c9cb130379e375a3c5009f364b10e10053a3011990606d496cbd59b07427c37214182
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check24 : checkedBlock exclusions 381667802 381672154 64 payload24=true := by decide +kernel
private theorem part24 : Covers exclusions 381667802 381672154 381672218 :=
  block_sound exclusions 381667802 381672154 64 payload24 (by decide) check24

private def payload25 : ℕ := 0xad2e22d402c05a92f13191c06bc78ad4884056a6362c18080b31203542140d891019992406a507cb0d8405566453464601a545f315820058930d00d0c06b4f6ed4709015e5bf689ca00b52dc281010057a0ec503040294b92bd1a1015a4c46e68a80bb15b2334240579ce5a263a02dc76ebcb1103720c03444181ad35db5441805d86d981c0602a4a8ea1313115a5c55264401bb01d3144600d0992989a2a1abd26c5c70b016e33b4a70901a736230362815c8ee109706029d178c8f82014a6c74e70601b721d2214203d39d0d9130202ec07aac284016a1c05e9d181a93a0ab2a0c05896f95272c02b4e7ea901901566c2461c281b719f19121c0d09f0dc850802a5272ad303056e1405470505bb15c151c080539efd8a60e0294e8e9470301564c56694600bef1c252c50054a4f09922202dc670c89020379d385c98f80b525e2632380549ef5821180eb526e88f9301662406a84280b122033324805b8ae172c0c12acc8a68c8c016e3ba5444284b1261a01a18053a4fce950a02bca82b13a4034664b4234283
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check25 : checkedBlock exclusions 381667802 381672218 64 payload25=true := by decide +kernel
private theorem part25 : Covers exclusions 381667802 381672218 381672282 :=
  block_sound exclusions 381667802 381672218 64 payload25 (by decide) check25

private def payload26 : ℕ := 0xa73dfb14c1c1529d1d28e060ac4686c8b06036e33856a5000a949e1324441529b21112140edc37cc8508015e83b1218080b3161a642240da98d8b060402dc47cb8c8503466c56a6c380b90dbb4487c1db88f94a34202b498ea50880f624c34034302a749f9d2a14155a4e8f931a02ac990a1090016e33e3038080a949cab4c10055a6d8f100e02bce7e80a8d055a5455858a80af2dfb44e500d5a4e12a03202bd07628182034a5c95e8d081ad2623734540da92dd99c2402bce72d131d03529b84474980b71dc284e381d69aedaa20c06fbe6e88a8a015e3c65a9ca03ad3dcad565405b92dd01c0602e45768090b074e743644c100a7322305c7405a87017a7460ae407ad0d93016653e3a4c700a945d2d4648153a30119908029cf868cc8b017603d5614201af2612f5c841d49d055950606c4b7ca9396035a73f5480c81b919ca546342588d0d9160c02bcb80d498301723385638182af1e2b3427025d8ae0a8e0406cc97cacf0601662c34c844809f364ab502c05b88f97190a02a4c84d0e91016e13f568c304
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check26 : checkedBlock exclusions 381667802 381672282 64 payload26=true := by decide +kernel
private theorem part26 : Covers exclusions 381667802 381672282 381672346 :=
  block_sound exclusions 381667802 381672282 64 payload26 (by decide) check26

private def payload27 : ℕ := 0xb719c32240c055a2e17970802b4f6ec158c01564c56c28100af41d8a0804057911d51c2006bd16c91085015a9365074281b521e2a4a3805894fd4a10a02c4682cd098115a4c75480880b321faa3620357a0ec4860402cc58699089053e6c956a0582b719c2b52800d49909a1d220aec4747c585014a7c53860700ab41eaa2c3804e9b3129d140ed4c6c5830203526c34884c00bb11c27383005b8cf8c0e0402b4e76d4a90014a8be62b0402b709fae18240519b250971e02ad2747c98d035283d5c74c00af49b18080c0dc8ce158e0802ad36c7880703528bc4688500ad2a2ac2c540de7cdd4202202ad27095019035a6bb6a88302bb0db30380c1589ae151c2402d496ecce12034274a3444480bce5c334838057a4d8b8e160a9ce82c5516017df374454501b91dc212e0c1569ee56ab2a06ad17670b8b01524476a7cb00a73a1b226080dd80ed6921402dc48054485017203d686c981af223aa38400569cfd520320ab526ca0e85014e7c34664581a74219b1c2c0559315b0a020294f84a13a5076e1bb5eacd82
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check27 : checkedBlock exclusions 381667802 381672346 64 payload27=true := by decide +kernel
private theorem part27 : Covers exclusions 381667802 381672346 381672410 :=
  block_sound exclusions 381667802 381672346 64 payload27 (by decide) check27

private theorem group0_0 : Covers exclusions 381667802 381670618 381670746 :=
  join_cover exclusions 381667802 381670618 381670682 381670746 part0 part1

private theorem group0_1 : Covers exclusions 381667802 381670746 381670874 :=
  join_cover exclusions 381667802 381670746 381670810 381670874 part2 part3

private theorem group0_2 : Covers exclusions 381667802 381670874 381671002 :=
  join_cover exclusions 381667802 381670874 381670938 381671002 part4 part5

private theorem group0_3 : Covers exclusions 381667802 381671002 381671130 :=
  join_cover exclusions 381667802 381671002 381671066 381671130 part6 part7

private theorem group0_4 : Covers exclusions 381667802 381671130 381671258 :=
  join_cover exclusions 381667802 381671130 381671194 381671258 part8 part9

private theorem group0_5 : Covers exclusions 381667802 381671258 381671386 :=
  join_cover exclusions 381667802 381671258 381671322 381671386 part10 part11

private theorem group0_6 : Covers exclusions 381667802 381671386 381671514 :=
  join_cover exclusions 381667802 381671386 381671450 381671514 part12 part13

private theorem group0_7 : Covers exclusions 381667802 381671514 381671642 :=
  join_cover exclusions 381667802 381671514 381671578 381671642 part14 part15

private theorem group0_8 : Covers exclusions 381667802 381671642 381671770 :=
  join_cover exclusions 381667802 381671642 381671706 381671770 part16 part17

private theorem group0_9 : Covers exclusions 381667802 381671770 381671898 :=
  join_cover exclusions 381667802 381671770 381671834 381671898 part18 part19

private theorem group0_10 : Covers exclusions 381667802 381671898 381672026 :=
  join_cover exclusions 381667802 381671898 381671962 381672026 part20 part21

private theorem group0_11 : Covers exclusions 381667802 381672026 381672154 :=
  join_cover exclusions 381667802 381672026 381672090 381672154 part22 part23

private theorem group0_12 : Covers exclusions 381667802 381672154 381672282 :=
  join_cover exclusions 381667802 381672154 381672218 381672282 part24 part25

private theorem group0_13 : Covers exclusions 381667802 381672282 381672410 :=
  join_cover exclusions 381667802 381672282 381672346 381672410 part26 part27

private theorem group1_0 : Covers exclusions 381667802 381670618 381670874 :=
  join_cover exclusions 381667802 381670618 381670746 381670874 group0_0 group0_1

private theorem group1_1 : Covers exclusions 381667802 381670874 381671130 :=
  join_cover exclusions 381667802 381670874 381671002 381671130 group0_2 group0_3

private theorem group1_2 : Covers exclusions 381667802 381671130 381671386 :=
  join_cover exclusions 381667802 381671130 381671258 381671386 group0_4 group0_5

private theorem group1_3 : Covers exclusions 381667802 381671386 381671642 :=
  join_cover exclusions 381667802 381671386 381671514 381671642 group0_6 group0_7

private theorem group1_4 : Covers exclusions 381667802 381671642 381671898 :=
  join_cover exclusions 381667802 381671642 381671770 381671898 group0_8 group0_9

private theorem group1_5 : Covers exclusions 381667802 381671898 381672154 :=
  join_cover exclusions 381667802 381671898 381672026 381672154 group0_10 group0_11

private theorem group1_6 : Covers exclusions 381667802 381672154 381672410 :=
  join_cover exclusions 381667802 381672154 381672282 381672410 group0_12 group0_13

private theorem group2_0 : Covers exclusions 381667802 381670618 381671130 :=
  join_cover exclusions 381667802 381670618 381670874 381671130 group1_0 group1_1

private theorem group2_1 : Covers exclusions 381667802 381671130 381671642 :=
  join_cover exclusions 381667802 381671130 381671386 381671642 group1_2 group1_3

private theorem group2_2 : Covers exclusions 381667802 381671642 381672154 :=
  join_cover exclusions 381667802 381671642 381671898 381672154 group1_4 group1_5

private theorem group3_0 : Covers exclusions 381667802 381670618 381671642 :=
  join_cover exclusions 381667802 381670618 381671130 381671642 group2_0 group2_1

private theorem group3_1 : Covers exclusions 381667802 381671642 381672410 :=
  join_cover exclusions 381667802 381671642 381672154 381672410 group2_2 group1_6

private theorem group4_0 : Covers exclusions 381667802 381670618 381672410 :=
  join_cover exclusions 381667802 381670618 381671642 381672410 group3_0 group3_1

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q lower upper outside
  exact group4_0 q lower upper outside

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := Tail88.answer
