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

private def payload0 : ℕ := 0xa949e15201c0539d058aa2c0a8ce88e4787015e5c25e70b05bcedbad3e240d49ef988b0202a488ed4f9605762b82a38180a73e12a260c0d595193a41a06bd07628202015e4475470802a72e51b0c0405b8ce19120606ad170bcb84035a4c75284480ab262b614080d88f01a9a2202ec36cc0e04015e8b648842819d365323e500569afd6962802ad272a44050179eb85480280ad263aa40440db86f990a100ae477084b84016a4be3c58600a949e1618241d1a1116911c0e8cd8ad4d87057623a3e2c281bef9b25362c0549d05595080284d8ed0d13014e7be68a4a00b715cb4360405b86f98212c02dc67c60702034e9386898e80ab4db1e201c15b84fd70c120694c8cc160d014a7474a38200a941eae3a600d5a0e5924160e84d9480d16015e8395288d80a945e2344280dc8cd961d1a02cc282dcc0100000000000000b719e9f2a503d8930cf920e02c4d70a8e120379db75a7c480ad41cae4e0405e72e19a41c06ec072d0f0c0d4e7c2544c180ab2a327483405c80f5a1b260acca7c7498e05568bb385c581
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkedBlock exclusions 381667802 381672410 64 payload0=true := by decide +kernel
private theorem part0 : Covers exclusions 381667802 381672410 381672474 :=
  block_sound exclusions 381667802 381672410 64 payload0 (by decide) check0

private def payload1 : ℕ := 0xaf2e03526100dc88f91942406bca84cc101014e5c94c8ce83b529d233e080598505b9804069d178c8f8303665bb3a6c080b11e0361e380578f197a62202f3b6eb4f8905527be622c100b51a0263234054a4f0a900e069cf84a8983055a5416a8ce00b52dc243e1c05890fd9a60e169cb946c30201624bf5aa0700bb15c151c0c0dc82e9a9d3002f3c7494c910179e38528c980b3161a9343835898f10a03e02a5174bd00b016a43c5494702b911d2b4e7005c88f529d0c02e467488c8e01761b66070201ad3dbb1527804e9b2991f2806dc96e80e04016e3b95294780bcf5c2a40140d19f0d91d2c027ce8cdce19016a2434e30580b525f1e2c300de78dd68f140ee427e84c81014a7474a34400a7323313258053a4e58ad1002a4f7e9cc8601426c76868981a73df3452500d1992199f2c02dc37cc1096035e5c06a4c200b911f23284805f76e900c101aa51788d10a055e4c73c60500b30a0b73008053a2f191f060284f907898a0b426ca4068b01af41ca9446c0db8cf4f97241ad4a748cf81016e2b85eace01
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkedBlock exclusions 381667802 381672474 64 payload1=true := by decide +kernel
private theorem part1 : Covers exclusions 381667802 381672474 381672538 :=
  block_sound exclusions 381667802 381672474 64 payload1 (by decide) check1

private def payload2 : ℕ := 0xa5421a942700d49efd3990c0af3f6c80506017deb74680283af49b1620200dd7ef169e2a26bcb80d498405525c65a5c401af49b171c2c1db8ae172c0e02bc98e78c0a055e6bd5c88d00a745e323e0c15996ece9b04000000000000015a7be4a34500bb01eab0a101da94e919f04069d17ea8c96015293c2a40382ad39faa40641d88f01b0f1c06cc57ed0d9a01761ba5250680a53a4191c1805a8d013191a06ec57054703054e7bf6298383a749f2a461805a96e121f0e06fbc7094b14074e5ca3618101b125fad50380de74e17263e0ee4174d4e98037dbb66888680b531b160c0c05b82f59292202c4c788501f03528ba5e80581ad35fad2c5015994f51981602d4876b1085017233a4464701a53a32b38483d69edd8a93c06bce7e84687014e93b606c900b909fa132080579cfd0151a0ea4e80b9210014a8435284e00b5121a7182c0dc8ae171e2a029cf7cd1494055e9362c40400a53a3a51a200d399198992c06a4b8cb4b8801527bf4e643019d365ab523c052991982c1a0a8cc90ccf96036a4bd4274804
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkedBlock exclusions 381667802 381672538 64 payload2=true := by decide +kernel
private theorem part2 : Covers exclusions 381667802 381672538 381672602 :=
  block_sound exclusions 381667802 381672538 64 payload2 (by decide) check2

private def payload3 : ℕ := 0xa5323b14c40057a0e91a130029d276c0d92055e9363014080bb15c151c100539f095130806dc6769c88701569384a80c83b915c2e3c5415797017294a1edc670c890403528bd4c68600bcedca84c682d49719697100ab4d76cd50d016e13f568c380bef9ba22a281d49b0568b1402b4f72b5595077dd36644c485ad3dea7344c3d39d0d913060adc570b960703723374e80f82a33a495243c05994f8e931c0e8d080e0d0d01721bc5a4c480af2e2911a040559315b080e1aac98ad8503014e8bf5464b01b1221294c402dd88e8e97222eb4a82d519c05662bf686cd01bb0dd2928340d6a4e12090a02c497eb540e05468445a48500af41d890c0c058910d49c2e02f3c70a5193056e23e5c64283b131e21407c154a2e97a0160ab4b88b500b07526416c54780beddb3444340da98d8b060606e4476acb81015a7b762a4f02b719f181c0c05b92dd01c080adc378cce8901529395880a00a73e12a261004f9d19b9c320ad44869c60b055e73f4234381a749db036480db8ce1912080294e8e9468805527405c90801
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkedBlock exclusions 381667802 381672602 64 payload3=true := by decide +kernel
private theorem part3 : Covers exclusions 381667802 381672602 381672666 :=
  block_sound exclusions 381667802 381672602 64 payload3 (by decide) check3

private def payload4 : ℕ := 0xaf2a2a5202c0529f14e181c0e94f86bcb08014e8bc647c201b32dda1160805b8ae5a1b0602a4d869508501664bc5299001ad39db52a401d7a4d8c050402ace80acc86014e7c2544c202ad2a0af5a880d597118220a02bc986d8c15015a73e6080e80b521d304e04051991daa10c02ec06ed119801661416e60180bb15b9e283825e7ed900a0c0ad458478c05095273e64ad000a1324ae5a68056a0e57270602f3970cd20e077223c5060b00b709fab461c0da88fd99f1a027cd967890a0175fba62a8d04b12602e3c48054911da9f2c0ebcb8a44682017603b5a48503b71201512141d7a0ec5040602ad06ed108b015683e4a60880bb09e911c2405797115090a06ec374a4a0d057dd3854a4b00af45b282c3404f9d257111402ad16ec478d114e93e548c302ad264213e6025b8ce15a9400eb527090485036653d4654980a34222d24280dd86e13a342029d178c8f84016a6362c18182b911dab2e080519b15a9b0e0ecc978a5320016e23e528d083a9320b62a3c0d499118152402ccb7684581015a5415eb5100
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkedBlock exclusions 381667802 381672666 64 payload4=true := by decide +kernel
private theorem part4 : Covers exclusions 381667802 381672666 381672730 :=
  block_sound exclusions 381667802 381672666 64 payload4 (by decide) check4

private def payload5 : ℕ := 0xaf1e2b5221405996e16231822ad36c74981015a6bf5a58a03a941f2c36140559cf18274c06cca7a8ca930566638447898cbb0dc274684155a0f93170a06fba70b8e18137213f4264180a73e124425c04f9b258870a02fbe6c94d8b074a7c35e58401a9322302a48157990179a2602dc572d0d83036a5ba3454480af41d234260153a4e1a263a0ed4874c1382013e7475e99280a53233058341d78d15c971c02acb88c11050376236581c300b12212a486405795099830202ac98ad8486016a53a467c180b30a0b7300c0da98d8b060802dc27ead1870556742304c600a939f3256800d59d0500a0a02a4f7cc458301624c34034304b911e2830580d3a2e992c160ed447eccf8d033e6cb3c48501ad3a02538382539728d8606029cd8c8c405015e5c52234101ad3dbb056301d59315b0a060abd076282030379fb72220080ab41f2530440dd84f488e1206d4878a928e07625bf4670800bef9ba31e04057a2d94161a067ce92b888a035e83b1218182ab41f262e140529b1d39c1812fbb6cad00b014e743644c200
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkedBlock exclusions 381667802 381672730 64 payload5=true := by decide +kernel
private theorem part5 : Covers exclusions 381667802 381672730 381672794 :=
  block_sound exclusions 381667802 381672730 64 payload5 (by decide) check5

private def payload6 : ℕ := 0xa72e51b0c0c15c82f55a914027cc96b8f1801721be5274b01bcf1d2532441dd86e950d0c02f3f6e44402036263c4280f83ab4db1d260805797149070c02ac990a4f19017df37463c101b915e1422180578f15a910a06b4f6ec549e076e4365688300b725ba038101d4a0f961b0a069ce86c8984055e5454a40582ad39f3234240529f0d796100acca7c7498e095a83a5c78400a342037402405a96e8c970c027cd92c4385036a5375c28080b139d1726381559d015990c0abd1707cc910146648667cb03ad41ea23444057930db182a0ab4e7cc101d055e542660c100bcfdb901604057a0ec4860802ec46ca130e013e6c956a0584b32dd9d360c05891095243206a4e7cc95a005564c56c24301b529d233e0c0d6951181f3a56ad07aa4c92015e73f4234305ab3a11826300db8cf8c0e0802ace828050503527be622c181b70df3212203529928d8a0c02e437ca4e960179f385434604af41d8a080c15e7edc88804029cb946c303034e6c64620281af39cb44c74256931d4a1120efbe6e8c782015e8b65058682
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkedBlock exclusions 381667802 381672794 64 payload6=true := by decide +kernel
private theorem part6 : Covers exclusions 381667802 381672794 381672858 :=
  block_sound exclusions 381667802 381672794 64 payload6 (by decide) check6

private def payload7 : ℕ := 0xb32db2d4c780539d1540d1406dc572d0d8401762384e70604a73e1a42024055a2e55a4120294e9064706076e13f5c30484af3dd9d38200d994f121b0e029d27ca91860779d395e94d01a72e431344c055a0e98a01e1aec26ec0f81013e64b5c78c01b51deac460405f6ed9a221a0eccc709898e017223b565c180bee1b324c5c055a6d8e930406b5072b938401564c85278c81a5460a3425005c8af0a110c06c498498c0f0b568395e95205ad2e2a9303405a96e14080a02e427e84c83054e7c24884b82a52a4af529005a94dd70a04029ce82c930a01724373248480bef1ba53c64051a101ba012069cc8ac150a01625bf4868900ab262b614100d49d0d219160af3f6e4058201466c84e8c680af1a2b92e3815b8ae97271802c4b7ab911301624425490c82ad39fa7482405b8cf8c0d1002bd0762430403762365098701a73a2a81a2805894f18a81002ace846098c055e3c65e98883b1261262e480549ef988b060ad468098c8d075e7bb3a70400ab49d1f26342569505aa3380ef3a72bd29a01623445690b86
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkedBlock exclusions 381667802 381672858 64 payload7=true := by decide +kernel
private theorem part7 : Covers exclusions 381667802 381672858 381672922 :=
  block_sound exclusions 381667802 381672858 64 payload7 (by decide) check7

private def payload8 : ℕ := 0xbce9b343c040588b05a292202f3d70a900509761bb2444380b905e2f3e7005a86fd8ac2c067cd9674a06034e7455034502b909fa1321005c86f1693120ebcb8a4468303664b76a9c080b31e0972a3c1d996d96a63c06bcf7674e08056e2b9686c201b3161a73a180539f0d2101206ace8280487015a9384824283bb09bb03e0804f992d71e300ad477ab118201624435270b83a74219a2e28053a10911b1602bca84cc20101762394c74882b529d233e100598505b980804000000000001665bb422c180b911dab2e0c0df70d99262e06dc86cad10605527be622c200af49b180a0c054a4e55a60a02ec4747c508016253f5660380a3422294a6844f9b2921e34029cb946c30401468406e80482b52dd192e1815295257a94806c498498b13014e7416498501b519db5161805f78dd29e3206a4f74d129c0f566426074480ab35eb5462405a94e159b341accc6e9cc0f0146841648ca00b50dfb1585804f9b2ce940c02f3e70a878101625bd5c88981bef9b262e58457971488d06029d1808cc85015683d5458704
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkedBlock exclusions 381667802 381672922 64 payload8=true := by decide +kernel
private theorem part8 : Covers exclusions 381667802 381672922 381672986 :=
  block_sound exclusions 381667802 381672922 64 payload8 (by decide) check8

private def payload9 : ℕ := 0xa33e2aa305c0589309316260af3c70a519309525c74e68080a12e53350200d49d0189c1406f3a6cd0f02016e1bf547c600ad321ab323805c86f542610028d082c9194056a1bf62b0b029f3659d28181598b0d41c1002c4582d149103467492e40608bb0dd92221c0d992ddaa70402ad170bcb8501665b65a98f02bcfdb91100c057a0ec5050202ec27a44709074e7c34840482b325d324a540df7cdd18f06029cd8aa1086013e7495c44503b329e24361c1598b0d39d0c06f3e6c9d31009567414024381af2a133080805d84dd81f0406bc98e78c0a096a3bd588c101a745e323e101d996ece9b0802d4282a94a6017dc366498b82a5364212e4405a8ee99291402dc96c8d00c136263d4c68c80b32dda1160c0d695057ad440e94c8ec53100779fb63e44480a93df3116100da90e98270602e4670ac705017623a3e28401b129fab301c0d39d05926140ad4a729d20101425ca66a0400a93a0313828053a2ed7ab1602c4b7e90d12056653b4c7ca00ab41c34362c05a8ceda8b0c068cd909d18d05526c15a2c503
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkedBlock exclusions 381667802 381672986 64 payload9=true := by decide +kernel
private theorem part9 : Covers exclusions 381667802 381672986 381673050 :=
  block_sound exclusions 381667802 381672986 64 payload9 (by decide) check9

private def payload10 : ℕ := 0xa9320b4443405a96e8d15120eec172c4b15034a7483238304af2e035261405e7edc80b0602b498eacb8f115e345725c703ad45d262804054971d39a0402a4a909ce0101527406270502b331ba72a500519f155182e06cca7698f9405526bf6878300b911dab2e100559d08c13180ef3e72a070b133e74662b4e00a749eac3c18056990d5991c06e437aa130803720bc5e7ce02b511fad52882df76d960f1c02bce72bd6a1015e83b1414100a73632310141d49d017242012cc96ed538203568b85e5c281b915c2e3c5425e7edc8880606d467cb149301569b63a4c180a73a31a1e283588d154132002fbe6e8c783034e6c55084301a72e4a642804d79ce9a8e141ead07c98b8507723b8425c280af3dcaf304805795099840406bca8a9480b076a33c60a4300a53e1af2c201d49ef1628361ea4e82aca85016a14154a5301a9361a542141dd82e58962a02d4774c948a035e9363014182b131ea634640dd88e8f8a100ac4a7eacc07056a2406428300b529ca748080539728d86080ad4874c138303723385638281
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkedBlock exclusions 381667802 381673050 64 payload10=true := by decide +kernel
private theorem part10 : Covers exclusions 381667802 381673050 381673114 :=
  block_sound exclusions 381667802 381673050 64 payload10 (by decide) check10

private def payload11 : ℕ := 0xb329bb33620055a2e92a4101adc47cad20e0146840705ca00b1261a01a1c0dd8ae0a120e06e407eb4889035e5c52234201bb0dd931e180509d28b151002cca7890d860b760b658a5080b32dcaf30240d49905a221a06b517498a02015a6bb6a88380a92a42738080579701a930a06f3f6e4058303467c55460b82af3de18203c05a8efd1922206a4b8e9cd0203761385a7cd80b32dd2b2c482d998dd3952806dc37ea8f8c055a6435664702b32dda116100569b04d922202a4e8680f910d6e33e3038203b721d212c18057a4d8c050802a5272b1014094a64a3628303a7363203604055a2e17970a0afbb6cb078e035e73960bc080b52dca23c6005b92dcf9c2022b498cc0b100b6263e4070a05a9322311a2c0539b154210c0aa527499281016a33e58a4981ab4db1d260c0da98d8a111c02c468aa0990036e4b74070280b715c2e581c25c82fd30c1602bcd7ab911a09624c34034380bb15c14241c05c80fd6911202bcb8a44684014a6c8425c882b529bae140c053a2fd5192c12b4a84c958f01665b95e60480
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkedBlock exclusions 381667802 381673114 64 payload11=true := by decide +kernel
private theorem part11 : Covers exclusions 381667802 381673114 381673178 :=
  block_sound exclusions 381667802 381673114 64 payload11 (by decide) check11

private def payload12 : ℕ := 0xb331c2626381d4a4e93250406bd0762438101526c05ca4600b531b160e0805d88e8f171a16bcc7ad1223037de365648701b905fa6182c1539f095130a02c49868068705524c76654401b51df9f3a04054951d2a34402dc670c8905016e3b75e5c780a3420382e500de7edc8880802fbc7288e0e01525446c94b80bb0dd94161805896ed89f3a02ec06ecd381015e5c06a4c282bb05b2c52840d69af572c16029d27aa921c2b79f38543c180b129e30505c05b86f97a50c02f3a72c8d0b01666374e54a02bb09e9214240579ef0c101e06a4a9260a90017223b565c202bb09c2d3e6c0d7931199a16027ce8cc569c054e93d5878302b51a022401c05996ed08b08069cd8c80d82014a6476298804beedb2c1e381579ce582f0402d4874c1384016a4386a7c080b11a1b22c1c05a8ef5623060294e905898a0f761ba5434303a949d264a0805992f959e0e02d4970bd40e015e5c5241c303b11a2a8264015798f5a244602fbc6cac90e01720bc5a88f05a9360ad162825b90d95a20c0ed4c6c58381015e7b95e60902
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkedBlock exclusions 381667802 381673178 64 payload12=true := by decide +kernel
private theorem part12 : Covers exclusions 381667802 381673178 381673242 :=
  block_sound exclusions 381667802 381673178 64 payload12 (by decide) check12

private def payload13 : ℕ := 0xb909dad4c6405499190911806f3f6e4058401623436458382af2a2a4323c05796fd82d36069d08668b8a074e8bc647c280af41d890e080549711a9b1e02d4a748cf84074a747407c78cb71201422180df76e11213a02dc7765070c016653e3c44680a93602e52300dd82f0f962202d477e7ce82017613c363c600bb11d1f14201dd8ae0a8e0a029cf84a8985036a5394e90180a72e51b0c101d39b191880a12a4a8e951a203526c44044500bb01bb34e080569aeda25301ef3f6e444040379db95854a00ab4db1d261005e74d9a1e0602c4b76c4f9d03762b6484c300b331ba7303c1d1a105923280eb4d7ab960b035e7bc3040782b51de312e3005894f18282e06dc37cbd2860379d396468581b325bb54e0c05d84f490a12069d1809078a01525493054801a749c2f5a8404f9d1da1b1202bc988ccd0b036e43a4258302a932321223005a90e1a9f0402dc67c589080b4e6c6406c101af2dfb05a6c057930db182a12bce72c1782035e5426610180b529bae12180588d0d9160e06d477ab1183036e2402844300
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkedBlock exclusions 381667802 381673242 64 payload13=true := by decide +kernel
private theorem part13 : Covers exclusions 381667802 381673242 381673306 :=
  block_sound exclusions 381667802 381673242 64 payload13 (by decide) check13

private def payload14 : ℕ := 0xaf3dc301e38053a30120f140ae418068885074e93860bc1009d364b258400da8ef97060202d4a6eb8504034e5ca361c080a13a3b3241c157a2e0f992212dc67694e120b525c83e58681ad35f32444875c84ed6a63206bca84cc20305565474848880a73a1b226140569ef928e1002e417e9868601665bb3a6c203a745e323e140d7a0ec4870406a4b88d4d8f036a3ba64a4503bef9c1c303c5d09d253a32202fbb708909d036e3386440700af321223c6405e7ed8f91120eec1787cb11036a3bf3e74101bb09e1b1e300db8ce19120a0accb72b10860179e384e90b07a92e3a7340c05f78e511c1c0af3f6c70c9501761bb282c302a93622022280dd80dd9a70406c4c70ccf0b016a43c5860580a33e2a6426005c8af0a8a0202a51789cc10016253c60a0b82bb15b2426180de74e591a160ae4178bcf9c077613d2428482a5460a63c1c35a8ef18971806bd07628283013a6c964b0800af26233342c15a94dd70a0802f3b6cc0f0c0f4e8c0483c501af3202f344c253a4e182f0202a4b907cb0d01664bf3a4c90d
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkedBlock exclusions 381667802 381673306 64 payload14=true := by decide +kernel
private theorem part14 : Covers exclusions 381667802 381673306 381673370 :=
  block_sound exclusions 381667802 381673306 64 payload14 (by decide) check14

private def payload15 : ℕ := 0xa33a22f56a4053a0f9a242202dc67c60705016263c525c400a3364a130200539b1901b0602c468a98f0e035a5445c98f00af39cb05e0c05b8af91212606a52785098b036a3be5c18100b529bae1410155971190202029cd88c4c8d015293a4c94180a749c305e080dc84ed89f1402bc98abc98b017213b5a98c82bb11d1f122035a94e921e10028cd909d18d095e5454864782bcf9c2a1e1005c8ee10970a0e9d178c8f8505723b93e4c302b12e01a22340549eed82702027cc94b551301720bf4c34301beedc22427415b8eeca0e180acca7c7888d05468416840080bb05e1f2c4415898e1921341e84e929d191035673e6860606a7421992e40056a2e93140602e486e6868c01525484e70180bb09bb03e100579ae98ac0c02d477ab118401665b95884301bb0dd2a1a18254971d39a0606d4c6c5830501722bc2a28100b329c31483005996e169f2e02ec56c90986056a4b95aa4600a941d3154800588d1531e1c02e47708870603528bc4e60801b715f22424c054a4f0a131602a4a8ab55230d664b76a9c182
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkedBlock exclusions 381667802 381673370 64 payload15=true := by decide +kernel
private theorem part15 : Covers exclusions 381667802 381673370 381673434 :=
  block_sound exclusions 381667802 381673370 64 payload15 (by decide) check15

private def payload16 : ℕ := 0xa541fb542540d5911d7a71806ec370ad1110166639484c680a742122362c25a98d8b060a0abd16c8d10f01665386290602a32e4af5c3005b88f94a34216c4c78a898b015a7bd5064700a3325a1182c0d79ae9aa114029d07cd1211036e33e3038281b521c353e0c055a2dd8181c02a517a90d95014a7483238380b529ca748100579ce582f0606d4b7288f18074e93e548c380af321a01818058930931626129cb946c382036e3ba5444300a949d264a0c0de76e941b1e1af3a6cd0f04016a6362c1c180ad3dcad56542db92dd01c0a0ed4a7490f0803527bb609c100ad3df251c2015e7ce150f0806ec57050907077203f5a44483a945daa3a48051a105a100402fbd7284d06034e6492834480ab262b61414054a2ed51b3002f3b6ebcc9401565c16e60a00a93dd31586c0588d0d9160c169518670b8d014a83f6a84a80ab223af4e3005a87019261c02bd0762430501724373434601a92a427380c0d09d28c140c02bcd74c5606036a3bd588c201ad2e22d402c2d898e199e160ad4878b0c0b054664b4230580
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkedBlock exclusions 381667802 381673434 64 payload16=true := by decide +kernel
private theorem part16 : Covers exclusions 381667802 381673434 381673498 :=
  block_sound exclusions 381667802 381673434 64 payload16 (by decide) check16

private def payload17 : ℕ := 0xaf41d8a0a100de76dd799280aacb82dcc1405524c662acf00a92e4202a18052a30ce171a0a9507ed509505564475e9c602b50e0324c3814f992582f1402ebe76c9419016e1be5e94303bcf5ca840200d898f14192a2aec27a48509077603d5618080ab3a11a1e2805a85055294c128cc968460b056e2b9686c280a741f34484415197257ae180684f86e4301014e7445095000ad3dea832380d19b250971e16a5170c138e01525c74c78980b521d304e101da90e1a9f0606ad16ec0c0e03528bd486ca81a53a4191c1c0d4971d39a080284d90b1498015e83b121c180a749f2a461c0d7990d00c0c067ce8cd530e015a8395c9c280ab2a412203805d86d97a112028cc967ca9201427c7467c900b531b160e0c0da8efcf9d0602cca6eccd8807625c03444682bb11d1d322c05f76e900c1202bcd806c90f015e83b1414200af223aa38402d4a2ed51d24068d082d08020376037669c180a7324941a240d59315b0a0a06a5176a8d980379db75e64a01ab2e0b730500de7ed900a0e02a4a909ce030579eb95080400
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkedBlock exclusions 381667802 381673498 64 payload17=true := by decide +kernel
private theorem part17 : Covers exclusions 381667802 381673498 381673562 :=
  block_sound exclusions 381667802 381673498 64 payload17 (by decide) check17

private def payload18 : ℕ := 0xb51df9f3a0c1549ef988b0a06c4e6ea8a81017623a3a64582beedd2018241579ce582f0802bd0762828405661c25aace81a13a4ab323805a92ed5162202dc37cc8586033a6c96c98301a949d264a1005a8b08e1a2602e45785450301466476a80a83a92633156780d1a1099942602b4b8aa0d88016e23d588cc80a7421232c5435d80f558604027cc92c178a0375f3b64a0c81ab3ddad3a4805c84fd0990a02d4678c148609663433a5c500a13e1b90c0805a8b0519220029d270c1783014a8be6a84580ad3a026362005b86f98212c16a4c8c8488c076a4386a7c182a949e171018054a2f521b2a0ab517498a04014a7c06890480a92a4273810055a2dd5a63a0e9cc8ad0989015e5426614080a73e0a73e5885a94e919f0a02a4b8e9cd0403426c858a4c01af41d890e0c0de74d9a1e080ad4c6c58383053e7466a98701a93df31161405595209101c06ec36cbd089034664b3e54901b52dca4383c05b82fd7991822cc384b559d014e5ca3618280b325bb54e1015b86f990b0c0274d92d9306015e8b74468c80
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkedBlock exclusions 381667802 381673562 64 payload18=true := by decide +kernel
private theorem part18 : Covers exclusions 381667802 381673562 381673626 :=
  block_sound exclusions 381667802 381673562 64 payload18 (by decide) check18

private def payload19 : ℕ := 0xbeedbab22240d4a4ed0122202d447ec9209033a64b66ac480a3420b4200c0598f04c151002f3b7498f951d7603d4c90700b139baa2a0805a92f11201206bcc8488f1907625404274d80b5121a71a1c0da90e1a9f08029cc90a0a0c014e6c6406c201b70df32161814e9b25b260c0abce72c1784036a5b94478c04bcfdb1c32541d09d255991c06d4976a8b1103525c84054302b131c333c2c1d59315b090e02d458470d1303722bc2a28181b531b160e10057990929828028d084cca13035a5c5506c401b51611f1a04052a3053971602dc6768d0140146745685c600bafde2d3a5c1d699095a23202d477cb8303016a5375c28203ab2e23206040539f0d2110202d45828c910034e93860bc181a545f35422c0d69d0131b10069cc924c888013a64b705c080bcfdb9016101d795099850402fba6cc5092017ddb75644480bb05bae4e3405a88fd9241202ccb7674d85014e645684c481b5160a3281c34f9d19aa61c0ad4a748cf85035e5c16078980b525e224024051992cf95240ab4f6ed468b016a2434e34380
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkedBlock exclusions 381667802 381673626 64 payload19=true := by decide +kernel
private theorem part19 : Covers exclusions 381667802 381673626 381673690 :=
  block_sound exclusions 381667802 381673626 64 payload19 (by decide) check19

private def payload20 : ℕ := 0xbb0dd2a1a1c05b8504d8a120274c96e0b82036a53a4878403ad35eae582c25f74d98a1240afbb6eac88905722bc2844380b511fb248241579111b8f1402dc86cad107015e5c52234280a749db0382c0549524c152012e457854486016a4bc44804829d325b356240d1a105a100606cc78260a88036a3404480384b52dd192e1c0589cdd51504069d08664b9007527bf4e64383b12a0213a6c0d2a2f59ab141ad4870d4f84034e6485050601b911ea638340519d11ba022028ce925890b014e6492640580b712015140405c88ed5970a02cca70c520c07665b85a7cb83b31e0972c2c0529b1d4952402d45847c68201623454c78703ad3dea43a7015d86e929c3602d477e7ce8401567bb5a74902b909fa1321415b88f95a41c12acb88c8182014e7c34844100a53251b141c053a4e182f060ab4c84ad119036a3be5c18181bb01bb34e1004e992dc170402d4c6c5090a035293c2e203029d365ab523c2d6a2e9314080a94a92d4b86014e6492644401a92a238382435992e972b3a02a4f76c1383017dd366284901
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check20 : checkedBlock exclusions 381667802 381673690 64 payload20=true := by decide +kernel
private theorem part20 : Covers exclusions 381667802 381673690 381673754 :=
  block_sound exclusions 381667802 381673690 64 payload20 (by decide) check20

private def payload21 : ℕ := 0xa945ea436541d59520a0d1402f3e7098e9a03568bb3c48100bce9c31484c056a0e58222e02dc180992960176037669c202ad41e252a40054a4e951f2406d4676d0e1a03722bc2a28200bce9b343c101dd86e950d0e06dc2826c509036e1bc6484c80b325d2e5674152a1111211a02dc474d4e150d6a3bc625c604b915e14221c0d79ce9a8d1426bc888dc78a036e4365688381af2e2911a140d3a4ed81c1606ec07a9920e054e93860bc200bce5c3522300559705b98280ec4a8084e9b05526464244604b521c353e1015a96e8c970e06ac88ebd38c075e8b7485c400af41d890c141db90e8f982a02dc48054502014274a3050303b705eaf4e8905c88f531c1a06d486ed519401569384e74580a732493202c0d996ed08b0a02e4476acb85036a6362c1c202af3212530501598f04b96160694d8ea4a92036a2c23e34101ab263a9503405e7ce131d34027cc94c5208016a3bf3e74201ad3212b446415b8cf8c8a0c02dc76ebcb8f09565c4640c101a949d2a3e48055a2ecf120202a4a88d9297097213b627c503
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check21 : checkedBlock exclusions 381667802 381673754 64 payload21=true := by decide +kernel
private theorem part21 : Covers exclusions 381667802 381673754 381673818 :=
  block_sound exclusions 381667802 381673754 64 payload21 (by decide) check21

private def payload22 : ℕ := 0xb32dda11614151a105a1008029d08668b0d03627384c60b07bb0dd28305005e7ce540e1802dc670c880e0962444445c680bcf9c263a6814f99298a4100abc986d8c150b662c34e74380af2a1330a0c05996e56210c12aca905068a035293a547c902ab45d9e24080de74e18a42606b5072c1117036e0c04c94b01b70a09b1424156a0f12952006aca904880e07761b65e84483b915e1514100d4a0fd1931202e457850887056e23b5c9c806b919b294e1805b88f55273e02cc976b13100175f3d60a4700af3601b243c1dc8af0a890c0af3f6e44405016a3be5c18200bb09e911c242d5971190402027ce8cd920f1d7df37463c280bb11b2c100405e72e1a911806acb8aace96016a33b6a2c380af41b30325435e7ae5420100e9d07eb92900f56645364c580bb01eab0c0c0519d24b12160acc77e9d1a1016e2402a281019f3659d281c053a10cd161a028cb92bd70c07427c37218180ab49c273a2c0d69ef54191c0eccb7684585035e6ba6a84503bb0dd25386c15a8efcf9d080aec2786c78c096a43a609c280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check22 : checkedBlock exclusions 381667802 381673818 64 payload22=true := by decide +kernel
private theorem part22 : Covers exclusions 381667802 381673818 381673882 :=
  block_sound exclusions 381667802 381673818 64 payload22 (by decide) check22

private def payload23 : ℕ := 0xad2e2a836201da8b08f8d0602acc8a6c98b055e5405cad500a53642132040589700b9422028cc92b5211013e6cb3a50382ab36192223c0598d0ce97140e9cf8690883016a2c14648803b1221a740500d2a2f9aa1160ea4a8eb080d016e23f3e74c809d325b82e0c054931d8243802f3e72a070c0379fb7202c280b12222324380539b154210e02bcb8a484010179d386290982b3161a73a1c0df72d9a1a2202ac98ad84860b5a83c4a54802b70df2950986598f015192e02e45785450405665386290604b32dc2d3e5c2559d04f91101adc378c909905627375454180b30a0b5462c05495211a2321aa507e8c989036e2be4484984b30e12d56741d39b1558e0202dc96e88b0b01565c46410100baf9eb052380d7a2dd11a320eec46cb040201525c8421c300b51df2e0c100d5a6d8e930a02a4d82b460601625bf4670805bef9ba31e140dc88ed596181ebd16e90b8805565c55674b01b519db5161c0d4971d416101aaca8e9091109527bb609c200ab3229b262c0dd80f55860606ad2709ce8b05624434e80a00
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check23 : checkedBlock exclusions 381667802 381673882 64 payload23=true := by decide +kernel
private theorem part23 : Covers exclusions 381667802 381673882 381673946 :=
  block_sound exclusions 381667802 381673882 64 payload23 (by decide) check23

private def payload24 : ℕ := 0xb712015101c35b8900a8a0602cc480d5086016a2c23c60301ad49b2544300d6951cd0c1402bcb88a8501015a5455a30481a749f9d2a18056a0e58a2101294d9084c8201467c16c4c701af49b1522383d1a1098a23c3eccb6cc8c08015a9384828080af2a02e56a80d6970582b2606c4b805ca1103466495a90881a3420b420101578f1582b1e029cc9250689094e6c16c64b00bcf9ca81c3015e76dd7992812c488888b8d05525475840681af2e292100804e992dc170606c4786b8987015e5426614182ad41ea4100405891111921c069cd8aa108703426c86464080b32dd9d36141d59b091870c02fb96cd0d110379db8528d00000000000000057970581e260ed4678c148701467445ead484bce9bb0503805d86e16931c02c4c78a4b88094e6c55638100bee9b3226280598505aa31606ebe7ac148e055e73960bc203bcf5c2940500588f0d6981a02d458478c06015a9364a886009d364b64a4c0539b118991a12b4a8ab460901762365820101a92e4210e180d5971559d2c0a8cf82d898e01526c15a30301
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check24 : checkedBlock exclusions 381667802 381673946 64 payload24=true := by decide +kernel
private theorem part24 : Covers exclusions 381667802 381673946 381674010 :=
  block_sound exclusions 381667802 381673946 64 payload24 (by decide) check24

private def payload25 : ℕ := 0xb531b151c240d996dd7a03202d4b7464b8707761bb263c380bef1ba7344c05d88dd3241a06d4484ac8900179eb85280a02b711f2e321805795099850802dc476c8b90016a4bd4278580af2e22a1408056951568c120adc4805450303662406a84301b331ba72e480519f05b131c0aac98ad4c8f014a6c75254903b51611f1a0c156a4e120a0402bca80b95aa057ddb94688480b921b9a1e0405199256a4220adc378c1414176e43a4258380bb09e911a2c0539f0d211060aad1767890301724373248485bef5ba34018054951d6101a0ae477278d0b016e13f5a58400bef5ca2282405299254a12a2eb507a90402017233a4264b80af41c274a700509b219190402f3d72a100809623c35c4c381bb05e9d222005d80f55860802bcd78b1408014e6c36298d00b50e0ae4404057a2d929e2c02acd848c386036a6362a38480a13e1b90c1005d80f53241c0ec4e6ea8a83056a33c60a4381bb11ba6483405e74dd8281c06ec370b498e036a4386a7c203a7362ab1c080dd84dd81f0a02bca80e0a09056a3bd588c280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check25 : checkedBlock exclusions 381667802 381674010 64 payload25=true := by decide +kernel
private theorem part25 : Covers exclusions 381667802 381674010 381674074 :=
  block_sound exclusions 381667802 381674010 64 payload25 (by decide) check25

private def payload26 : ℕ := 0xab49c27385005b8900a890c029cd86c531a056a1c15c88101af45b253c58156a4d941d0c02acb88c8203014e7c34844200ad2a328280405d88d96080602f3970d488c07762374c90682b3161a73a182ce992dc170802ccb6ebd01903761bb282c380bb0dd931e1c0d29721b1c2002d4876bcc09016a2425644801a13651f380405b88f97190c06bca84cc284036e23b645c801b70df2f4a1c057971150a04069d18080f100f4e93f3a54302a546123384805d82f4e9016027ce8ce0a81015683d4e74500b139baa2a1004f9d19b9e2802b527090502037613c3640480beedca344240da94e53a40a029cb946c305096e33e3228303b721d212c1c0dd84f488d16069cd82d8c9605721bb5a80480a92a4992c0405f7add1a00c06ebf74c93140179d366878280b709fad2c200df7ae51141206ccc6e9cc0f0b5a83d4820101b919d21325c0d7a0e13a53806d4382b9102015e4446e3c503ab361230e1815b8ce57a32c02cc96ed5385015e6bc58a0401a7361b14c680da8cf18290e0abd16c94f160379d3760a0702
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check26 : checkedBlock exclusions 381667802 381674074 64 payload26=true := by decide +kernel
private theorem part26 : Covers exclusions 381667802 381674074 381674138 :=
  block_sound exclusions 381667802 381674074 64 payload26 (by decide) check26

private def payload27 : ℕ := 0xa53a3a4322835d7ee9926280af3a6cd0f0505723b93e4c380b529bae121c0d399197223406bcb88a4a0903625bc6278080b51dfa3263c0598f0132132029cd8aac703016a2c23e34201a92e2b21c240d6a2dd6191602b4a8ca0a02015e541648878bbcfdb9110141d7a2d92210c02b526ca0e86034a74460a4e00b129fa942180519b215981802ec46cb0403037de374e68982ab2e2ab3a581da8909591200a84d947ce02016e23e5c64302bb0dd94161c0dd88e8f8b0c02ec56c9098701721bf2240500b31dfa746841d996ece9b0a127cd9674a0707666374e5c9029f3a3382a0805b86f97a50e0684d8ce088c016a4bc4480484ab1e332582c152a30919c2406ec17a7480b0372437343c101af3db2e50180589cdd51508067ce8cdcf14035e73b5e88a80ab223ad545005b87013142402a4a9264b02017deb74680302b7060264a581dc8ee4f1a160adc27eb4b08056a5375c24380a73232e446805797114941202dc480508870175fba6498a01bb05bb1443805e76dd71b3202d45847c68401525c56438480
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check27 : checkedBlock exclusions 381667802 381674138 64 payload27=true := by decide +kernel
private theorem part27 : Covers exclusions 381667802 381674138 381674202 :=
  block_sound exclusions 381667802 381674138 64 payload27 (by decide) check27

private theorem group0_0 : Covers exclusions 381667802 381672410 381672538 :=
  join_cover exclusions 381667802 381672410 381672474 381672538 part0 part1

private theorem group0_1 : Covers exclusions 381667802 381672538 381672666 :=
  join_cover exclusions 381667802 381672538 381672602 381672666 part2 part3

private theorem group0_2 : Covers exclusions 381667802 381672666 381672794 :=
  join_cover exclusions 381667802 381672666 381672730 381672794 part4 part5

private theorem group0_3 : Covers exclusions 381667802 381672794 381672922 :=
  join_cover exclusions 381667802 381672794 381672858 381672922 part6 part7

private theorem group0_4 : Covers exclusions 381667802 381672922 381673050 :=
  join_cover exclusions 381667802 381672922 381672986 381673050 part8 part9

private theorem group0_5 : Covers exclusions 381667802 381673050 381673178 :=
  join_cover exclusions 381667802 381673050 381673114 381673178 part10 part11

private theorem group0_6 : Covers exclusions 381667802 381673178 381673306 :=
  join_cover exclusions 381667802 381673178 381673242 381673306 part12 part13

private theorem group0_7 : Covers exclusions 381667802 381673306 381673434 :=
  join_cover exclusions 381667802 381673306 381673370 381673434 part14 part15

private theorem group0_8 : Covers exclusions 381667802 381673434 381673562 :=
  join_cover exclusions 381667802 381673434 381673498 381673562 part16 part17

private theorem group0_9 : Covers exclusions 381667802 381673562 381673690 :=
  join_cover exclusions 381667802 381673562 381673626 381673690 part18 part19

private theorem group0_10 : Covers exclusions 381667802 381673690 381673818 :=
  join_cover exclusions 381667802 381673690 381673754 381673818 part20 part21

private theorem group0_11 : Covers exclusions 381667802 381673818 381673946 :=
  join_cover exclusions 381667802 381673818 381673882 381673946 part22 part23

private theorem group0_12 : Covers exclusions 381667802 381673946 381674074 :=
  join_cover exclusions 381667802 381673946 381674010 381674074 part24 part25

private theorem group0_13 : Covers exclusions 381667802 381674074 381674202 :=
  join_cover exclusions 381667802 381674074 381674138 381674202 part26 part27

private theorem group1_0 : Covers exclusions 381667802 381672410 381672666 :=
  join_cover exclusions 381667802 381672410 381672538 381672666 group0_0 group0_1

private theorem group1_1 : Covers exclusions 381667802 381672666 381672922 :=
  join_cover exclusions 381667802 381672666 381672794 381672922 group0_2 group0_3

private theorem group1_2 : Covers exclusions 381667802 381672922 381673178 :=
  join_cover exclusions 381667802 381672922 381673050 381673178 group0_4 group0_5

private theorem group1_3 : Covers exclusions 381667802 381673178 381673434 :=
  join_cover exclusions 381667802 381673178 381673306 381673434 group0_6 group0_7

private theorem group1_4 : Covers exclusions 381667802 381673434 381673690 :=
  join_cover exclusions 381667802 381673434 381673562 381673690 group0_8 group0_9

private theorem group1_5 : Covers exclusions 381667802 381673690 381673946 :=
  join_cover exclusions 381667802 381673690 381673818 381673946 group0_10 group0_11

private theorem group1_6 : Covers exclusions 381667802 381673946 381674202 :=
  join_cover exclusions 381667802 381673946 381674074 381674202 group0_12 group0_13

private theorem group2_0 : Covers exclusions 381667802 381672410 381672922 :=
  join_cover exclusions 381667802 381672410 381672666 381672922 group1_0 group1_1

private theorem group2_1 : Covers exclusions 381667802 381672922 381673434 :=
  join_cover exclusions 381667802 381672922 381673178 381673434 group1_2 group1_3

private theorem group2_2 : Covers exclusions 381667802 381673434 381673946 :=
  join_cover exclusions 381667802 381673434 381673690 381673946 group1_4 group1_5

private theorem group3_0 : Covers exclusions 381667802 381672410 381673434 :=
  join_cover exclusions 381667802 381672410 381672922 381673434 group2_0 group2_1

private theorem group3_1 : Covers exclusions 381667802 381673434 381674202 :=
  join_cover exclusions 381667802 381673434 381673946 381674202 group2_2 group1_6

private theorem group4_0 : Covers exclusions 381667802 381672410 381674202 :=
  join_cover exclusions 381667802 381672410 381673434 381674202 group3_0 group3_1

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro q lower upper outside
  exact group4_0 q lower upper outside

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := Tail88.answer
