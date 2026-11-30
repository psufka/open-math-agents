import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1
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


namespace FourthQuotientCount.DAG.Audit.Data
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace Index83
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

end Index83




namespace FourthWindowCheckpoint
open FourthWindow

abbrev Saved := List (Nat × Nat)
def pack (rows : List Window) : Saved := rows.map fun a => (a.offset,a.bits)
def unpack (rows : Saved) : List Window := rows.map fun a => ⟨a.1,a.2⟩
def seed : Saved := [(0,1)]

def fronts (c : Nat) : List Nat → List Nat → List Nat
  | [], after => after
  | w::ws, after => fronts c ws (before c w after)

def runFrom (c : Nat) (old : List Window) : List Nat → List Nat → List Window
  | [], _ => old
  | w::ws, after => (List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)

def strictFrom {β : Type} (c : Nat) (old : List Window) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret old
  | w::ws, after, ret => forceNats (before c w after) [] (fun pre => strictFrom c old ws pre (fun tbl =>
      FourthWinFast.build w tbl after (List.range (c+1)) [] ret))

def advance (c : Nat) (old : Saved) (ws after : List Nat) : Saved :=
  strictFrom c (unpack old) ws after pack

def finish (n : Nat) (s : Saved) (opts : List (Nat × Nat)) : Nat :=
  FourthWindow.forceWindows [merged (unpack s) opts] [] (fun out =>
    let a := row out 0
    min n a.offset + FourthWinFast.pop (n-a.offset) a.bits)

end FourthWindowCheckpoint


namespace FourthWindowCheckpoint
open FourthWindow

@[simp] theorem unpack_pack (xs : List Window) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp only [pack,unpack,List.map_cons,List.cons.injEq,true_and] at ih ⊢; exact ih

theorem strictFrom_eq {β : Type} (c : ℕ) (old : List Window) (ws after : List ℕ) (ret : List Window → β) :
    strictFrom c old ws after ret = ret (runFrom c old ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [strictFrom,runFrom,forceNats_eq,ih,FourthWinFast.build_eq]

theorem append_run (c : ℕ) (more prev after : List ℕ) :
    run c (more ++ prev) after = runFrom c (run c prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w more ih => simp only [List.cons_append,run,runFrom,fronts,ih]

theorem join (c : ℕ) (prev more before after : List ℕ) (old : Saved)
    (prior : old = pack (run c prev before)) (bounds : fronts c more after = before) :
    advance c old more after = pack (run c (more ++ prev) after) := by
  rw [advance,strictFrom_eq,prior,unpack_pack,append_run,bounds]

theorem complete (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (s : Saved)
    (last : s = pack (run c ws (needs n c opts))) :
    FourthWindow.strictCount n c ws opts = finish n s opts := by
  rw [last,strictCount_eq]
  simp [finish,unpack_pack,forceWindows_eq,FourthWinFast.pop_eq,count,row,missingCount]

end FourthWindowCheckpoint


namespace FourthExchange
open Finset FourthQuotientCount

private theorem exchange_cost {w : ℕ → ℕ} {v : ℕ} {a b : Finset ℕ}
    (size : a.card = b.card) (low : ∀ p ∈ a, w p ≤ v) (high : ∀ p ∈ b, v ≤ w p) :
    (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) + (∑ p ∈ b, (w p-v)) = ∑ p ∈ b, w p := by
  have left : (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) = a.card*v := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _p ∈ a, v := sum_congr rfl (fun p hp => by have := low p hp; omega)
      _ = _ := by simp
  rw [left,size]
  calc
    b.card*v + (∑ p ∈ b, (w p-v)) = (∑ _p ∈ b, v)+(∑ p ∈ b,(w p-v)) := by simp
    _ = ∑ p ∈ b, (v+(w p-v)) := sum_add_distrib.symm
    _ = _ := sum_congr rfl (fun p hp => by have := high p hp; omega)

private theorem parts {w : ℕ → ℕ} {L H a b : Finset ℕ} (sep : Disjoint L H)
    (left : a ⊆ L) (right : b ⊆ H) :
    ((L\a)∪b).card+a.card=L.card+b.card ∧
    (∑ p ∈ (L\a)∪b, w p) + (∑ p ∈ a, w p) = (∑ p ∈ L, w p) + (∑ p ∈ b, w p) := by
  have dis : Disjoint (L\a) b := sep.mono sdiff_subset right
  have ca := card_sdiff_add_card_eq_card left
  have wt := sum_sdiff (f:=w) left
  rw [card_union_of_disjoint dis, sum_union dis]
  omega

/-- Starting with the whole lower prime set, a set of the same size removes
and adds equal numbers of primes. All costs relative to the pivot are nonnegative. -/
theorem reach_iff_swaps (w : ℕ → ℕ) (v : ℕ) (L H : Finset ℕ) (sep : Disjoint L H)
    (low : ∀ p ∈ L, w p ≤ v) (high : ∀ p ∈ H, v ≤ w p) (q : ℕ) :
    Reach w (L∪H) L.card q ↔
      ∃ a ⊆ L, ∃ b ⊆ H, a.card=b.card ∧
        q = (∑ p ∈ L,w p) + (∑ p ∈ a,(v-w p)) + (∑ p ∈ b,(w p-v)) := by
  constructor
  · rintro ⟨s,sub,card,total⟩
    let a := L\s
    let b := s\L
    have la : a ⊆ L := sdiff_subset
    have hb : b ⊆ H := by
      intro p hp
      exact (mem_union.mp (sub (mem_sdiff.mp hp).1)).resolve_left (mem_sdiff.mp hp).2
    have rebuild : (L\a)∪b=s := by
      ext p
      by_cases pl : p∈L <;> simp [a,b,pl]
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    rw [rebuild,card] at cs
    rw [rebuild,total] at ts
    have eq_count : a.card=b.card := by omega
    have cost := exchange_cost eq_count (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    exact ⟨a,la,b,hb,eq_count,by omega⟩
  · rintro ⟨a,la,b,hb,size,hq⟩
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    have cost := exchange_cost size (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    refine ⟨(L\a)∪b,?_,by omega,by omega⟩
    exact union_subset_union sdiff_subset hb

end FourthExchange


namespace FourthExchange.Limits
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

def low (k : ℕ) := range k
def high (k : ℕ) := range 132 \ low k
def pivot (k : ℕ) := weight (k-1)
def down (k i : ℕ) := pivot k-weight i
def up (k i : ℕ) := weight i-pivot k
def initial (k : ℕ) := ∑ i ∈ low k, weight i

/-- The cheapest `c+1` omissions and additions bound the price of any larger exchange. -/
def cheapLow (k c : ℕ) := low k \ range (k-(c+1))
def cheapHigh (k c : ℕ) := range (k+(c+1)) \ low k

def checkBounds (k c cap : ℕ) : Bool :=
  let l := cheapLow k c
  let h := cheapHigh k c
  let lc := down k (k-(c+1))
  let hc := up k (k+c)
  decide (k ≤ 132 ∧ (∀ i ∈ low k, weight i ≤ pivot k) ∧
    (∀ i ∈ high k, pivot k ≤ weight i) ∧ l.card = c+1 ∧ h.card = c+1 ∧
    (∀ i ∈ l, down k i ≤ lc) ∧ (∀ i ∈ low k \ l, lc ≤ down k i) ∧
    (∀ i ∈ h, up k i ≤ hc) ∧ (∀ i ∈ high k \ h, hc ≤ up k i) ∧
    cap < initial k + (∑ i ∈ l, down k i) + (∑ i ∈ h, up k i))

theorem bounded (k c cap q : ℕ) (checked : checkBounds k c cap=true) (bound : q ≤ cap) :
    Reach weight (range 132) k q ↔
      ∃ a ⊆ low k, ∃ b ⊆ high k, a.card=b.card ∧ b.card ≤ c ∧
        q = initial k + (∑ i ∈ a, down k i) + (∑ i ∈ b, up k i) := by
  unfold checkBounds at checked
  obtain ⟨kr,small,large,cl,ch,ll,lr,hl,hr,limit⟩ := of_decide_eq_true checked
  have whole : low k ∪ high k=range 132 := Finset.union_sdiff_of_subset (range_mono kr)
  have sep : Disjoint (low k) (high k) := by
    exact disjoint_left.mpr fun _ h hm => (mem_sdiff.mp hm).2 h
  have eq := FourthExchange.reach_iff_swaps weight (pivot k) (low k) (high k) sep small large q
  rw [whole,show (low k).card=k by simp [low]] at eq
  constructor
  · intro hit
    obtain ⟨a,al,b,bh,same,tot⟩ := eq.mp hit
    refine ⟨a,al,b,bh,same,?_,tot⟩
    by_contra! tooMany
    have alen : (cheapLow k c).card ≤ a.card := by omega
    have blen : (cheapHigh k c).card ≤ b.card := by omega
    have costA := FourthRep.minimum_sum (cheapLow k c) a (down k) _ ll
      (fun i hi => lr i (mem_sdiff.mpr ⟨al (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) alen
    have costB := FourthRep.minimum_sum (cheapHigh k c) b (up k) _ hl
      (fun i hi => hr i (mem_sdiff.mpr ⟨bh (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) blen
    change q=initial k+(∑ i ∈ a,down k i)+(∑ i ∈ b,up k i) at tot
    omega
  · rintro ⟨a,al,b,bh,same,_,tot⟩
    exact eq.mpr ⟨a,al,b,bh,same,tot⟩

theorem row69 : checkBounds 69 10 1400062573=true := by decide +kernel
theorem row70 : checkBounds 70 9 1417710523=true := by decide +kernel
theorem row71 : checkBounds 71 8 1417710523=true := by decide +kernel
theorem row72 : checkBounds 72 7 1417710523=true := by decide +kernel
end FourthExchange.Limits


namespace FourthExchange.Balanced
open Finset FourthQuotientCount

/-- An omitted low prime advances an index which initially equals the cap
minus the number of selected high primes. Equal counts end at the cap. -/
def Mix (down up : ℕ → ℕ) (P H : Finset ℕ) (c j q : ℕ) : Prop :=
  ∃ a ⊆ P, ∃ b ⊆ H, b.card ≤ c ∧ c+a.card=j+b.card ∧
    (∑ i ∈ a, down i)+(∑ i ∈ b, up i)=q

theorem initial {down up : ℕ → ℕ} {H : Finset ℕ} {c j q : ℕ} (le : j ≤ c) :
    Mix down up ∅ H c j q ↔ Reach up H (c-j) q := by
  constructor
  · rintro ⟨a,sub,b,bh,_,balance,wt⟩
    have ha : a=∅ := subset_empty.mp sub
    subst a
    simp only [card_empty,add_zero,sum_empty,zero_add] at balance wt
    exact ⟨b,bh,by omega,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,by simp,b,bh,by omega,by simp;omega,by simpa using wt⟩

theorem zero {down up : ℕ → ℕ} {P H : Finset ℕ} {c q : ℕ} :
    Mix down up P H c 0 q ↔ Reach up H c q := by
  constructor
  · rintro ⟨a,_,b,bh,le,balance,wt⟩
    have ha : a=∅ := card_eq_zero.mp (by omega)
    subst a
    simp only [card_empty,add_zero,zero_add,sum_empty] at balance wt
    exact ⟨b,bh,balance.symm,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,empty_subset _,b,bh,by omega,by simpa using size.symm,by simpa using wt⟩

theorem step {down up : ℕ → ℕ} {P H : Finset ℕ} {p c j q : ℕ} (fresh : p ∉ P) :
    Mix down up (insert p P) H c (j+1) q ↔
       Mix down up P H c (j+1) q ∨ (down p ≤ q ∧ Mix down up P H c j (q-down p)) := by
  constructor
  · rintro ⟨a,sub,b,bh,cap,size,wt⟩
    by_cases used : p ∈ a
    · have cost := add_sum_erase a down used
      have card := card_erase_of_mem used
      have positive : 0 < a.card := card_pos.mpr ⟨p,used⟩
      right
      refine ⟨by omega,a.erase p,?_,b,bh,cap,by omega,by omega⟩
      intro i hi
      obtain ⟨different,member⟩ := mem_erase.mp hi
      exact (mem_insert.mp (sub member)).resolve_left different
    · left
      refine ⟨a,?_,b,bh,cap,size,wt⟩
      intro i hi
      exact (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi))
  · rintro (⟨a,sub,b,bh,le,card,wt⟩ | ⟨cost,a,sub,b,bh,le,card,wt⟩)
    · exact ⟨a,sub.trans (subset_insert _ _),b,bh,le,card,wt⟩
    · have absent : p ∉ a := fun h => fresh (sub h)
      refine ⟨insert p a,insert_subset_insert p sub,b,bh,le,?_,?_⟩
      · rw [card_insert_of_notMem absent];omega
      · rw [sum_insert absent];omega

def Exact (down up : ℕ → ℕ) (P H : Finset ℕ) (c d : ℕ) (rows : List ℕ) : Prop :=
  ∀ j q, j ≤ c → q ≤ d → ((lookup rows j).testBit q=true ↔ Mix down up P H c j q)

def reverseRows (c : ℕ) (rows : List ℕ) := (List.range (c+1)).map (fun j => lookup rows (c-j))

theorem start {down up : ℕ → ℕ} {H : Finset ℕ} {c d : ℕ} {hi : List ℕ}
    (prev : ExactRows up H c d hi) : Exact down up ∅ H c d (reverseRows c hi) := by
  intro j q jBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (reverseRows c hi) j=lookup hi (c-j) := by
    simp [reverseRows,lookup,List.getElem?_range idx]
  rw [get,prev _ q (by omega) qBound,initial jBound]

theorem one_step {down up : ℕ → ℕ} {P H : Finset ℕ} {c d p : ℕ} {old : List ℕ}
    (prev : Exact down up P H c d old) (fresh : p ∉ P) :
    Exact down up (insert p P) H c d (advance c d (down p) old) := by
  intro j q cardBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (advance c d (down p) old) j=newCell d (down p) old j := by
    simp [advance,lookup,List.getElem?_range idx]
  rw [get]
  cases j with
  | zero =>
    change ((lookup old 0).testBit q=true ↔ _)
    rw [prev 0 q (Nat.zero_le _) qBound,zero,zero]
  | succ j =>
    rw [step fresh]
    by_cases fits : down p ≤ d
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq]
      rw [prev (j+1) q cardBound qBound]
      by_cases reached : down p ≤ q
      · rw [trim_bit _ _ _ (show q-down p ≤ d-down p by omega),prev j (q-down p) (by omega) (by omega)]
      · simp [reached]
    · have under : ¬ down p ≤ q := by omega
      simp [newCell,fits,under,prev (j+1) q cardBound qBound]

def runRows (w : ℕ → ℕ) (c d : ℕ) (startRows : List ℕ) : List ℕ → List ℕ
  | [] => startRows
  | p::ps => strictRows (runRows w c d startRows ps) (advance c d (w p))

theorem high_exact (w : ℕ → ℕ) (c d : ℕ) (ps : List ℕ) (nd : ps.Nodup) :
    ExactRows w ps.toFinset c d (runRows w c d [1] ps) := by
  induction ps with
  | nil => simpa [runRows] using start_exact w c d
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply advance_exact (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

theorem low_exact (down up : ℕ → ℕ) (H : Finset ℕ) (c d : ℕ) (hi ps : List ℕ)
    (nd : ps.Nodup) (good : ExactRows up H c d hi) :
    Exact down up ps.toFinset H c d (runRows down c d (reverseRows c hi) ps) := by
  induction ps with
  | nil => simpa [runRows] using (start (down:=down) good)
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply one_step (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

def highList (k : ℕ) := (List.range 132).filter (fun j => decide (k ≤ j))

theorem high_set (k : ℕ) : (highList k).toFinset=Limits.high k := by
  ext i
  simp [highList,Limits.high,Limits.low]

def bitmap (k c cap : ℕ) : ℕ :=
  let d := cap-Limits.initial k
  let highs := runRows (Limits.up k) c d [1] (highList k)
  lookup (runRows (Limits.down k) c d (reverseRows c highs) (List.range k)) c

theorem evaluated (k c cap q : ℕ) (checked : Limits.checkBounds k c cap=true) (bound : q ≤ cap) :
    FourthQuotientCount.Reach FourthQuotientCount.DAG.Audit.Data.weight (range 132) k q ↔
    Limits.initial k ≤ q ∧ (bitmap k c cap).testBit (q-Limits.initial k)=true := by
  let d := cap-Limits.initial k
  let hi := runRows (Limits.up k) c d [1] (highList k)
  have hgood : ExactRows (Limits.up k) (Limits.high k) c d hi := by
    rw [← high_set]
    exact high_exact _ _ _ _ (List.nodup_range.filter _)
  have good := low_exact (Limits.down k) (Limits.up k) (Limits.high k) c d hi (List.range k) List.nodup_range hgood
  have b := good c (q-Limits.initial k) (le_refl _) (Nat.sub_le_sub_right bound _)
  change ((bitmap k c cap).testBit (q-Limits.initial k)=true ↔ _) at b
  simp only [List.toFinset_range] at b
  rw [Limits.bounded k c cap q checked bound,b]
  constructor
  · rintro ⟨a,al,s,sh,same,C,sum⟩
    exact ⟨by omega,a,al,s,sh,C,by omega,by omega⟩
  · rintro ⟨lower,a,al,s,sh,C,same,sum⟩
    exact ⟨a,al,s,sh,by omega,C,by omega⟩

end FourthExchange.Balanced


namespace FourthExchange.BalancedWindows
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint

def Corr (c d : ℕ) (table : List Window) (dense bounds : List ℕ) :=
  ∀ j q, j ≤ c → q ≤ d → q < limit bounds j →
     (expanded (row table j)).testBit q=(lookup dense j).testBit q

theorem step (c d w : ℕ) (tab : List Window) (dense after : List ℕ)
    (prior : Corr c d tab dense (before c w after)) :
    Corr c d ((List.range (c+1)).map (next w tab after)) (FourthQuotientCount.advance c d w dense) after := by
  intro j q cj dq need
  have ix : j < c+1 := by omega
  have old := prior j q cj dq (by rw [before_get _ _ _ _ cj];omega)
  simp only [row,FourthQuotientCount.advance,lookup,List.getElem?_map,List.getElem?_range ix,Option.map_some,
    Option.getD_some]
  cases j with
  | zero =>
    rw [next,crop_bit _ _ _ need]
    exact old
  | succ j =>
    rw [next,expand_union,Nat.testBit_lor,crop_bit _ _ _ need,crop_bit _ _ _ need,expand_shift]
    by_cases fits : w ≤ d
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Nat.testBit_shiftLeft,old]
      by_cases reaches : w ≤ q
      · have jr : j ≤ c := by omega
        have clip : q-w ≤ d-w := by omega
        have smaller := prior j (q-w) jr (by omega) (by rw [before_get _ _ _ _ jr];omega)
        rw [FourthQuotientCount.trim_bit _ _ _ clip,smaller]
      · simp [reaches]
    · simp [newCell,fits,Nat.testBit_shiftLeft,show ¬w ≤ q by omega,old]

theorem propagate (cost : ℕ → ℕ) (c d : ℕ) (start : List Window) (base : List ℕ) (items after : List ℕ)
    (prior : Corr c d start base (fronts c (items.map cost) after)) :
    Corr c d (runFrom c start (items.map cost) after) (Balanced.runRows cost c d base items) after := by
  induction items generalizing after with
  | nil => exact prior
  | cons i rest ih =>
    rw [List.map_cons,runFrom,Balanced.runRows,strictRows_eq]
    exact step c d (cost i) _ _ after (ih _ prior)

def reverseTable (c : ℕ) (tab : List Window) := (List.range (c+1)).map (fun i => row tab (c-i))
def reverseLimits (c : ℕ) (bounds : List ℕ) := (List.range (c+1)).map (fun i => limit bounds (c-i))

theorem reverse (c d : ℕ) (tab : List Window) (dense bounds : List ℕ)
    (checked : Corr c d tab dense (reverseLimits c bounds)) :
    Corr c d (reverseTable c tab) (Balanced.reverseRows c dense) bounds := by
  intro i q lim bound need
  have ix : i < c+1 := by omega
  have j : c-i < c+1 := by omega
  have again : c-(c-i)=i := by omega
  have same : limit (reverseLimits c bounds) (c-i)=limit bounds i := by
    simp [limit,reverseLimits,List.getElem?_range j,again]
  have w := checked (c-i) q (by omega) bound (by rwa [same])
  simpa [reverseTable,Balanced.reverseRows,row,lookup,List.getElem?_range ix] using w

def lowWeights (k : ℕ) := (List.range k).map (Limits.down k)
def highWeights (k : ℕ) := (Balanced.highList k).map (Limits.up k)
def demand (k c cap : ℕ) := needs (cap-Limits.initial k+1) c [(c,0)]
def highDemand (k c cap : ℕ) := reverseLimits c (fronts c (lowWeights k) (demand k c cap))

def highTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (highWeights k) (highDemand k c cap)
def table (k c cap : ℕ) := runFrom c (reverseTable c (highTable k c cap)) (lowWeights k) (demand k c cap)

theorem correlate (k c cap : ℕ) : Corr c (cap-Limits.initial k) (table k c cap)
    (Balanced.runRows (Limits.down k) c (cap-Limits.initial k)
      (Balanced.reverseRows c (Balanced.runRows (Limits.up k) c (cap-Limits.initial k) [1] (Balanced.highList k)))
      (List.range k)) (demand k c cap) := by
  apply propagate
  apply reverse
  apply propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

theorem captures (k c cap q : ℕ) (bound : q ≤ cap-Limits.initial k) :
    (expanded (row (table k c cap) c)).testBit q=(Balanced.bitmap k c cap).testBit q := by
  apply correlate k c cap c q (le_refl _) bound
  have ix : c < c+1 := by omega
  simp [demand,needs,limit,List.getElem?_range ix,need]
  omega

end FourthExchange.BalancedWindows


namespace FourthWindowWitness
open FourthWindowCheckpoint

abbrev Segment := List Nat × List Nat

inductive Chain (c : Nat) : Saved → List Segment → Saved → Prop
  | nil (s) : Chain c s [] s
  | step {a b z : Saved} {w h : List Nat} {tail : List Segment} :
    advance c a w h = b → Chain c b tail z → Chain c a ((w,h)::tail) z

abbrev Accepted (n c : Nat) (opts : List (Nat × Nat)) (blocks : List Segment) (ans : Nat) : Prop :=
  ∃ s, Chain c seed blocks s ∧ finish n s opts = ans

theorem extend {c : Nat} {a x y : Saved} {ss : List Segment} {w h : List Nat}
    (path : Chain c a ss x) (edge : advance c x w h=y) : Chain c a (ss++[(w,h)]) y := by
  induction path with
  | nil s => exact Chain.step edge (Chain.nil _)
  | step first rest ih => exact Chain.step first (ih edge)

end FourthWindowWitness


namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

abbrev reverseSaved (c : Nat) (s : Saved) : Saved :=
  (List.range (c+1)).map (fun j => s[c-j]?.getD (0,0))

abbrev finishMixed (small bigSwaps baseline n : Nat) (lo hi : Saved) :=
  let final := union (row (unpack lo) small) (shift (row (unpack hi) bigSwaps) baseline)
  let width := n-final.offset
  min n final.offset + FourthWinFast.pop width final.bits

abbrev Accepted (small bigSwaps baseline n ans : Nat)
    (addHigh omitLow normal : List Segment) : Prop :=
  ∃ hi down lo, Chain bigSwaps seed addHigh hi ∧
    Chain bigSwaps (reverseSaved bigSwaps hi) omitLow down ∧
    Chain small seed normal lo ∧ finishMixed small bigSwaps baseline n lo down=ans

end FourthExchange.Numeric

namespace FourthWindowWitness
open FourthWindowCheckpoint FourthWindow
def weights : List Segment → List ℕ
  | [] => []
  | (w,_)::rest => weights rest ++ w

def compatible (c : ℕ) : List ℕ → List Segment → List ℕ → Bool
  | now, [], final => decide (now=final)
  | now,(w,nxt)::rest,final => decide (fronts c w nxt=now) && compatible c nxt rest final

end FourthWindowWitness

namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

theorem append_from (c : ℕ) (base : List Window) (more prev after : List ℕ) :
    runFrom c base (more ++ prev) after=runFrom c (runFrom c base prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,runFrom,fronts,ih]

theorem checked_from {c : ℕ} {a z : Saved} {ss : List Segment} (chain : Chain c a ss z)
    (base : List Window) (prev before final : List ℕ) (prior : a=pack (runFrom c base prev before))
    (ok : compatible c before ss final=true) :
    z=pack (runFrom c base (FourthWindowWitness.weights ss ++ prev) final) := by
  induction chain generalizing prev before with
  | nil s =>
    simp only [compatible,decide_eq_true_eq] at ok
    simpa [FourthWindowWitness.weights,← ok] using prior
  | @step a b z w h tail edge rest ih =>
    have guard := Bool.and_eq_true_iff.mp ok
    have rangeEq : fronts c w h=before := of_decide_eq_true guard.1
    have bv : b=pack (runFrom c base (w++prev) h) := by
      rw [← edge,FourthWindowCheckpoint.advance,strictFrom_eq,prior,unpack_pack,append_from,rangeEq]
    simpa [FourthWindowWitness.weights,List.append_assoc] using ih (w++prev) h bv guard.2

theorem reverse_pack (c : ℕ) (xs : List Window) : reverseSaved c (pack xs)=pack (BalancedWindows.reverseTable c xs) := by
  unfold reverseSaved pack BalancedWindows.reverseTable
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [List.getElem?_map,Function.comp_apply,row]
  cases xs[c-i]? with
  | none => rfl
  | some w => cases w; rfl

end FourthExchange.Numeric

namespace FourthExchange.PureReverse
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint FourthWindowWitness
open FourthExchange.Numeric

def lowIds (k : ℕ) := (List.range k).reverse
def highIds (k : ℕ) := (Balanced.highList k).reverse
def lowWs (k : ℕ) := (lowIds k).map (Limits.down k)
def highWs (k : ℕ) := (highIds k).map (Limits.up k)
def lastNeed (k c cap : ℕ) := BalancedWindows.demand k c cap
def firstNeed (k c cap : ℕ) := BalancedWindows.reverseLimits c (fronts c (highWs k) (lastNeed k c cap))
def firstTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (lowWs k) (firstNeed k c cap)
def finalTable (k c cap : ℕ) := runFrom c (BalancedWindows.reverseTable c (firstTable k c cap)) (highWs k) (lastNeed k c cap)

def denseRows (k c cap : ℕ) :=
  let d := cap-Limits.initial k
  let lows := Balanced.runRows (Limits.down k) c d [1] (lowIds k)
  Balanced.runRows (Limits.up k) c d (Balanced.reverseRows c lows) (highIds k)

theorem dense_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
    FourthRep.Reach k q ↔ Limits.initial k≤q ∧ (lookup (denseRows k c cap) c).testBit (q-Limits.initial k)=true := by
  let d := cap-Limits.initial k
  let lows := Balanced.runRows (Limits.down k) c d [1] (lowIds k)
  have ok : ExactRows (Limits.down k) (Limits.low k) c d lows := by
    have good := Balanced.high_exact (Limits.down k) c d (lowIds k) (List.nodup_reverse.mpr List.nodup_range)
    simpa only [lowIds,List.toFinset_reverse,List.toFinset_range,Limits.low,lows] using good
  have good := Balanced.low_exact (Limits.up k) (Limits.down k) (Limits.low k) c d lows (highIds k)
    (List.nodup_reverse.mpr (List.nodup_range.filter _)) ok
  have row := good c (q-Limits.initial k) (le_refl c) (Nat.sub_le_sub_right bound _)
  change ((lookup (denseRows k c cap) c).testBit (q-Limits.initial k)=true ↔ _) at row
  rw [highIds,List.toFinset_reverse,Balanced.high_set] at row
  rw [Index83.index_iff,Limits.bounded k c cap q check bound,row]
  constructor
  · rintro ⟨a,al,b,bh,card,small,wt⟩
    exact ⟨by omega,b,bh,a,al,by omega,by omega,by omega⟩
  · rintro ⟨lo,b,bh,a,al,small,card,wt⟩
    exact ⟨a,al,b,bh,by omega,by omega,by omega⟩

theorem corresponds (k c cap : ℕ) :
    BalancedWindows.Corr c (cap-Limits.initial k) (finalTable k c cap) (denseRows k c cap) (lastNeed k c cap) := by
  apply BalancedWindows.propagate
  apply BalancedWindows.reverse
  apply BalancedWindows.propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

def upper (k c cap : ℕ) := shift (row (finalTable k c cap) c) (Limits.initial k)

theorem upper_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
    (expanded (upper k c cap)).testBit q=true ↔ FourthRep.Reach k q := by
  have need : q-Limits.initial k < limit (lastNeed k c cap) c := by
    simp [lastNeed,BalancedWindows.demand,needs,limit,need]
    omega
  have same := corresponds k c cap c (q-Limits.initial k) (le_refl _) (Nat.sub_le_sub_right bound _) need
  rw [upper,expand_shift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,same,dense_bit k c cap q check bound]

end FourthExchange.PureReverse

namespace FourthExchange.PureReverse
open Finset FourthWindow FourthWindowCheckpoint FourthWindowWitness FourthExchange.Numeric

/-- A suffix of outside primes whose costs exceed the whole requested width
cannot alter a bit in the final row. -/
theorem heavy_rows (c width j q : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
    (large : ∀ w∈ws, width≤w) (card_ok : j≤c) (in_request : q<width) (need : q<limit after j) :
    (expanded (row (runFrom c old ws after) j)).testBit q=(expanded (row old j)).testBit q := by
  induction ws generalizing j after with
  | nil => rfl
  | cons w ws ih =>
    have wq : ¬w≤q := by have := large w (by simp);omega
    have rest : ∀ v∈ws, width≤v := fun v hv => large v (List.mem_cons_of_mem _ hv)
    have prev : q<limit (before c w after) j := by rw [before_get _ _ _ _ card_ok];omega
    have eq := ih j (before c w after) rest card_ok prev
    have index : j<c+1 := by omega
    change (expanded (row ((List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)) j)).testBit q=_
    simp only [row,List.getElem?_map,List.getElem?_range index,Option.map_some,Option.getD_some]
    cases j with
    | zero => rw [next,crop_bit _ _ _ need];exact eq
    | succ j =>
      rw [next,expand_union,Nat.testBit_lor,crop_bit _ _ _ need,crop_bit _ _ _ need,expand_shift,Nat.testBit_shiftLeft]
      simp only [decide_eq_false wq,Bool.false_and,Bool.or_false]
      exact eq

theorem heavy_missing (n c j width base : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
    (large : ∀ w∈ws, width≤w) (card_ok : j≤c) (covers : n≤base+width) (need : width≤limit after j)
    (small : (n+31)/32<4294967295) :
    missingCount (shift (row (runFrom c old ws after) j) base) n=missingCount (shift (row old j) base) n := by
  rw [missing_eq _ _ small,missing_eq _ _ small]
  apply sum_congr rfl
  intro q hq
  have under := mem_range.mp hq
  simp only [expand_shift,Nat.testBit_shiftLeft]
  by_cases active : base≤q
  · rw [heavy_rows c width j (q-base) ws old after large card_ok (by omega) (by omega)]
  · simp [active]

theorem table_with_heavy (k c cap : ℕ) (ls hs : List Segment) (heavy lstart hstart : List ℕ)
    (lowShape : FourthWindowWitness.weights ls=lowWs k)
    (highShape : highWs k=heavy++FourthWindowWitness.weights hs)
    (lowGood : compatible c lstart ls (firstNeed k c cap)=true)
    (highGood : compatible c hstart hs (fronts c heavy (lastNeed k c cap))=true)
    (lo hi : Saved) (ltrace : Chain c seed ls lo) (htrace : Chain c (reverseSaved c lo) hs hi) :
    finalTable k c cap=runFrom c (unpack hi) heavy (lastNeed k c cap) := by
  have l := checked_from ltrace [⟨0,1⟩] [] lstart _ (by rfl) lowGood
  rw [List.append_nil,lowShape] at l
  have h := checked_from htrace (BalancedWindows.reverseTable c (firstTable k c cap))
    [] hstart _ (by rw [l,reverse_pack];rfl) highGood
  rw [List.append_nil] at h
  rw [finalTable,highShape,Numeric.append_from,h,unpack_pack]

end FourthExchange.PureReverse

namespace FourthSwapNumeral.R83
open FourthWindowWitness
abbrev firstStart : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW1 : List Nat := [61226356,61268350,61345553,61380930,61445643,61553089,61616772,61652223,61696189,61708633,61730552,61756824,61764026,61781638,61794183,61800270,61802741,61806706,61810667,61811568,61813349,61813972,61814167,61814396,61814454,61814505]
abbrev firstH1 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW2 : List Nat := [60587432,60730579,61135151]
abbrev firstH2 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW3 : List Nat := [59760830,60259094,60346701]
abbrev firstH3 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW4 : List Nat := [58873216,59282960,59648325]
abbrev firstH4 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW5 : List Nat := [57536908,58082244,58573697]
abbrev firstH5 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW6 : List Nat := [56033315,56269251,57342502]
abbrev firstH6 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW7 : List Nat := [55538938]
abbrev firstH7 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW8 : List Nat := [55280185]
abbrev firstH8 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW9 : List Nat := [53555684]
abbrev firstH9 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW10 : List Nat := [51510459]
abbrev firstH10 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW11 : List Nat := [50751024]
abbrev firstH11 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW12 : List Nat := [50355938]
abbrev firstH12 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW13 : List Nat := [49534117]
abbrev firstH13 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW14 : List Nat := [48219479]
abbrev firstH14 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW15 : List Nat := [47758671]
abbrev firstH15 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW16 : List Nat := [45276490]
abbrev firstH16 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW17 : List Nat := [43637555]
abbrev firstH17 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW18 : List Nat := [41879721]
abbrev firstH18 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW19 : List Nat := [39997372]
abbrev firstH19 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW20 : List Nat := [39341263]
abbrev firstH20 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW21 : List Nat := [37283934]
abbrev firstH21 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW22 : List Nat := [35836017]
abbrev firstH22 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW23 : List Nat := [35088482]
abbrev firstH23 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW24 : List Nat := [31105970]
abbrev firstH24 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW25 : List Nat := [24802540]
abbrev firstH25 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW26 : List Nat := [22835549]
abbrev firstH26 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW27 : List Nat := [21823161]
abbrev firstH27 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW28 : List Nat := [19739352]
abbrev firstH28 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW29 : List Nat := [11799462]
abbrev firstH29 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW30 : List Nat := [8073191]
abbrev firstH30 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW31 : List Nat := [1404818]
abbrev firstH31 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstW32 : List Nat := [0]
abbrev firstH32 : List Nat := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]
abbrev firstSteps : List Segment := [(firstW1,firstH1),(firstW2,firstH2),(firstW3,firstH3),(firstW4,firstH4),(firstW5,firstH5),(firstW6,firstH6),(firstW7,firstH7),(firstW8,firstH8),(firstW9,firstH9),(firstW10,firstH10),(firstW11,firstH11),(firstW12,firstH12),(firstW13,firstH13),(firstW14,firstH14),(firstW15,firstH15),(firstW16,firstH16),(firstW17,firstH17),(firstW18,firstH18),(firstW19,firstH19),(firstW20,firstH20),(firstW21,firstH21),(firstW22,firstH22),(firstW23,firstH23),(firstW24,firstH24),(firstW25,firstH25),(firstW26,firstH26),(firstW27,firstH27),(firstW28,firstH28),(firstW29,firstH29),(firstW30,firstH30),(firstW31,firstH31),(firstW32,firstH32)]
abbrev secondStart : List Nat := [228593295,274516120,316204092,349798098,377640511,401795733,420634879,434408392,441803511,444686508]
abbrev secondW1 : List Nat := [2882997]
abbrev secondH1 : List Nat := [176695253,231476292,277399117,319087089,352681095,380523508,404678730,423517876,437291389,444686508]
abbrev secondW2 : List Nat := [7395119]
abbrev secondH2 : List Nat := [117481284,184090372,238871411,284794236,326482208,360076214,387918627,412073849,430912995,444686508]
abbrev secondW3 : List Nat := [13773513]
abbrev secondH3 : List Nat := [62176095,131254797,197863885,252644924,298567749,340255721,373849727,401692140,425847362,444686508]
abbrev secondW4 : List Nat := [18839146]
abbrev secondH4 : List Nat := [0,81015241,150093943,216703031,271484070,317406895,359094867,392688873,420531286,444686508]
abbrev secondW5 : List Nat := [24155222]
abbrev secondH5 : List Nat := [0,23205190,105170463,174249165,240858253,295639292,341562117,383250089,416844095,444686508]
abbrev secondW6 : List Nat := [27842413]
abbrev secondH6 : List Nat := [0,0,51047603,133012876,202091578,268700666,323481705,369404530,411092502,444686508]
abbrev secondW7 : List Nat := [33594006]
abbrev secondH7 : List Nat := [0,0,0,84641609,166606882,235685584,302294672,357075711,402998536,444686508]
abbrev secondW8 : List Nat := [41687972]
abbrev secondH8 : List Nat := [0,0,0,41676908,126329581,208294854,277373556,343982644,398763683,444686508]
abbrev secondW9 : List Nat := [45922825]
abbrev secondH9 : List Nat := [0,0,0,0,87599733,172252406,254217679,323296381,389905469,444686508]
abbrev secondW10 : List Nat := [54781039]
abbrev secondH10 : List Nat := [0,0,0,0,49439521,142380772,227033445,308998718,378077420,444686508]
abbrev secondW11 : List Nat := [66609088]
abbrev secondH11 : List Nat := [0,0,0,0,17389499,116048609,208989860,293642533,375607806,444686508]
abbrev secondW12 : List Nat := [69078702]
abbrev secondH12 : List Nat := [0,0,0,0,0,86468201,185127311,278068562,362721235,444686508]
abbrev secondW13 : List Nat := [81965273]
abbrev secondH13 : List Nat := [0,0,0,0,0,60902309,168433474,267092584,360033835,444686508]
abbrev secondW14 : List Nat := [84652673]
abbrev secondH14 : List Nat := [0,0,0,0,0,25628227,145554982,253086147,351745257,444686508]
abbrev secondW15 : List Nat := [92941251]
abbrev secondH15 : List Nat := [0,0,0,0,0,0,118569478,238496233,346027398,444686508]
abbrev secondW16 : List Nat := [98659110]
abbrev secondH16 : List Nat := [0,0,0,0,0,0,90854872,217228588,337155343,444686508]
abbrev secondW17 : List Nat := [107531165]
abbrev secondH17 : List Nat := [0,0,0,0,0,0,68725268,198386037,324759753,444686508]
abbrev secondW18 : List Nat := [119926755]
abbrev secondH18 : List Nat := [0,0,0,0,0,0,52288155,188652023,318312792,444686508]
abbrev secondW19 : List Nat := [126373716]
abbrev secondH19 : List Nat := [0,0,0,0,0,0,21129834,178661871,315025739,444686508]
abbrev secondW20 : List Nat := [129660769]
abbrev secondH20 : List Nat := [0,0,0,0,0,0,0,150790603,308322640,444686508]
abbrev secondW21 : List Nat := [136363868]
abbrev secondH21 : List Nat := [0,0,0,0,0,0,0,114597592,287154471,444686508]
abbrev secondW22 : List Nat := [157532037]
abbrev secondH22 : List Nat := [0,0,0,0,0,0,0,91777275,272129629,444686508]
abbrev secondW23 : List Nat := [172556879]
abbrev secondH23 : List Nat := [0,0,0,0,0,0,0,67809094,264334154,444686508]
abbrev secondW24 : List Nat := [180352354]
abbrev secondH24 : List Nat := [0,0,0,0,0,0,0,43252821,248161448,444686508]
abbrev secondW25 : List Nat := [196525060]
abbrev secondH25 : List Nat := [0,0,0,0,0,0,0,21913377,239777881,444686508]
abbrev secondW26 : List Nat := [204908627]
abbrev secondH26 : List Nat := [0,0,0,0,0,0,0,0,226822004,444686508]
abbrev secondW27 : List Nat := [217864504]
abbrev secondH27 : List Nat := [0,0,0,0,0,0,0,0,199500121,444686508]
abbrev secondW28 : List Nat := [245186387]
abbrev secondH28 : List Nat := [0,0,0,0,0,0,0,0,194758882,444686508]
abbrev secondW29 : List Nat := [249927626]
abbrev secondH29 : List Nat := [0,0,0,0,0,0,0,0,149575324,444686508]
abbrev secondW30 : List Nat := [295111184]
abbrev secondH30 : List Nat := [0,0,0,0,0,0,0,0,133475916,444686508]
abbrev secondW31 : List Nat := [311210592]
abbrev secondH31 : List Nat := [0,0,0,0,0,0,0,0,105440848,444686508]
abbrev secondW32 : List Nat := [339245660]
abbrev secondH32 : List Nat := [0,0,0,0,0,0,0,0,87878744,444686508]
abbrev secondW33 : List Nat := [356807764]
abbrev secondH33 : List Nat := [0,0,0,0,0,0,0,0,69746085,444686508]
abbrev secondW34 : List Nat := [374940423]
abbrev secondH34 : List Nat := [0,0,0,0,0,0,0,0,63572966,444686508]
abbrev secondW35 : List Nat := [381113542]
abbrev secondH35 : List Nat := [0,0,0,0,0,0,0,0,44660527,444686508]
abbrev secondW36 : List Nat := [400025981]
abbrev secondH36 : List Nat := [0,0,0,0,0,0,0,0,11801874,444686508]
abbrev secondW37 : List Nat := [432884634]
abbrev secondH37 : List Nat := [0,0,0,0,0,0,0,0,0,444686508]
abbrev secondW38 : List Nat := [1335606871,1306456970,1263590185,1208010895,1180886096,1141016608,1102114251,1051721633,991052934,944331080,888135924,844902098,813458286,792954981,733601986,724018764,695788132,668325047,650435800,641615469,598736243,549903618,542035963,526528574,503829925,481794495,474594475,453423065]
abbrev secondH38 : List Nat := [0,0,0,0,0,0,0,0,0,444686508]
abbrev secondSteps : List Segment := [(secondW1,secondH1),(secondW2,secondH2),(secondW3,secondH3),(secondW4,secondH4),(secondW5,secondH5),(secondW6,secondH6),(secondW7,secondH7),(secondW8,secondH8),(secondW9,secondH9),(secondW10,secondH10),(secondW11,secondH11),(secondW12,secondH12),(secondW13,secondH13),(secondW14,secondH14),(secondW15,secondH15),(secondW16,secondH16),(secondW17,secondH17),(secondW18,secondH18),(secondW19,secondH19),(secondW20,secondH20),(secondW21,secondH21),(secondW22,secondH22),(secondW23,secondH23),(secondW24,secondH24),(secondW25,secondH25),(secondW26,secondH26),(secondW27,secondH27),(secondW28,secondH28),(secondW29,secondH29),(secondW30,secondH30),(secondW31,secondH31),(secondW32,secondH32),(secondW33,secondH33),(secondW34,secondH34),(secondW35,secondH35),(secondW36,secondH36),(secondW37,secondH37),(secondW38,secondH38)]
end FourthSwapNumeral.R83

namespace FourthWindow
open Finset
def missingSum (x n : ℕ) := ∑ q ∈ range n, (if x.testBit q=false then 1 else 0 : ℕ)
end FourthWindow

namespace SevenCount.Tally
open Finset FourthWindow

def slice (v start len : ℕ) := (v >>> start) &&& ((1 <<< len)-1)

theorem slice_bit (v start len i : ℕ) (hi : i<len) :
    (slice v start len).testBit i = v.testBit (start+i) := by
  simp [slice,Nat.one_shiftLeft,Nat.testBit_shiftRight,hi]

theorem add_slice (v start len : ℕ) :
    missingSum v (start+len) = missingSum v start + missingSum (slice v start len) len := by
  unfold missingSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [slice_bit _ _ _ _ (mem_range.mp hj)]

theorem pop_eq_sum (v len : ℕ) (small : (len+31)/32 < 4294967295) :
    FourthWinFast.pop len v = missingSum v len := by
  calc
    _ = missingCount (⟨0,v⟩ : Window) len := by
      rw [FourthWinFast.pop_eq]
      simp [missingCount]
    _ = missingSum (expanded (⟨0,v⟩ : Window)) len := FourthWindow.missing_eq _ _ small
    _ = _ := by simp [expanded]

theorem extend {v start len a b : ℕ} (prev : missingSum v start=a)
    (ok : FourthWinFast.pop len (slice v start len)=b) (small : (len+31)/32<4294967295) :
    missingSum v (start+len)=a+b := by
  rw [add_slice,prev,←pop_eq_sum _ _ small,ok]
end SevenCount.Tally


namespace FourthExchange.GlobalLow
def slice (v offset start width : Nat) : Nat :=
  if offset ≤ start then (v >>> (start-offset)) &&& ((1 <<< width)-1)
  else if start+width ≤ offset then 0
  else (v &&& ((1 <<< (start+width-offset))-1)) <<< (offset-start)

theorem bit_slice (v offset start width j : Nat) (hj : j < width) :
    (slice v offset start width).testBit j=(v <<< offset).testBit (start+j) := by
  by_cases left : offset ≤ start
  · have reached : offset ≤ start+j := by omega
    have idx : start-offset+j=start+j-offset := by omega
    simp [slice,left,Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      hj,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,reached,idx]
  · by_cases far : start+width ≤ offset
    · have unreached : ¬offset ≤ start+j := by omega
      simp [slice,left,far,Nat.testBit_shiftLeft,unreached]
    · by_cases reached : offset ≤ start+j
      · have after : offset-start ≤ j := by omega
        have idx : j-(offset-start)=start+j-offset := by omega
        have inside : start+j-offset < start+width-offset := by omega
        simp [slice,left,far,Nat.testBit_shiftLeft,after,reached,idx,Nat.testBit_land,
          Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,inside]
      · have before : ¬offset-start ≤ j := by omega
        simp [slice,left,far,Nat.testBit_shiftLeft,reached,before]

end FourthExchange.GlobalLow

namespace Prefix83
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint FourthWindowWitness
open FourthExchange FourthExchange.Numeric FourthSwapNumeral.R83
open SevenCount.Tally (slice extend pop_eq_sum)
open scoped Classical

abbrev base : ℕ := 731043172
abbrev cut : ℕ := 1175729680
abbrev cap : ℕ := 1175729679

abbrev swaps : ℕ := 9

private def heavy : List ℕ := [1335606871,1306456970,1263590185,1208010895,1180886096,1141016608,1102114251,1051721633,991052934,944331080,888135924,844902098,813458286,792954981,733601986,724018764,695788132,668325047,650435800,641615469,598736243,549903618,542035963,526528574,503829925,481794495,474594475,453423065]

private def lowStart : List ℕ := [444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295]

private def lowStep01 : Segment := ([61794183,61800270,61802741,61806706,61810667,61811568,61813349,61813972,61814167,61814396,61814454,61814505],[444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def lowState01 : Saved := eval% (FourthWindowCheckpoint.advance swaps seed lowStep01.1 lowStep01.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem lowEdge01 : FourthWindowCheckpoint.advance swaps seed lowStep01.1 lowStep01.2 = lowState01 := by
  decide +kernel

private def lowStep02 : Segment := ([61345553,61380930,61445643,61553089,61616772,61652223,61696189,61708633,61730552,61756824,61764026,61781638],[444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def lowState02 : Saved := eval% (FourthWindowCheckpoint.advance swaps lowState01 lowStep02.1 lowStep02.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem lowEdge02 : FourthWindowCheckpoint.advance swaps lowState01 lowStep02.1 lowStep02.2 = lowState02 := by
  decide +kernel

private def lowStep03 : Segment := ([58573697,58873216,59282960,59648325,59760830,60259094,60346701,60587432,60730579,61135151,61226356,61268350],[444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def lowState03 : Saved := eval% (FourthWindowCheckpoint.advance swaps lowState02 lowStep03.1 lowStep03.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem lowEdge03 : FourthWindowCheckpoint.advance swaps lowState02 lowStep03.1 lowStep03.2 = lowState03 := by
  decide +kernel

private def lowStep04 : Segment := ([49534117,50355938,50751024,51510459,53555684,55280185,55538938,56033315,56269251,57342502,57536908,58082244],[444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def lowState04 : Saved := eval% (FourthWindowCheckpoint.advance swaps lowState03 lowStep04.1 lowStep04.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem lowEdge04 : FourthWindowCheckpoint.advance swaps lowState03 lowStep04.1 lowStep04.2 = lowState04 := by
  decide +kernel

private def lowStep05 : Segment := ([24802540,31105970,35088482,35836017,37283934,39341263,39997372,41879721,43637555,45276490,47758671,48219479],[444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def lowState05 : Saved := eval% (FourthWindowCheckpoint.advance swaps lowState04 lowStep05.1 lowStep05.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem lowEdge05 : FourthWindowCheckpoint.advance swaps lowState04 lowStep05.1 lowStep05.2 = lowState05 := by
  decide +kernel

private def lowStep06 : Segment := ([0,1404818,8073191,11799462,19739352,21823161,22835549],[444686508,441803511,434408392,420634879,401795733,377640511,349798098,316204092,274516120,228593295])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def lowState06 : Saved := eval% (FourthWindowCheckpoint.advance swaps lowState05 lowStep06.1 lowStep06.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem lowEdge06 : FourthWindowCheckpoint.advance swaps lowState05 lowStep06.1 lowStep06.2 = lowState06 := by
  decide +kernel

private def lowSteps : List Segment := [lowStep01,lowStep02,lowStep03,lowStep04,lowStep05,lowStep06]

set_option maxHeartbeats 2000000 in
private theorem lowPath : Chain swaps seed lowSteps lowState06 := by
  exact Chain.step lowEdge01 (Chain.step lowEdge02 (Chain.step lowEdge03 (Chain.step lowEdge04 (Chain.step lowEdge05 (Chain.step lowEdge06 (Chain.nil _))))))

private def highStep01 : Segment := ([69078702,66609088,54781039,45922825,41687972,33594006,27842413,24155222,18839146,13773513,7395119,2882997],[0,0,0,0,0,86468201,185127311,278068562,362721235,444686508])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def highState01 : Saved := eval% (FourthWindowCheckpoint.advance swaps (reverseSaved swaps lowState06) highStep01.1 highStep01.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem highEdge01 : FourthWindowCheckpoint.advance swaps (reverseSaved swaps lowState06) highStep01.1 highStep01.2 = highState01 := by
  decide +kernel

private def highStep02 : Segment := ([180352354,172556879,157532037,136363868,129660769,126373716,119926755,107531165,98659110,92941251,84652673,81965273],[0,0,0,0,0,0,0,43252821,248161448,444686508])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def highState02 : Saved := eval% (FourthWindowCheckpoint.advance swaps highState01 highStep02.1 highStep02.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem highEdge02 : FourthWindowCheckpoint.advance swaps highState01 highStep02.1 highStep02.2 = highState02 := by
  decide +kernel

private def highStep03 : Segment := ([400025981,381113542,374940423,356807764,339245660,311210592,295111184,249927626,245186387,217864504,204908627,196525060],[0,0,0,0,0,0,0,0,11801874,444686508])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def highState03 : Saved := eval% (FourthWindowCheckpoint.advance swaps highState02 highStep03.1 highStep03.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem highEdge03 : FourthWindowCheckpoint.advance swaps highState02 highStep03.1 highStep03.2 = highState03 := by
  decide +kernel

private def highStep04 : Segment := ([432884634],[0,0,0,0,0,0,0,0,0,444686508])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def highState04 : Saved := eval% (FourthWindowCheckpoint.advance swaps highState03 highStep04.1 highStep04.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem highEdge04 : FourthWindowCheckpoint.advance swaps highState03 highStep04.1 highStep04.2 = highState04 := by
  decide +kernel

private def highSteps : List Segment := [highStep01,highStep02,highStep03,highStep04]

set_option maxHeartbeats 2000000 in
private theorem highPath : Chain swaps (reverseSaved swaps lowState06) highSteps highState04 := by
  exact Chain.step highEdge01 (Chain.step highEdge02 (Chain.step highEdge03 (Chain.step highEdge04 (Chain.nil _))))

private def retained : List Window :=
  runFrom swaps (BalancedWindows.reverseTable swaps (PureReverse.firstTable 67 swaps cap))
    (weights highSteps) (fronts swaps heavy (PureReverse.lastNeed 67 swaps cap))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem low_shape : weights lowSteps = PureReverse.lowWs 67 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem high_shape : PureReverse.highWs 67 = heavy ++ weights highSteps := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem low_compatible : compatible swaps lowStart lowSteps (PureReverse.firstNeed 67 swaps cap) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem high_compatible :
    compatible swaps (BalancedWindows.reverseLimits swaps (PureReverse.firstNeed 67 swaps cap)) highSteps
      (fronts swaps heavy (PureReverse.lastNeed 67 swaps cap)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certified : highState04 = pack retained := by
  have lo := checked_from lowPath [⟨0,1⟩] [] lowStart _ (by rfl) low_compatible
  rw [List.append_nil, low_shape] at lo
  have hi := checked_from highPath (BalancedWindows.reverseTable swaps (PureReverse.firstTable 67 swaps cap))
    [] _ _ (by rw [lo, reverse_pack] <;> rfl) high_compatible
  rw [List.append_nil] at hi
  exact hi

private theorem unpack_retained : unpack highState04 = retained := by
  rw [certified, unpack_pack]

private def bitmap : ℕ := expanded (row (unpack highState04) swaps)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem archived_final :
    PureReverse.finalTable 67 swaps cap =
      runFrom swaps retained heavy (PureReverse.lastNeed 67 swaps cap) := by
  rw [PureReverse.finalTable, high_shape, Numeric.append_from] <;> rfl

private theorem base_eq : Limits.initial 67 = base := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem bound_check : Limits.checkBounds 67 swaps cap = true := by decide +kernel

private theorem high_iff (q : ℕ) (in_range : q < cut) :
    FourthRep.Reach 67 q ↔ base ≤ q ∧ bitmap.testBit (q-base)=true := by
  change q < 1175729680 at in_range
  have kept : q-base < limit (PureReverse.lastNeed 67 swaps cap) swaps := by
    change q-base < limit (needs (cap-Limits.initial 67+1) swaps [(swaps,0)]) swaps
    rw [need_get _ _ _ _ (by decide : swaps ≤ swaps), base_eq]
    change q - 731043172 < 444686508
    omega
  have large : ∀ w ∈ heavy, 444686508 ≤ w := by decide +kernel
  have around : q-base < 444686508 := by
    change q - 731043172 < 444686508
    omega
  have same := PureReverse.heavy_rows swaps 444686508 swaps (q-base) heavy retained
    (PureReverse.lastNeed 67 swaps cap) large (by decide) around kept
  have in_cap : q ≤ cap := by
    change q ≤ 1175729679
    omega
  have hi := PureReverse.upper_bit 67 swaps cap q bound_check in_cap
  rw [PureReverse.upper, archived_final, expand_shift, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, base_eq, same] at hi
  rw [bitmap, unpack_retained]
  exact hi.symm

open FourthQuotientCount.DAG.Audit.Data

private def pairs : List ℕ := (List.range 132).flatMap (fun i =>
  ((List.range 132).filter (fun j => decide (i < j))).map (fun j => weight i + weight j))

private theorem pair_iff (q : ℕ) : FourthRep.Reach 2 q ↔ q ∈ pairs := by
  rw [Index83.index_iff]
  have mem (i j : ℕ) (hi : i < 132) (hj : j < 132) (sorted : i < j)
      (sum : weight i + weight j = q) : q ∈ pairs := by
    unfold pairs
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,decide_eq_true sorted⟩,sum⟩⟩
  constructor
  · rintro ⟨s,sub,card,total⟩
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp card
    have hi := mem_range.mp (sub (show i ∈ ({i,j}:Finset ℕ) by simp))
    have hj := mem_range.mp (sub (show j ∈ ({i,j}:Finset ℕ) by simp))
    rw [sum_pair ne] at total
    by_cases ij : i < j
    · exact mem i j hi hj ij total
    · exact mem j i hj hi (by omega) (by simpa [Nat.add_comm] using total)
  · intro hit
    unfold pairs at hit
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hit
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    have jinfo := List.mem_filter.mp hj
    have ne : i ≠ j := Nat.ne_of_lt (of_decide_eq_true jinfo.2)
    refine ⟨{i,j}, ?_, card_eq_two.mpr ⟨i,j,ne,rfl⟩, ?_⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact mem_range.mpr (List.mem_range.mp hi)
      · exact mem_range.mpr (List.mem_range.mp jinfo.1)
    · rwa [sum_pair ne]

private def highBit (q : ℕ) : Bool := decide (base ≤ q) && bitmap.testBit (q-base)

private theorem representable (q : ℕ) (in_range : q < cut) :
    FourthRep.BRep (240*q+83) ↔ q ∈ pairs ∨ highBit q = true := by
  change q < 1175729680 at in_range
  have bound : 240*q+83 ≤ FourthRep.B := by
    change 240*q+83 ≤ 340250525752
    omega
  have quotient_bound : q ≤ FourthRep.B/240 := by
    change q ≤ 1417710523
    omega
  have high : FourthRep.Reach 67 q ↔ highBit q = true := by
    simpa [highBit, Bool.and_eq_true] using high_iff q in_range
  constructor
  · intro h
    obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff bound).mp h
    simp only [FourthRep.offsets,Finset.mem_insert,Finset.mem_singleton] at he
    have choices : (k=2 ∧ t=q) ∨ (k=67 ∧ t=q) := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rcases choices with ⟨low_card, index_eq⟩ | ⟨high_card, index_eq⟩
    · rw [low_card,index_eq] at found
      exact Or.inl ((pair_iff q).mp found)
    · rw [high_card,index_eq] at found
      exact Or.inr (high.mp found)
  · rintro (low|upper)
    · exact (FourthRep.rep_iff bound).mpr ⟨81,by decide,2,by decide,q,quotient_bound,by omega,(pair_iff q).mpr low⟩
    · exact (FourthRep.rep_iff bound).mpr ⟨16,by decide,67,by decide,q,quotient_bound,by omega,high.mpr upper⟩

private def lowMask (start width : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs => if start ≤ q ∧ q < start+width then (1 <<< (q-start)) ||| lowMask start width qs
             else lowMask start width qs

private theorem lowMask_exact (start width i : ℕ) (inside : i < width) (xs : List ℕ) :
    (lowMask start width xs).testBit i = true ↔ start+i ∈ xs := by
  induction xs with
  | nil => simp [lowMask]
  | cons q qs ih =>
      by_cases h : start ≤ q ∧ q < start+width
      · simp only [lowMask,if_pos h,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
          Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,List.mem_cons]
        have eq' : (q-start ≤ i ∧ i-(q-start)=0) ↔ start+i=q := by omega
        exact or_congr eq' Iff.rfl
      · have no : start+i ≠ q := by omega
        simp [lowMask,h,ih,no]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def pairTable : List ℕ := eval% pairs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable_eq : pairTable = pairs := by decide +kernel

private def blockMask (start width : ℕ) :=
  lowMask start width pairTable ||| FourthExchange.GlobalLow.slice bitmap base start width

private theorem block_exact (start width i : ℕ) (inside : i < width) (lim : start+width ≤ cut) :
    (blockMask start width).testBit i = true ↔ FourthRep.BRep (240*(start+i)+83) := by
  have hi := FourthExchange.GlobalLow.bit_slice bitmap base start width i inside
  have target (q : ℕ) : (bitmap <<< base).testBit q = highBit q := by simp [Nat.testBit_shiftLeft,highBit]
  have total : start+i < cut := by
    change start+width ≤ 1175729680 at lim
    change start+i < 1175729680
    omega
  rw [blockMask,Nat.testBit_lor,Bool.or_eq_true,lowMask_exact start width i inside,pairTable_eq,
      hi,target,representable (start+i) total]

private noncomputable def missingAt (n : ℕ) :=
  ∑ q ∈ range n, (if ¬ FourthRep.BRep (240*q+83) then 1 else 0 : ℕ)

private theorem extend_count {start width old next : ℕ}
    (sizes : start+width ≤ cut) (small : (width+31)/32 < 4294967295)
    (before : missingAt start = old)
    (count : FourthWinFast.pop width (blockMask start width) = next) :
    missingAt (start+width)=old+next := by
  unfold missingAt at before ⊢
  rw [sum_range_add,before]
  rw [pop_eq_sum _ _ small] at count
  rw [← count]
  congr 1
  unfold missingSum
  apply sum_congr rfl
  intro i hi
  have iff := block_exact start width i (mem_range.mp hi) sizes
  cases h : (blockMask start width).testBit i <;> simp_all

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block0 : FourthWinFast.pop 8388608 (blockMask 0 8388608) = 8387719 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block1 : FourthWinFast.pop 8388608 (blockMask 8388608 8388608) = 8388303 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block2 : FourthWinFast.pop 8388608 (blockMask 16777216 8388608) = 8388360 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block3 : FourthWinFast.pop 8388608 (blockMask 25165824 8388608) = 8388420 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block4 : FourthWinFast.pop 8388608 (blockMask 33554432 8388608) = 8388454 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block5 : FourthWinFast.pop 8388608 (blockMask 41943040 8388608) = 8388488 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block6 : FourthWinFast.pop 8388608 (blockMask 50331648 8388608) = 8388511 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block7 : FourthWinFast.pop 8388608 (blockMask 58720256 8388608) = 8388455 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block8 : FourthWinFast.pop 8388608 (blockMask 67108864 8388608) = 8388521 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block9 : FourthWinFast.pop 8388608 (blockMask 75497472 8388608) = 8388490 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block10 : FourthWinFast.pop 8388608 (blockMask 83886080 8388608) = 8388488 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block11 : FourthWinFast.pop 8388608 (blockMask 92274688 8388608) = 8388526 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block12 : FourthWinFast.pop 8388608 (blockMask 100663296 8388608) = 8388498 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block13 : FourthWinFast.pop 8388608 (blockMask 109051904 8388608) = 8388531 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block14 : FourthWinFast.pop 8388608 (blockMask 117440512 8388608) = 8388561 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block15 : FourthWinFast.pop 8388608 (blockMask 125829120 8388608) = 8388499 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block16 : FourthWinFast.pop 8388608 (blockMask 134217728 8388608) = 8388566 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block17 : FourthWinFast.pop 8388608 (blockMask 142606336 8388608) = 8388497 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block18 : FourthWinFast.pop 8388608 (blockMask 150994944 8388608) = 8388530 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block19 : FourthWinFast.pop 8388608 (blockMask 159383552 8388608) = 8388534 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block20 : FourthWinFast.pop 8388608 (blockMask 167772160 8388608) = 8388528 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block21 : FourthWinFast.pop 8388608 (blockMask 176160768 8388608) = 8388541 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block22 : FourthWinFast.pop 8388608 (blockMask 184549376 8388608) = 8388503 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block23 : FourthWinFast.pop 8388608 (blockMask 192937984 8388608) = 8388520 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block24 : FourthWinFast.pop 8388608 (blockMask 201326592 8388608) = 8388560 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block25 : FourthWinFast.pop 8388608 (blockMask 209715200 8388608) = 8388578 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block26 : FourthWinFast.pop 8388608 (blockMask 218103808 8388608) = 8388536 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block27 : FourthWinFast.pop 8388608 (blockMask 226492416 8388608) = 8388557 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block28 : FourthWinFast.pop 8388608 (blockMask 234881024 8388608) = 8388536 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block29 : FourthWinFast.pop 8388608 (blockMask 243269632 8388608) = 8388563 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block30 : FourthWinFast.pop 8388608 (blockMask 251658240 8388608) = 8388547 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block31 : FourthWinFast.pop 8388608 (blockMask 260046848 8388608) = 8388541 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block32 : FourthWinFast.pop 8388608 (blockMask 268435456 8388608) = 8388569 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block33 : FourthWinFast.pop 8388608 (blockMask 276824064 8388608) = 8388536 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block34 : FourthWinFast.pop 8388608 (blockMask 285212672 8388608) = 8388577 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block35 : FourthWinFast.pop 8388608 (blockMask 293601280 8388608) = 8388583 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block36 : FourthWinFast.pop 8388608 (blockMask 301989888 8388608) = 8388550 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block37 : FourthWinFast.pop 8388608 (blockMask 310378496 8388608) = 8388538 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block38 : FourthWinFast.pop 8388608 (blockMask 318767104 8388608) = 8388578 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block39 : FourthWinFast.pop 8388608 (blockMask 327155712 8388608) = 8388583 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block40 : FourthWinFast.pop 8388608 (blockMask 335544320 8388608) = 8388589 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block41 : FourthWinFast.pop 8388608 (blockMask 343932928 8388608) = 8388586 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block42 : FourthWinFast.pop 8388608 (blockMask 352321536 8388608) = 8388560 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block43 : FourthWinFast.pop 8388608 (blockMask 360710144 8388608) = 8388583 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block44 : FourthWinFast.pop 8388608 (blockMask 369098752 8388608) = 8388549 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block45 : FourthWinFast.pop 8388608 (blockMask 377487360 8388608) = 8388584 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block46 : FourthWinFast.pop 8388608 (blockMask 385875968 8388608) = 8388588 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block47 : FourthWinFast.pop 8388608 (blockMask 394264576 8388608) = 8388557 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block48 : FourthWinFast.pop 8388608 (blockMask 402653184 8388608) = 8388582 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block49 : FourthWinFast.pop 8388608 (blockMask 411041792 8388608) = 8388560 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block50 : FourthWinFast.pop 8388608 (blockMask 419430400 8388608) = 8388571 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block51 : FourthWinFast.pop 8388608 (blockMask 427819008 8388608) = 8388590 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block52 : FourthWinFast.pop 8388608 (blockMask 436207616 8388608) = 8388515 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block53 : FourthWinFast.pop 8388608 (blockMask 444596224 8388608) = 8388576 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block54 : FourthWinFast.pop 8388608 (blockMask 452984832 8388608) = 8388579 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block55 : FourthWinFast.pop 8388608 (blockMask 461373440 8388608) = 8388542 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block56 : FourthWinFast.pop 8388608 (blockMask 469762048 8388608) = 8388586 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block57 : FourthWinFast.pop 8388608 (blockMask 478150656 8388608) = 8388589 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block58 : FourthWinFast.pop 8388608 (blockMask 486539264 8388608) = 8388573 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block59 : FourthWinFast.pop 8388608 (blockMask 494927872 8388608) = 8388566 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block60 : FourthWinFast.pop 8388608 (blockMask 503316480 8388608) = 8388586 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block61 : FourthWinFast.pop 8388608 (blockMask 511705088 8388608) = 8388552 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block62 : FourthWinFast.pop 8388608 (blockMask 520093696 8388608) = 8388583 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block63 : FourthWinFast.pop 8388608 (blockMask 528482304 8388608) = 8388567 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block64 : FourthWinFast.pop 8388608 (blockMask 536870912 8388608) = 8388539 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block65 : FourthWinFast.pop 8388608 (blockMask 545259520 8388608) = 8388573 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block66 : FourthWinFast.pop 8388608 (blockMask 553648128 8388608) = 8388581 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block67 : FourthWinFast.pop 8388608 (blockMask 562036736 8388608) = 8388546 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block68 : FourthWinFast.pop 8388608 (blockMask 570425344 8388608) = 8388583 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block69 : FourthWinFast.pop 8388608 (blockMask 578813952 8388608) = 8388588 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block70 : FourthWinFast.pop 8388608 (blockMask 587202560 8388608) = 8388546 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block71 : FourthWinFast.pop 8388608 (blockMask 595591168 8388608) = 8388567 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block72 : FourthWinFast.pop 8388608 (blockMask 603979776 8388608) = 8388533 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block73 : FourthWinFast.pop 8388608 (blockMask 612368384 8388608) = 8388566 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block74 : FourthWinFast.pop 8388608 (blockMask 620756992 8388608) = 8388580 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block75 : FourthWinFast.pop 8388608 (blockMask 629145600 8388608) = 8388586 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block76 : FourthWinFast.pop 8388608 (blockMask 637534208 8388608) = 8388588 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block77 : FourthWinFast.pop 8388608 (blockMask 645922816 8388608) = 8388588 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block78 : FourthWinFast.pop 8388608 (blockMask 654311424 8388608) = 8388562 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block79 : FourthWinFast.pop 8388608 (blockMask 662700032 8388608) = 8388581 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block80 : FourthWinFast.pop 8388608 (blockMask 671088640 8388608) = 8388585 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block81 : FourthWinFast.pop 8388608 (blockMask 679477248 8388608) = 8388585 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block82 : FourthWinFast.pop 8388608 (blockMask 687865856 8388608) = 8388596 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block83 : FourthWinFast.pop 8388608 (blockMask 696254464 8388608) = 8388563 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block84 : FourthWinFast.pop 8388608 (blockMask 704643072 8388608) = 8388552 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block85 : FourthWinFast.pop 8388608 (blockMask 713031680 8388608) = 8388571 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block86 : FourthWinFast.pop 8388608 (blockMask 721420288 8388608) = 8388583 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block87 : FourthWinFast.pop 8388608 (blockMask 729808896 8388608) = 8388542 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block88 : FourthWinFast.pop 8388608 (blockMask 738197504 8388608) = 8388578 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block89 : FourthWinFast.pop 8388608 (blockMask 746586112 8388608) = 8388574 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block90 : FourthWinFast.pop 8388608 (blockMask 754974720 8388608) = 8388522 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block91 : FourthWinFast.pop 8388608 (blockMask 763363328 8388608) = 8388530 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block92 : FourthWinFast.pop 8388608 (blockMask 771751936 8388608) = 8388474 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block93 : FourthWinFast.pop 8388608 (blockMask 780140544 8388608) = 8388360 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block94 : FourthWinFast.pop 8388608 (blockMask 788529152 8388608) = 8388144 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block95 : FourthWinFast.pop 8388608 (blockMask 796917760 8388608) = 8387831 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block96 : FourthWinFast.pop 8388608 (blockMask 805306368 8388608) = 8387306 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block97 : FourthWinFast.pop 8388608 (blockMask 813694976 8388608) = 8386323 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block98 : FourthWinFast.pop 8388608 (blockMask 822083584 8388608) = 8384682 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block99 : FourthWinFast.pop 8388608 (blockMask 830472192 8388608) = 8382108 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block100 : FourthWinFast.pop 8388608 (blockMask 838860800 8388608) = 8377944 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block101 : FourthWinFast.pop 8388608 (blockMask 847249408 8388608) = 8371127 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block102 : FourthWinFast.pop 8388608 (blockMask 855638016 8388608) = 8360325 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block103 : FourthWinFast.pop 8388608 (blockMask 864026624 8388608) = 8343265 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block104 : FourthWinFast.pop 8388608 (blockMask 872415232 8388608) = 8316074 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block105 : FourthWinFast.pop 8388608 (blockMask 880803840 8388608) = 8277590 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block106 : FourthWinFast.pop 8388608 (blockMask 889192448 8388608) = 8216921 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block107 : FourthWinFast.pop 8388608 (blockMask 897581056 8388608) = 8127988 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block108 : FourthWinFast.pop 8388608 (blockMask 905969664 8388608) = 7998864 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block109 : FourthWinFast.pop 8388608 (blockMask 914358272 8388608) = 7810279 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block110 : FourthWinFast.pop 8388608 (blockMask 922746880 8388608) = 7541888 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block111 : FourthWinFast.pop 8388608 (blockMask 931135488 8388608) = 7172587 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block112 : FourthWinFast.pop 8388608 (blockMask 939524096 8388608) = 6671893 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block113 : FourthWinFast.pop 8388608 (blockMask 947912704 8388608) = 6015468 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block114 : FourthWinFast.pop 8388608 (blockMask 956301312 8388608) = 5217387 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block115 : FourthWinFast.pop 8388608 (blockMask 964689920 8388608) = 4268007 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block116 : FourthWinFast.pop 8388608 (blockMask 973078528 8388608) = 3249125 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block117 : FourthWinFast.pop 8388608 (blockMask 981467136 8388608) = 2243876 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block118 : FourthWinFast.pop 8388608 (blockMask 989855744 8388608) = 1358921 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block119 : FourthWinFast.pop 8388608 (blockMask 998244352 8388608) = 700764 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block120 : FourthWinFast.pop 8388608 (blockMask 1006632960 8388608) = 293682 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block121 : FourthWinFast.pop 8388608 (blockMask 1015021568 8388608) = 93493 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block122 : FourthWinFast.pop 8388608 (blockMask 1023410176 8388608) = 21463 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block123 : FourthWinFast.pop 8388608 (blockMask 1031798784 8388608) = 3178 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block124 : FourthWinFast.pop 8388608 (blockMask 1040187392 8388608) = 294 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block125 : FourthWinFast.pop 8388608 (blockMask 1048576000 8388608) = 12 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block126 : FourthWinFast.pop 8388608 (blockMask 1056964608 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block127 : FourthWinFast.pop 8388608 (blockMask 1065353216 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block128 : FourthWinFast.pop 8388608 (blockMask 1073741824 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block129 : FourthWinFast.pop 8388608 (blockMask 1082130432 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block130 : FourthWinFast.pop 8388608 (blockMask 1090519040 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block131 : FourthWinFast.pop 8388608 (blockMask 1098907648 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block132 : FourthWinFast.pop 8388608 (blockMask 1107296256 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block133 : FourthWinFast.pop 8388608 (blockMask 1115684864 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block134 : FourthWinFast.pop 8388608 (blockMask 1124073472 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block135 : FourthWinFast.pop 8388608 (blockMask 1132462080 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block136 : FourthWinFast.pop 8388608 (blockMask 1140850688 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block137 : FourthWinFast.pop 8388608 (blockMask 1149239296 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block138 : FourthWinFast.pop 8388608 (blockMask 1157627904 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block139 : FourthWinFast.pop 8388608 (blockMask 1166016512 8388608) = 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block140 : FourthWinFast.pop 1324560 (blockMask 1174405120 1324560) = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem tally : missingAt 1175729680 = 965891219 := by
  have zero : missingAt 0 = 0 := by simp [missingAt]
  have p0 : missingAt 8388608 = 8387719 :=
    extend_count (by decide) (by decide) zero block0
  have p1 : missingAt 16777216 = 16776022 :=
    extend_count (by decide) (by decide) p0 block1
  have p2 : missingAt 25165824 = 25164382 :=
    extend_count (by decide) (by decide) p1 block2
  have p3 : missingAt 33554432 = 33552802 :=
    extend_count (by decide) (by decide) p2 block3
  have p4 : missingAt 41943040 = 41941256 :=
    extend_count (by decide) (by decide) p3 block4
  have p5 : missingAt 50331648 = 50329744 :=
    extend_count (by decide) (by decide) p4 block5
  have p6 : missingAt 58720256 = 58718255 :=
    extend_count (by decide) (by decide) p5 block6
  have p7 : missingAt 67108864 = 67106710 :=
    extend_count (by decide) (by decide) p6 block7
  have p8 : missingAt 75497472 = 75495231 :=
    extend_count (by decide) (by decide) p7 block8
  have p9 : missingAt 83886080 = 83883721 :=
    extend_count (by decide) (by decide) p8 block9
  have p10 : missingAt 92274688 = 92272209 :=
    extend_count (by decide) (by decide) p9 block10
  have p11 : missingAt 100663296 = 100660735 :=
    extend_count (by decide) (by decide) p10 block11
  have p12 : missingAt 109051904 = 109049233 :=
    extend_count (by decide) (by decide) p11 block12
  have p13 : missingAt 117440512 = 117437764 :=
    extend_count (by decide) (by decide) p12 block13
  have p14 : missingAt 125829120 = 125826325 :=
    extend_count (by decide) (by decide) p13 block14
  have p15 : missingAt 134217728 = 134214824 :=
    extend_count (by decide) (by decide) p14 block15
  have p16 : missingAt 142606336 = 142603390 :=
    extend_count (by decide) (by decide) p15 block16
  have p17 : missingAt 150994944 = 150991887 :=
    extend_count (by decide) (by decide) p16 block17
  have p18 : missingAt 159383552 = 159380417 :=
    extend_count (by decide) (by decide) p17 block18
  have p19 : missingAt 167772160 = 167768951 :=
    extend_count (by decide) (by decide) p18 block19
  have p20 : missingAt 176160768 = 176157479 :=
    extend_count (by decide) (by decide) p19 block20
  have p21 : missingAt 184549376 = 184546020 :=
    extend_count (by decide) (by decide) p20 block21
  have p22 : missingAt 192937984 = 192934523 :=
    extend_count (by decide) (by decide) p21 block22
  have p23 : missingAt 201326592 = 201323043 :=
    extend_count (by decide) (by decide) p22 block23
  have p24 : missingAt 209715200 = 209711603 :=
    extend_count (by decide) (by decide) p23 block24
  have p25 : missingAt 218103808 = 218100181 :=
    extend_count (by decide) (by decide) p24 block25
  have p26 : missingAt 226492416 = 226488717 :=
    extend_count (by decide) (by decide) p25 block26
  have p27 : missingAt 234881024 = 234877274 :=
    extend_count (by decide) (by decide) p26 block27
  have p28 : missingAt 243269632 = 243265810 :=
    extend_count (by decide) (by decide) p27 block28
  have p29 : missingAt 251658240 = 251654373 :=
    extend_count (by decide) (by decide) p28 block29
  have p30 : missingAt 260046848 = 260042920 :=
    extend_count (by decide) (by decide) p29 block30
  have p31 : missingAt 268435456 = 268431461 :=
    extend_count (by decide) (by decide) p30 block31
  have p32 : missingAt 276824064 = 276820030 :=
    extend_count (by decide) (by decide) p31 block32
  have p33 : missingAt 285212672 = 285208566 :=
    extend_count (by decide) (by decide) p32 block33
  have p34 : missingAt 293601280 = 293597143 :=
    extend_count (by decide) (by decide) p33 block34
  have p35 : missingAt 301989888 = 301985726 :=
    extend_count (by decide) (by decide) p34 block35
  have p36 : missingAt 310378496 = 310374276 :=
    extend_count (by decide) (by decide) p35 block36
  have p37 : missingAt 318767104 = 318762814 :=
    extend_count (by decide) (by decide) p36 block37
  have p38 : missingAt 327155712 = 327151392 :=
    extend_count (by decide) (by decide) p37 block38
  have p39 : missingAt 335544320 = 335539975 :=
    extend_count (by decide) (by decide) p38 block39
  have p40 : missingAt 343932928 = 343928564 :=
    extend_count (by decide) (by decide) p39 block40
  have p41 : missingAt 352321536 = 352317150 :=
    extend_count (by decide) (by decide) p40 block41
  have p42 : missingAt 360710144 = 360705710 :=
    extend_count (by decide) (by decide) p41 block42
  have p43 : missingAt 369098752 = 369094293 :=
    extend_count (by decide) (by decide) p42 block43
  have p44 : missingAt 377487360 = 377482842 :=
    extend_count (by decide) (by decide) p43 block44
  have p45 : missingAt 385875968 = 385871426 :=
    extend_count (by decide) (by decide) p44 block45
  have p46 : missingAt 394264576 = 394260014 :=
    extend_count (by decide) (by decide) p45 block46
  have p47 : missingAt 402653184 = 402648571 :=
    extend_count (by decide) (by decide) p46 block47
  have p48 : missingAt 411041792 = 411037153 :=
    extend_count (by decide) (by decide) p47 block48
  have p49 : missingAt 419430400 = 419425713 :=
    extend_count (by decide) (by decide) p48 block49
  have p50 : missingAt 427819008 = 427814284 :=
    extend_count (by decide) (by decide) p49 block50
  have p51 : missingAt 436207616 = 436202874 :=
    extend_count (by decide) (by decide) p50 block51
  have p52 : missingAt 444596224 = 444591389 :=
    extend_count (by decide) (by decide) p51 block52
  have p53 : missingAt 452984832 = 452979965 :=
    extend_count (by decide) (by decide) p52 block53
  have p54 : missingAt 461373440 = 461368544 :=
    extend_count (by decide) (by decide) p53 block54
  have p55 : missingAt 469762048 = 469757086 :=
    extend_count (by decide) (by decide) p54 block55
  have p56 : missingAt 478150656 = 478145672 :=
    extend_count (by decide) (by decide) p55 block56
  have p57 : missingAt 486539264 = 486534261 :=
    extend_count (by decide) (by decide) p56 block57
  have p58 : missingAt 494927872 = 494922834 :=
    extend_count (by decide) (by decide) p57 block58
  have p59 : missingAt 503316480 = 503311400 :=
    extend_count (by decide) (by decide) p58 block59
  have p60 : missingAt 511705088 = 511699986 :=
    extend_count (by decide) (by decide) p59 block60
  have p61 : missingAt 520093696 = 520088538 :=
    extend_count (by decide) (by decide) p60 block61
  have p62 : missingAt 528482304 = 528477121 :=
    extend_count (by decide) (by decide) p61 block62
  have p63 : missingAt 536870912 = 536865688 :=
    extend_count (by decide) (by decide) p62 block63
  have p64 : missingAt 545259520 = 545254227 :=
    extend_count (by decide) (by decide) p63 block64
  have p65 : missingAt 553648128 = 553642800 :=
    extend_count (by decide) (by decide) p64 block65
  have p66 : missingAt 562036736 = 562031381 :=
    extend_count (by decide) (by decide) p65 block66
  have p67 : missingAt 570425344 = 570419927 :=
    extend_count (by decide) (by decide) p66 block67
  have p68 : missingAt 578813952 = 578808510 :=
    extend_count (by decide) (by decide) p67 block68
  have p69 : missingAt 587202560 = 587197098 :=
    extend_count (by decide) (by decide) p68 block69
  have p70 : missingAt 595591168 = 595585644 :=
    extend_count (by decide) (by decide) p69 block70
  have p71 : missingAt 603979776 = 603974211 :=
    extend_count (by decide) (by decide) p70 block71
  have p72 : missingAt 612368384 = 612362744 :=
    extend_count (by decide) (by decide) p71 block72
  have p73 : missingAt 620756992 = 620751310 :=
    extend_count (by decide) (by decide) p72 block73
  have p74 : missingAt 629145600 = 629139890 :=
    extend_count (by decide) (by decide) p73 block74
  have p75 : missingAt 637534208 = 637528476 :=
    extend_count (by decide) (by decide) p74 block75
  have p76 : missingAt 645922816 = 645917064 :=
    extend_count (by decide) (by decide) p75 block76
  have p77 : missingAt 654311424 = 654305652 :=
    extend_count (by decide) (by decide) p76 block77
  have p78 : missingAt 662700032 = 662694214 :=
    extend_count (by decide) (by decide) p77 block78
  have p79 : missingAt 671088640 = 671082795 :=
    extend_count (by decide) (by decide) p78 block79
  have p80 : missingAt 679477248 = 679471380 :=
    extend_count (by decide) (by decide) p79 block80
  have p81 : missingAt 687865856 = 687859965 :=
    extend_count (by decide) (by decide) p80 block81
  have p82 : missingAt 696254464 = 696248561 :=
    extend_count (by decide) (by decide) p81 block82
  have p83 : missingAt 704643072 = 704637124 :=
    extend_count (by decide) (by decide) p82 block83
  have p84 : missingAt 713031680 = 713025676 :=
    extend_count (by decide) (by decide) p83 block84
  have p85 : missingAt 721420288 = 721414247 :=
    extend_count (by decide) (by decide) p84 block85
  have p86 : missingAt 729808896 = 729802830 :=
    extend_count (by decide) (by decide) p85 block86
  have p87 : missingAt 738197504 = 738191372 :=
    extend_count (by decide) (by decide) p86 block87
  have p88 : missingAt 746586112 = 746579950 :=
    extend_count (by decide) (by decide) p87 block88
  have p89 : missingAt 754974720 = 754968524 :=
    extend_count (by decide) (by decide) p88 block89
  have p90 : missingAt 763363328 = 763357046 :=
    extend_count (by decide) (by decide) p89 block90
  have p91 : missingAt 771751936 = 771745576 :=
    extend_count (by decide) (by decide) p90 block91
  have p92 : missingAt 780140544 = 780134050 :=
    extend_count (by decide) (by decide) p91 block92
  have p93 : missingAt 788529152 = 788522410 :=
    extend_count (by decide) (by decide) p92 block93
  have p94 : missingAt 796917760 = 796910554 :=
    extend_count (by decide) (by decide) p93 block94
  have p95 : missingAt 805306368 = 805298385 :=
    extend_count (by decide) (by decide) p94 block95
  have p96 : missingAt 813694976 = 813685691 :=
    extend_count (by decide) (by decide) p95 block96
  have p97 : missingAt 822083584 = 822072014 :=
    extend_count (by decide) (by decide) p96 block97
  have p98 : missingAt 830472192 = 830456696 :=
    extend_count (by decide) (by decide) p97 block98
  have p99 : missingAt 838860800 = 838838804 :=
    extend_count (by decide) (by decide) p98 block99
  have p100 : missingAt 847249408 = 847216748 :=
    extend_count (by decide) (by decide) p99 block100
  have p101 : missingAt 855638016 = 855587875 :=
    extend_count (by decide) (by decide) p100 block101
  have p102 : missingAt 864026624 = 863948200 :=
    extend_count (by decide) (by decide) p101 block102
  have p103 : missingAt 872415232 = 872291465 :=
    extend_count (by decide) (by decide) p102 block103
  have p104 : missingAt 880803840 = 880607539 :=
    extend_count (by decide) (by decide) p103 block104
  have p105 : missingAt 889192448 = 888885129 :=
    extend_count (by decide) (by decide) p104 block105
  have p106 : missingAt 897581056 = 897102050 :=
    extend_count (by decide) (by decide) p105 block106
  have p107 : missingAt 905969664 = 905230038 :=
    extend_count (by decide) (by decide) p106 block107
  have p108 : missingAt 914358272 = 913228902 :=
    extend_count (by decide) (by decide) p107 block108
  have p109 : missingAt 922746880 = 921039181 :=
    extend_count (by decide) (by decide) p108 block109
  have p110 : missingAt 931135488 = 928581069 :=
    extend_count (by decide) (by decide) p109 block110
  have p111 : missingAt 939524096 = 935753656 :=
    extend_count (by decide) (by decide) p110 block111
  have p112 : missingAt 947912704 = 942425549 :=
    extend_count (by decide) (by decide) p111 block112
  have p113 : missingAt 956301312 = 948441017 :=
    extend_count (by decide) (by decide) p112 block113
  have p114 : missingAt 964689920 = 953658404 :=
    extend_count (by decide) (by decide) p113 block114
  have p115 : missingAt 973078528 = 957926411 :=
    extend_count (by decide) (by decide) p114 block115
  have p116 : missingAt 981467136 = 961175536 :=
    extend_count (by decide) (by decide) p115 block116
  have p117 : missingAt 989855744 = 963419412 :=
    extend_count (by decide) (by decide) p116 block117
  have p118 : missingAt 998244352 = 964778333 :=
    extend_count (by decide) (by decide) p117 block118
  have p119 : missingAt 1006632960 = 965479097 :=
    extend_count (by decide) (by decide) p118 block119
  have p120 : missingAt 1015021568 = 965772779 :=
    extend_count (by decide) (by decide) p119 block120
  have p121 : missingAt 1023410176 = 965866272 :=
    extend_count (by decide) (by decide) p120 block121
  have p122 : missingAt 1031798784 = 965887735 :=
    extend_count (by decide) (by decide) p121 block122
  have p123 : missingAt 1040187392 = 965890913 :=
    extend_count (by decide) (by decide) p122 block123
  have p124 : missingAt 1048576000 = 965891207 :=
    extend_count (by decide) (by decide) p123 block124
  have p125 : missingAt 1056964608 = 965891219 :=
    extend_count (by decide) (by decide) p124 block125
  have p126 : missingAt 1065353216 = 965891219 :=
    extend_count (by decide) (by decide) p125 block126
  have p127 : missingAt 1073741824 = 965891219 :=
    extend_count (by decide) (by decide) p126 block127
  have p128 : missingAt 1082130432 = 965891219 :=
    extend_count (by decide) (by decide) p127 block128
  have p129 : missingAt 1090519040 = 965891219 :=
    extend_count (by decide) (by decide) p128 block129
  have p130 : missingAt 1098907648 = 965891219 :=
    extend_count (by decide) (by decide) p129 block130
  have p131 : missingAt 1107296256 = 965891219 :=
    extend_count (by decide) (by decide) p130 block131
  have p132 : missingAt 1115684864 = 965891219 :=
    extend_count (by decide) (by decide) p131 block132
  have p133 : missingAt 1124073472 = 965891219 :=
    extend_count (by decide) (by decide) p132 block133
  have p134 : missingAt 1132462080 = 965891219 :=
    extend_count (by decide) (by decide) p133 block134
  have p135 : missingAt 1140850688 = 965891219 :=
    extend_count (by decide) (by decide) p134 block135
  have p136 : missingAt 1149239296 = 965891219 :=
    extend_count (by decide) (by decide) p135 block136
  have p137 : missingAt 1157627904 = 965891219 :=
    extend_count (by decide) (by decide) p136 block137
  have p138 : missingAt 1166016512 = 965891219 :=
    extend_count (by decide) (by decide) p137 block138
  have p139 : missingAt 1174405120 = 965891219 :=
    extend_count (by decide) (by decide) p138 block139
  have p140 : missingAt 1175729680 = 965891219 :=
    extend_count (by decide) (by decide) p139 block140
  exact p140


private theorem prefix_count :
    ((range cut).filter (fun q => ¬ FourthRep.BRep (240*q+83))).card = 965891219 := by
  rw [Finset.card_filter]
  exact tally

end Prefix83

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 :=
  Prefix83.prefix_count
