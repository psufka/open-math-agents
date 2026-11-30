import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1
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


namespace SevenCount
open Finset FourthQuotientCount
open FourthQuotientCount.DAG.Audit.Data

/-- The index cutoff for the strict pure-seven count. -/
def bound : ℕ := 716306294

def Exact (n k v : ℕ) : Prop := ∀ q < bound,
  v.testBit q = true ↔ Reach weight (range n) k q

structure Cell (n k : ℕ) where
  bits : ℕ
  exact : Exact n k bits

def unitCell (n : ℕ) : Cell n 0 := ⟨1,by
  intro q hq
  exact Nat.testBit_one_eq_true_iff_self_eq_zero.trans empty_card.symm⟩

def zeroCell (n k : ℕ) (h : n<k) : Cell n k := ⟨0,by
  intro q hq
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
  rintro ⟨s,hs,card,_⟩
  have t := Finset.card_le_card hs
  rw [card,Finset.card_range] at t
  omega⟩

def addPrime {n k : ℕ} (s : Cell n (k+1)) (t : Cell n k) : Cell (n+1) (k+1) :=
  ⟨s.bits ||| (t.bits <<< weight n),by
    intro q hq
    rw [Finset.range_add_one,reach_step (by simp)]
    simp only [Nat.testBit_lor,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq]
    rw [s.exact q hq,t.exact (q-weight n) (by omega)]⟩

def capBits {n k : ℕ} (c : Cell n k) : Cell n k :=
  ⟨c.bits &&& ((1 <<< bound)-1),by
    intro q hq
    simp only [Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hq,
      decide_true,Bool.and_true]
    exact c.exact q hq⟩

def checkpoint {n k : ℕ} (c : Cell n k) (v : ℕ) (h : v=c.bits) : Cell n k :=
  ⟨v,h.symm ▸ c.exact⟩

def propose (n k cap : ℕ) : ℕ := Id.run do
  let mut row := (Array.replicate (k+1) 0).set! 0 1
  let mask := (1 <<< cap)-1
  for i in [:n] do
    let d := weight i
    if d < cap then
      for j in [:min k (i+1)] do
        let u := min k (i+1)-j
        row := row.set! u ((row[u]?.getD 0) ||| (((row[u-1]?.getD 0) <<< d) &&& mask))
  return row[k]?.getD 0

end SevenCount


namespace SevenCount

structure Limited (n k cap : ℕ) where
  bits : ℕ
  exact : ∀ q < cap, bits.testBit q = true ↔ FourthQuotientCount.Reach
    FourthQuotientCount.DAG.Audit.Data.weight (Finset.range n) k q

open Finset FourthQuotientCount
open FourthQuotientCount.DAG.Audit.Data

def lowBits (v c : ℕ) : ℕ := if v >>> c = 0 then v else v &&& ((1 <<< c)-1)

theorem lowBits_bit (v c q : ℕ) (hc : q<c) : (lowBits v c).testBit q = v.testBit q := by
  unfold lowBits
  split
  · rfl
  · simp [Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hc]

def limitExact {n k : ℕ} (old : Cell n k) (cap : ℕ) (le : cap≤bound) : Limited n k cap :=
  ⟨lowBits old.bits cap,by
    intro q hq
    rw [lowBits_bit _ _ _ hq]
    exact old.exact q (lt_of_lt_of_le hq le)⟩

def blank (n k : ℕ) : Limited n k 0 := ⟨0,by intro q h; omega⟩

def combineLimit (s t d c : ℕ) :=
  lowBits s c ||| (if d<c then (lowBits t (c-d)) <<< d else 0)

def limitedNext {n k a b : ℕ} (s : Limited n (k+1) a) (t : Limited n k b) (d c : ℕ)
    (weightOK : weight n=d) (skipOK : c≤a) (takeOK : c-d≤b) : Limited (n+1) (k+1) c :=
  ⟨combineLimit s.bits t.bits d c,by
    intro q hq
    rw [Finset.range_add_one,reach_step (by simp),weightOK]
    simp only [combineLimit,Nat.testBit_lor,Bool.or_eq_true,lowBits_bit _ _ _ hq,s.exact q (by omega)]
    by_cases within : d<c
    · simp only [if_pos within,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      by_cases reached : d≤q
      · rw [lowBits_bit _ _ _ (by omega),t.exact _ (by omega)]
      · simp [reached]
    · simp [within,show ¬ d≤q by omega]⟩

def limitedCheckpoint {n k cap : ℕ} (old : Limited n k cap) (v : ℕ) (eq : v=old.bits) : Limited n k cap :=
  ⟨v,eq.symm ▸ old.exact⟩

/-- Build a proposed numerical checkpoint while discarding weights that
cannot contribute to a final sum below the requested bound. -/
def proposedLimit (n k cap : ℕ) : ℕ := Id.run do
  let mut row := (Array.replicate (k+1) 0).set! 0 1
  for i in [:n] do
    let w := weight i
    for j in [:min k (i+1)] do
      let u := min k (i+1)-j
      let remaining := k-u
      if n-(i+1) < remaining then
        row := row.set! u 0
      else
        let mut extra := 0
        for a in [:remaining] do
          extra := extra+weight (i+1+a)
        let c := cap-extra
        row := row.set! u (combineLimit (row[u]?.getD 0) (row[u-1]?.getD 0) w c)
  return row[k]?.getD 0

end SevenCount

namespace SevenCount.Direct
noncomputable def v114_7 : ℕ := eval% (proposedLimit 114 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v111_6 : ℕ := eval% (proposedLimit 111 6 55755536)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v108_6 : ℕ := eval% (proposedLimit 108 6 127963205)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v104_6 : ℕ := eval% (proposedLimit 104 6 201068714)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v100_6 : ℕ := eval% (proposedLimit 100 6 279551356)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v96_6 : ℕ := eval% (proposedLimit 96 6 359380595)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v93_5 : ℕ := eval% (proposedLimit 93 5 129626373)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v90_5 : ℕ := eval% (proposedLimit 90 5 215799850)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v87_4 : ℕ := eval% (proposedLimit 87 4 64409965)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v84_4 : ℕ := eval% (proposedLimit 84 4 154901509)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v82_3 : ℕ := eval% (proposedLimit 82 3 16557488)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v80_3 : ℕ := eval% (proposedLimit 80 3 85264035)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v78_3 : ℕ := eval% (proposedLimit 78 3 140410335)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v76_2 : ℕ := eval% (proposedLimit 76 2 50146944)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v74_2 : ℕ := eval% (proposedLimit 74 2 129154093)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v72_1 : ℕ := eval% (proposedLimit 72 1 74981861)
end SevenCount.Direct

namespace SevenCount.Numerical
noncomputable section
def c1_1 : Cell 1 1 := addPrime (zeroCell 0 1 (by decide)) (unitCell 0)
def c2_1 : Cell 2 1 := addPrime c1_1 (unitCell 1)
def c2_2 : Cell 2 2 := addPrime (zeroCell 1 2 (by decide)) c1_1
def c3_1 : Cell 3 1 := addPrime c2_1 (unitCell 2)
def c3_2 : Cell 3 2 := addPrime c2_2 c2_1
def c3_3 : Cell 3 3 := addPrime (zeroCell 2 3 (by decide)) c2_2
def c4_1 : Cell 4 1 := addPrime c3_1 (unitCell 3)
def c4_2 : Cell 4 2 := addPrime c3_2 c3_1
def c4_3 : Cell 4 3 := addPrime c3_3 c3_2
def c4_4 : Cell 4 4 := addPrime (zeroCell 3 4 (by decide)) c3_3
def c5_1 : Cell 5 1 := addPrime c4_1 (unitCell 4)
def c5_2 : Cell 5 2 := addPrime c4_2 c4_1
def c5_3 : Cell 5 3 := addPrime c4_3 c4_2
def c5_4 : Cell 5 4 := addPrime c4_4 c4_3
def c5_5 : Cell 5 5 := addPrime (zeroCell 4 5 (by decide)) c4_4
def c6_1 : Cell 6 1 := addPrime c5_1 (unitCell 5)
def c6_2 : Cell 6 2 := addPrime c5_2 c5_1
def c6_3 : Cell 6 3 := addPrime c5_3 c5_2
def c6_4 : Cell 6 4 := addPrime c5_4 c5_3
def c6_5 : Cell 6 5 := addPrime c5_5 c5_4
def c6_6 : Cell 6 6 := addPrime (zeroCell 5 6 (by decide)) c5_5
def c7_1 : Cell 7 1 := addPrime c6_1 (unitCell 6)
def c7_2 : Cell 7 2 := addPrime c6_2 c6_1
def c7_3 : Cell 7 3 := addPrime c6_3 c6_2
def c7_4 : Cell 7 4 := addPrime c6_4 c6_3
def c7_5 : Cell 7 5 := addPrime c6_5 c6_4
def c7_6 : Cell 7 6 := addPrime c6_6 c6_5
def c7_7 : Cell 7 7 := addPrime (zeroCell 6 7 (by decide)) c6_6
def c8_1 : Cell 8 1 := addPrime c7_1 (unitCell 7)
def c8_2 : Cell 8 2 := addPrime c7_2 c7_1
def c8_3 : Cell 8 3 := addPrime c7_3 c7_2
def c8_4 : Cell 8 4 := addPrime c7_4 c7_3
def c8_5 : Cell 8 5 := addPrime c7_5 c7_4
def c8_6 : Cell 8 6 := addPrime c7_6 c7_5
def c8_7 : Cell 8 7 := addPrime c7_7 c7_6
def c9_1 : Cell 9 1 := addPrime c8_1 (unitCell 8)
def c9_2 : Cell 9 2 := addPrime c8_2 c8_1
def c9_3 : Cell 9 3 := addPrime c8_3 c8_2
def c9_4 : Cell 9 4 := addPrime c8_4 c8_3
def c9_5 : Cell 9 5 := addPrime c8_5 c8_4
def c9_6 : Cell 9 6 := addPrime c8_6 c8_5
def c9_7 : Cell 9 7 := addPrime c8_7 c8_6
def c10_1 : Cell 10 1 := addPrime c9_1 (unitCell 9)
def c10_2 : Cell 10 2 := addPrime c9_2 c9_1
def c10_3 : Cell 10 3 := addPrime c9_3 c9_2
def c10_4 : Cell 10 4 := addPrime c9_4 c9_3
def c10_5 : Cell 10 5 := addPrime c9_5 c9_4
def c10_6 : Cell 10 6 := addPrime c9_6 c9_5
def c10_7 : Cell 10 7 := addPrime c9_7 c9_6
def c11_1 : Cell 11 1 := addPrime c10_1 (unitCell 10)
def c11_2 : Cell 11 2 := addPrime c10_2 c10_1
def c11_3 : Cell 11 3 := addPrime c10_3 c10_2
def c11_4 : Cell 11 4 := addPrime c10_4 c10_3
def c11_5 : Cell 11 5 := addPrime c10_5 c10_4
def c11_6 : Cell 11 6 := addPrime c10_6 c10_5
def c11_7 : Cell 11 7 := addPrime c10_7 c10_6
def c12_1 : Cell 12 1 := addPrime c11_1 (unitCell 11)
def c12_2 : Cell 12 2 := addPrime c11_2 c11_1
def c12_3 : Cell 12 3 := addPrime c11_3 c11_2
def c12_4 : Cell 12 4 := addPrime c11_4 c11_3
def c12_5 : Cell 12 5 := addPrime c11_5 c11_4
def c12_6 : Cell 12 6 := addPrime c11_6 c11_5
def c12_7 : Cell 12 7 := addPrime c11_7 c11_6
def c13_1 : Cell 13 1 := addPrime c12_1 (unitCell 12)
def c13_2 : Cell 13 2 := addPrime c12_2 c12_1
def c13_3 : Cell 13 3 := addPrime c12_3 c12_2
def c13_4 : Cell 13 4 := addPrime c12_4 c12_3
def c13_5 : Cell 13 5 := addPrime c12_5 c12_4
def c13_6 : Cell 13 6 := addPrime c12_6 c12_5
def c13_7 : Cell 13 7 := addPrime c12_7 c12_6
def c14_1 : Cell 14 1 := addPrime c13_1 (unitCell 13)
def c14_2 : Cell 14 2 := addPrime c13_2 c13_1
def c14_3 : Cell 14 3 := addPrime c13_3 c13_2
def c14_4 : Cell 14 4 := addPrime c13_4 c13_3
def c14_5 : Cell 14 5 := addPrime c13_5 c13_4
def c14_6 : Cell 14 6 := addPrime c13_6 c13_5
def c14_7 : Cell 14 7 := addPrime c13_7 c13_6
def c15_1 : Cell 15 1 := addPrime c14_1 (unitCell 14)
def c15_2 : Cell 15 2 := addPrime c14_2 c14_1
def c15_3 : Cell 15 3 := addPrime c14_3 c14_2
def c15_4 : Cell 15 4 := addPrime c14_4 c14_3
def c15_5 : Cell 15 5 := addPrime c14_5 c14_4
def c15_6 : Cell 15 6 := addPrime c14_6 c14_5
def c15_7 : Cell 15 7 := addPrime c14_7 c14_6
def c16_1 : Cell 16 1 := addPrime c15_1 (unitCell 15)
def c16_2 : Cell 16 2 := addPrime c15_2 c15_1
def c16_3 : Cell 16 3 := addPrime c15_3 c15_2
def c16_4 : Cell 16 4 := addPrime c15_4 c15_3
def c16_5 : Cell 16 5 := addPrime c15_5 c15_4
def c16_6 : Cell 16 6 := addPrime c15_6 c15_5
def c16_7 : Cell 16 7 := addPrime c15_7 c15_6
def c17_1 : Cell 17 1 := addPrime c16_1 (unitCell 16)
def c17_2 : Cell 17 2 := addPrime c16_2 c16_1
def c17_3 : Cell 17 3 := addPrime c16_3 c16_2
def c17_4 : Cell 17 4 := addPrime c16_4 c16_3
def c17_5 : Cell 17 5 := addPrime c16_5 c16_4
def c17_6 : Cell 17 6 := addPrime c16_6 c16_5
def c17_7 : Cell 17 7 := addPrime c16_7 c16_6
def c18_1 : Cell 18 1 := addPrime c17_1 (unitCell 17)
def c18_2 : Cell 18 2 := addPrime c17_2 c17_1
def c18_3 : Cell 18 3 := addPrime c17_3 c17_2
def c18_4 : Cell 18 4 := addPrime c17_4 c17_3
def c18_5 : Cell 18 5 := addPrime c17_5 c17_4
def c18_6 : Cell 18 6 := addPrime c17_6 c17_5
def c18_7 : Cell 18 7 := addPrime c17_7 c17_6
def c19_1 : Cell 19 1 := addPrime c18_1 (unitCell 18)
def c19_2 : Cell 19 2 := addPrime c18_2 c18_1
def c19_3 : Cell 19 3 := addPrime c18_3 c18_2
def c19_4 : Cell 19 4 := addPrime c18_4 c18_3
def c19_5 : Cell 19 5 := addPrime c18_5 c18_4
def c19_6 : Cell 19 6 := addPrime c18_6 c18_5
def c19_7 : Cell 19 7 := addPrime c18_7 c18_6
def c20_1 : Cell 20 1 := addPrime c19_1 (unitCell 19)
def c20_2 : Cell 20 2 := addPrime c19_2 c19_1
def c20_3 : Cell 20 3 := addPrime c19_3 c19_2
def c20_4 : Cell 20 4 := addPrime c19_4 c19_3
def c20_5 : Cell 20 5 := addPrime c19_5 c19_4
def c20_6 : Cell 20 6 := addPrime c19_6 c19_5
def c20_7 : Cell 20 7 := addPrime c19_7 c19_6
def c21_1 : Cell 21 1 := addPrime c20_1 (unitCell 20)
def c21_2 : Cell 21 2 := addPrime c20_2 c20_1
def c21_3 : Cell 21 3 := addPrime c20_3 c20_2
def c21_4 : Cell 21 4 := addPrime c20_4 c20_3
def c21_5 : Cell 21 5 := addPrime c20_5 c20_4
def c21_6 : Cell 21 6 := addPrime c20_6 c20_5
def c21_7 : Cell 21 7 := addPrime c20_7 c20_6
def c22_1 : Cell 22 1 := addPrime c21_1 (unitCell 21)
def c22_2 : Cell 22 2 := addPrime c21_2 c21_1
def c22_3 : Cell 22 3 := addPrime c21_3 c21_2
def c22_4 : Cell 22 4 := addPrime c21_4 c21_3
def c22_5 : Cell 22 5 := addPrime c21_5 c21_4
def c22_6 : Cell 22 6 := addPrime c21_6 c21_5
def c22_7 : Cell 22 7 := addPrime c21_7 c21_6
def c23_1 : Cell 23 1 := addPrime c22_1 (unitCell 22)
def c23_2 : Cell 23 2 := addPrime c22_2 c22_1
def c23_3 : Cell 23 3 := addPrime c22_3 c22_2
def c23_4 : Cell 23 4 := addPrime c22_4 c22_3
def c23_5 : Cell 23 5 := addPrime c22_5 c22_4
def c23_6 : Cell 23 6 := addPrime c22_6 c22_5
def c23_7 : Cell 23 7 := addPrime c22_7 c22_6
def c24_1 : Cell 24 1 := addPrime c23_1 (unitCell 23)
def c24_2 : Cell 24 2 := addPrime c23_2 c23_1
def c24_3 : Cell 24 3 := addPrime c23_3 c23_2
def c24_4 : Cell 24 4 := addPrime c23_4 c23_3
def c24_5 : Cell 24 5 := addPrime c23_5 c23_4
def c24_6 : Cell 24 6 := addPrime c23_6 c23_5
def c24_7 : Cell 24 7 := addPrime c23_7 c23_6
def c25_1 : Cell 25 1 := addPrime c24_1 (unitCell 24)
def c25_2 : Cell 25 2 := addPrime c24_2 c24_1
def c25_3 : Cell 25 3 := addPrime c24_3 c24_2
def c25_4 : Cell 25 4 := addPrime c24_4 c24_3
def c25_5 : Cell 25 5 := addPrime c24_5 c24_4
def c25_6 : Cell 25 6 := addPrime c24_6 c24_5
def c25_7 : Cell 25 7 := addPrime c24_7 c24_6
def c26_1 : Cell 26 1 := addPrime c25_1 (unitCell 25)
def c26_2 : Cell 26 2 := addPrime c25_2 c25_1
def c26_3 : Cell 26 3 := addPrime c25_3 c25_2
def c26_4 : Cell 26 4 := addPrime c25_4 c25_3
def c26_5 : Cell 26 5 := addPrime c25_5 c25_4
def c26_6 : Cell 26 6 := addPrime c25_6 c25_5
def c26_7 : Cell 26 7 := addPrime c25_7 c25_6
def c27_1 : Cell 27 1 := addPrime c26_1 (unitCell 26)
def c27_2 : Cell 27 2 := addPrime c26_2 c26_1
def c27_3 : Cell 27 3 := addPrime c26_3 c26_2
def c27_4 : Cell 27 4 := addPrime c26_4 c26_3
def c27_5 : Cell 27 5 := addPrime c26_5 c26_4
def c27_6 : Cell 27 6 := addPrime c26_6 c26_5
def c27_7 : Cell 27 7 := addPrime c26_7 c26_6
def c28_1 : Cell 28 1 := addPrime c27_1 (unitCell 27)
def c28_2 : Cell 28 2 := addPrime c27_2 c27_1
def c28_3 : Cell 28 3 := addPrime c27_3 c27_2
def c28_4 : Cell 28 4 := addPrime c27_4 c27_3
def c28_5 : Cell 28 5 := addPrime c27_5 c27_4
def c28_6 : Cell 28 6 := addPrime c27_6 c27_5
def c28_7 : Cell 28 7 := addPrime c27_7 c27_6
def c29_1 : Cell 29 1 := addPrime c28_1 (unitCell 28)
def c29_2 : Cell 29 2 := addPrime c28_2 c28_1
def c29_3 : Cell 29 3 := addPrime c28_3 c28_2
def c29_4 : Cell 29 4 := addPrime c28_4 c28_3
def c29_5 : Cell 29 5 := addPrime c28_5 c28_4
def c29_6 : Cell 29 6 := addPrime c28_6 c28_5
def c29_7 : Cell 29 7 := addPrime c28_7 c28_6
def c30_1 : Cell 30 1 := addPrime c29_1 (unitCell 29)
def c30_2 : Cell 30 2 := addPrime c29_2 c29_1
def c30_3 : Cell 30 3 := addPrime c29_3 c29_2
def c30_4 : Cell 30 4 := addPrime c29_4 c29_3
def c30_5 : Cell 30 5 := addPrime c29_5 c29_4
def c30_6 : Cell 30 6 := addPrime c29_6 c29_5
def c30_7 : Cell 30 7 := addPrime c29_7 c29_6
def c31_1 : Cell 31 1 := addPrime c30_1 (unitCell 30)
def c31_2 : Cell 31 2 := addPrime c30_2 c30_1
def c31_3 : Cell 31 3 := addPrime c30_3 c30_2
def c31_4 : Cell 31 4 := addPrime c30_4 c30_3
def c31_5 : Cell 31 5 := addPrime c30_5 c30_4
def c31_6 : Cell 31 6 := addPrime c30_6 c30_5
def c31_7 : Cell 31 7 := addPrime c30_7 c30_6
def snapshot32_1 : ℕ := eval% (propose 32 1 2053686)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c32_1 : Cell 32 1 := checkpoint (addPrime c31_1 (unitCell 31)) snapshot32_1 (by decide +kernel)
def snapshot32_2 : ℕ := eval% (propose 32 2 3609107)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c32_2 : Cell 32 2 := checkpoint (addPrime c31_2 c31_1) snapshot32_2 (by decide +kernel)
def snapshot32_3 : ℕ := eval% (propose 32 3 5076921)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c32_3 : Cell 32 3 := checkpoint (addPrime c31_3 c31_2) snapshot32_3 (by decide +kernel)
def snapshot32_4 : ℕ := eval% (propose 32 4 6304004)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c32_4 : Cell 32 4 := checkpoint (addPrime c31_4 c31_3) snapshot32_4 (by decide +kernel)
def snapshot32_5 : ℕ := eval% (propose 32 5 7387940)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c32_5 : Cell 32 5 := checkpoint (addPrime c31_5 c31_4) snapshot32_5 (by decide +kernel)
def snapshot32_6 : ℕ := eval% (propose 32 6 8067304)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c32_6 : Cell 32 6 := checkpoint (addPrime c31_6 c31_5) snapshot32_6 (by decide +kernel)
def snapshot32_7 : ℕ := eval% (propose 32 7 8655463)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c32_7 : Cell 32 7 := checkpoint (addPrime c31_7 c31_6) snapshot32_7 (by decide +kernel)
end
end SevenCount.Numerical

namespace SevenCount.Numerical
noncomputable section
def c33_1 : Cell 33 1 := addPrime c32_1 (unitCell 32)
def c33_2 : Cell 33 2 := addPrime c32_2 c32_1
def c33_3 : Cell 33 3 := addPrime c32_3 c32_2
def c33_4 : Cell 33 4 := addPrime c32_4 c32_3
def c33_5 : Cell 33 5 := addPrime c32_5 c32_4
def c33_6 : Cell 33 6 := addPrime c32_6 c32_5
def c33_7 : Cell 33 7 := addPrime c32_7 c32_6
def c34_1 : Cell 34 1 := addPrime c33_1 (unitCell 33)
def c34_2 : Cell 34 2 := addPrime c33_2 c33_1
def c34_3 : Cell 34 3 := addPrime c33_3 c33_2
def c34_4 : Cell 34 4 := addPrime c33_4 c33_3
def c34_5 : Cell 34 5 := addPrime c33_5 c33_4
def c34_6 : Cell 34 6 := addPrime c33_6 c33_5
def c34_7 : Cell 34 7 := addPrime c33_7 c33_6
def c35_1 : Cell 35 1 := addPrime c34_1 (unitCell 34)
def c35_2 : Cell 35 2 := addPrime c34_2 c34_1
def c35_3 : Cell 35 3 := addPrime c34_3 c34_2
def c35_4 : Cell 35 4 := addPrime c34_4 c34_3
def c35_5 : Cell 35 5 := addPrime c34_5 c34_4
def c35_6 : Cell 35 6 := addPrime c34_6 c34_5
def c35_7 : Cell 35 7 := addPrime c34_7 c34_6
def c36_1 : Cell 36 1 := addPrime c35_1 (unitCell 35)
def c36_2 : Cell 36 2 := addPrime c35_2 c35_1
def c36_3 : Cell 36 3 := addPrime c35_3 c35_2
def c36_4 : Cell 36 4 := addPrime c35_4 c35_3
def c36_5 : Cell 36 5 := addPrime c35_5 c35_4
def c36_6 : Cell 36 6 := addPrime c35_6 c35_5
def c36_7 : Cell 36 7 := addPrime c35_7 c35_6
def c37_1 : Cell 37 1 := addPrime c36_1 (unitCell 36)
def c37_2 : Cell 37 2 := addPrime c36_2 c36_1
def c37_3 : Cell 37 3 := addPrime c36_3 c36_2
def c37_4 : Cell 37 4 := addPrime c36_4 c36_3
def c37_5 : Cell 37 5 := addPrime c36_5 c36_4
def c37_6 : Cell 37 6 := addPrime c36_6 c36_5
def c37_7 : Cell 37 7 := addPrime c36_7 c36_6
def c38_1 : Cell 38 1 := addPrime c37_1 (unitCell 37)
def c38_2 : Cell 38 2 := addPrime c37_2 c37_1
def c38_3 : Cell 38 3 := addPrime c37_3 c37_2
def c38_4 : Cell 38 4 := addPrime c37_4 c37_3
def c38_5 : Cell 38 5 := addPrime c37_5 c37_4
def c38_6 : Cell 38 6 := addPrime c37_6 c37_5
def c38_7 : Cell 38 7 := addPrime c37_7 c37_6
def c39_1 : Cell 39 1 := addPrime c38_1 (unitCell 38)
def c39_2 : Cell 39 2 := addPrime c38_2 c38_1
def c39_3 : Cell 39 3 := addPrime c38_3 c38_2
def c39_4 : Cell 39 4 := addPrime c38_4 c38_3
def c39_5 : Cell 39 5 := addPrime c38_5 c38_4
def c39_6 : Cell 39 6 := addPrime c38_6 c38_5
def c39_7 : Cell 39 7 := addPrime c38_7 c38_6
def c40_1 : Cell 40 1 := addPrime c39_1 (unitCell 39)
def c40_2 : Cell 40 2 := addPrime c39_2 c39_1
def c40_3 : Cell 40 3 := addPrime c39_3 c39_2
def c40_4 : Cell 40 4 := addPrime c39_4 c39_3
def c40_5 : Cell 40 5 := addPrime c39_5 c39_4
def c40_6 : Cell 40 6 := addPrime c39_6 c39_5
def c40_7 : Cell 40 7 := addPrime c39_7 c39_6
def c41_1 : Cell 41 1 := addPrime c40_1 (unitCell 40)
def c41_2 : Cell 41 2 := addPrime c40_2 c40_1
def c41_3 : Cell 41 3 := addPrime c40_3 c40_2
def c41_4 : Cell 41 4 := addPrime c40_4 c40_3
def c41_5 : Cell 41 5 := addPrime c40_5 c40_4
def c41_6 : Cell 41 6 := addPrime c40_6 c40_5
def c41_7 : Cell 41 7 := addPrime c40_7 c40_6
def snapshot42_1 : ℕ := eval% (propose 42 1 6275578)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c42_1 : Cell 42 1 := checkpoint (addPrime c41_1 (unitCell 41)) snapshot42_1 (by decide +kernel)
def snapshot42_2 : ℕ := eval% (propose 42 2 12056778)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c42_2 : Cell 42 2 := checkpoint (addPrime c41_2 c41_1) snapshot42_2 (by decide +kernel)
def snapshot42_3 : ℕ := eval% (propose 42 3 17602042)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c42_3 : Cell 42 3 := checkpoint (addPrime c41_3 c41_2) snapshot42_3 (by decide +kernel)
def snapshot42_4 : ℕ := eval% (propose 42 4 22074055)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c42_4 : Cell 42 4 := checkpoint (addPrime c41_4 c41_3) snapshot42_4 (by decide +kernel)
def snapshot42_5 : ℕ := eval% (propose 42 5 26351662)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c42_5 : Cell 42 5 := checkpoint (addPrime c41_5 c41_4) snapshot42_5 (by decide +kernel)
def snapshot42_6 : ℕ := eval% (propose 42 6 30083933)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c42_6 : Cell 42 6 := checkpoint (addPrime c41_6 c41_5) snapshot42_6 (by decide +kernel)
def snapshot42_7 : ℕ := eval% (propose 42 7 33324751)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c42_7 : Cell 42 7 := checkpoint (addPrime c41_7 c41_6) snapshot42_7 (by decide +kernel)
end
end SevenCount.Numerical

namespace SevenCount.Numerical
noncomputable section
def c43_1 : Cell 43 1 := addPrime c42_1 (unitCell 42)
def c43_2 : Cell 43 2 := addPrime c42_2 c42_1
def c43_3 : Cell 43 3 := addPrime c42_3 c42_2
def c43_4 : Cell 43 4 := addPrime c42_4 c42_3
def c43_5 : Cell 43 5 := addPrime c42_5 c42_4
def c43_6 : Cell 43 6 := addPrime c42_6 c42_5
def c43_7 : Cell 43 7 := addPrime c42_7 c42_6
def c44_1 : Cell 44 1 := addPrime c43_1 (unitCell 43)
def c44_2 : Cell 44 2 := addPrime c43_2 c43_1
def c44_3 : Cell 44 3 := addPrime c43_3 c43_2
def c44_4 : Cell 44 4 := addPrime c43_4 c43_3
def c44_5 : Cell 44 5 := addPrime c43_5 c43_4
def c44_6 : Cell 44 6 := addPrime c43_6 c43_5
def c44_7 : Cell 44 7 := addPrime c43_7 c43_6
def c45_1 : Cell 45 1 := addPrime c44_1 (unitCell 44)
def c45_2 : Cell 45 2 := addPrime c44_2 c44_1
def c45_3 : Cell 45 3 := addPrime c44_3 c44_2
def c45_4 : Cell 45 4 := addPrime c44_4 c44_3
def c45_5 : Cell 45 5 := addPrime c44_5 c44_4
def c45_6 : Cell 45 6 := addPrime c44_6 c44_5
def c45_7 : Cell 45 7 := addPrime c44_7 c44_6
def c46_1 : Cell 46 1 := addPrime c45_1 (unitCell 45)
def c46_2 : Cell 46 2 := addPrime c45_2 c45_1
def c46_3 : Cell 46 3 := addPrime c45_3 c45_2
def c46_4 : Cell 46 4 := addPrime c45_4 c45_3
def c46_5 : Cell 46 5 := addPrime c45_5 c45_4
def c46_6 : Cell 46 6 := addPrime c45_6 c45_5
def c46_7 : Cell 46 7 := addPrime c45_7 c45_6
def c47_1 : Cell 47 1 := addPrime c46_1 (unitCell 46)
def c47_2 : Cell 47 2 := addPrime c46_2 c46_1
def c47_3 : Cell 47 3 := addPrime c46_3 c46_2
def c47_4 : Cell 47 4 := addPrime c46_4 c46_3
def c47_5 : Cell 47 5 := addPrime c46_5 c46_4
def c47_6 : Cell 47 6 := addPrime c46_6 c46_5
def c47_7 : Cell 47 7 := addPrime c46_7 c46_6
def c48_1 : Cell 48 1 := addPrime c47_1 (unitCell 47)
def c48_2 : Cell 48 2 := addPrime c47_2 c47_1
def c48_3 : Cell 48 3 := addPrime c47_3 c47_2
def c48_4 : Cell 48 4 := addPrime c47_4 c47_3
def c48_5 : Cell 48 5 := addPrime c47_5 c47_4
def c48_6 : Cell 48 6 := addPrime c47_6 c47_5
def c48_7 : Cell 48 7 := addPrime c47_7 c47_6
def c49_1 : Cell 49 1 := addPrime c48_1 (unitCell 48)
def c49_2 : Cell 49 2 := addPrime c48_2 c48_1
def c49_3 : Cell 49 3 := addPrime c48_3 c48_2
def c49_4 : Cell 49 4 := addPrime c48_4 c48_3
def c49_5 : Cell 49 5 := addPrime c48_5 c48_4
def c49_6 : Cell 49 6 := addPrime c48_6 c48_5
def c49_7 : Cell 49 7 := addPrime c48_7 c48_6
def snapshot50_1 : ℕ := eval% (propose 50 1 14055845)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c50_1 : Cell 50 1 := checkpoint (addPrime c49_1 (unitCell 49)) snapshot50_1 (by decide +kernel)
def snapshot50_2 : ℕ := eval% (propose 50 2 27650881)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c50_2 : Cell 50 2 := checkpoint (addPrime c49_2 c49_1) snapshot50_2 (by decide +kernel)
def snapshot50_3 : ℕ := eval% (propose 50 3 39931279)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c50_3 : Cell 50 3 := checkpoint (addPrime c49_3 c49_2) snapshot50_3 (by decide +kernel)
def snapshot50_4 : ℕ := eval% (propose 50 4 51389856)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c50_4 : Cell 50 4 := checkpoint (addPrime c49_4 c49_3) snapshot50_4 (by decide +kernel)
def snapshot50_5 : ℕ := eval% (propose 50 5 62453347)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c50_5 : Cell 50 5 := checkpoint (addPrime c49_5 c49_4) snapshot50_5 (by decide +kernel)
def snapshot50_6 : ℕ := eval% (propose 50 6 72757403)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c50_6 : Cell 50 6 := checkpoint (addPrime c49_6 c49_5) snapshot50_6 (by decide +kernel)
def snapshot50_7 : ℕ := eval% (propose 50 7 81016234)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c50_7 : Cell 50 7 := checkpoint (addPrime c49_7 c49_6) snapshot50_7 (by decide +kernel)
end
end SevenCount.Numerical

namespace SevenCount.Numerical
noncomputable section
def c51_1 : Cell 51 1 := addPrime c50_1 (unitCell 50)
def c51_2 : Cell 51 2 := addPrime c50_2 c50_1
def c51_3 : Cell 51 3 := addPrime c50_3 c50_2
def c51_4 : Cell 51 4 := addPrime c50_4 c50_3
def c51_5 : Cell 51 5 := addPrime c50_5 c50_4
def c51_6 : Cell 51 6 := addPrime c50_6 c50_5
def c51_7 : Cell 51 7 := addPrime c50_7 c50_6
def c52_1 : Cell 52 1 := addPrime c51_1 (unitCell 51)
def c52_2 : Cell 52 2 := addPrime c51_2 c51_1
def c52_3 : Cell 52 3 := addPrime c51_3 c51_2
def c52_4 : Cell 52 4 := addPrime c51_4 c51_3
def c52_5 : Cell 52 5 := addPrime c51_5 c51_4
def c52_6 : Cell 52 6 := addPrime c51_6 c51_5
def c52_7 : Cell 52 7 := addPrime c51_7 c51_6
def c53_1 : Cell 53 1 := addPrime c52_1 (unitCell 52)
def c53_2 : Cell 53 2 := addPrime c52_2 c52_1
def c53_3 : Cell 53 3 := addPrime c52_3 c52_2
def c53_4 : Cell 53 4 := addPrime c52_4 c52_3
def c53_5 : Cell 53 5 := addPrime c52_5 c52_4
def c53_6 : Cell 53 6 := addPrime c52_6 c52_5
def c53_7 : Cell 53 7 := addPrime c52_7 c52_6
def c54_1 : Cell 54 1 := addPrime c53_1 (unitCell 53)
def c54_2 : Cell 54 2 := addPrime c53_2 c53_1
def c54_3 : Cell 54 3 := addPrime c53_3 c53_2
def c54_4 : Cell 54 4 := addPrime c53_4 c53_3
def c54_5 : Cell 54 5 := addPrime c53_5 c53_4
def c54_6 : Cell 54 6 := addPrime c53_6 c53_5
def c54_7 : Cell 54 7 := addPrime c53_7 c53_6
def snapshot55_1 : ℕ := eval% (propose 55 1 22473253)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c55_1 : Cell 55 1 := checkpoint (addPrime c54_1 (unitCell 54)) snapshot55_1 (by decide +kernel)
def snapshot55_2 : ℕ := eval% (propose 55 2 44290396)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c55_2 : Cell 55 2 := checkpoint (addPrime c54_2 c54_1) snapshot55_2 (by decide +kernel)
def snapshot55_3 : ℕ := eval% (propose 55 3 64225190)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c55_3 : Cell 55 3 := checkpoint (addPrime c54_3 c54_2) snapshot55_3 (by decide +kernel)
def snapshot55_4 : ℕ := eval% (propose 55 4 82402150)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c55_4 : Cell 55 4 := checkpoint (addPrime c54_4 c54_3) snapshot55_4 (by decide +kernel)
def snapshot55_5 : ℕ := eval% (propose 55 5 98940175)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c55_5 : Cell 55 5 := checkpoint (addPrime c54_5 c54_4) snapshot55_5 (by decide +kernel)
def snapshot55_6 : ℕ := eval% (propose 55 6 112996019)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c55_6 : Cell 55 6 := checkpoint (addPrime c54_6 c54_5) snapshot55_6 (by decide +kernel)
def snapshot55_7 : ℕ := eval% (propose 55 7 126591055)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c55_7 : Cell 55 7 := checkpoint (addPrime c54_7 c54_6) snapshot55_7 (by decide +kernel)
end
end SevenCount.Numerical

namespace SevenCount.Numerical
noncomputable section
def c56_1 : Cell 56 1 := addPrime c55_1 (unitCell 55)
def c56_2 : Cell 56 2 := addPrime c55_2 c55_1
def c56_3 : Cell 56 3 := addPrime c55_3 c55_2
def c56_4 : Cell 56 4 := addPrime c55_4 c55_3
def c56_5 : Cell 56 5 := addPrime c55_5 c55_4
def c56_6 : Cell 56 6 := addPrime c55_6 c55_5
def c56_7 : Cell 56 7 := addPrime c55_7 c55_6
def c57_1 : Cell 57 1 := addPrime c56_1 (unitCell 56)
def c57_2 : Cell 57 2 := addPrime c56_2 c56_1
def c57_3 : Cell 57 3 := addPrime c56_3 c56_2
def c57_4 : Cell 57 4 := addPrime c56_4 c56_3
def c57_5 : Cell 57 5 := addPrime c56_5 c56_4
def c57_6 : Cell 57 6 := addPrime c56_6 c56_5
def c57_7 : Cell 57 7 := addPrime c56_7 c56_6
def c58_1 : Cell 58 1 := addPrime c57_1 (unitCell 57)
def c58_2 : Cell 58 2 := addPrime c57_2 c57_1
def c58_3 : Cell 58 3 := addPrime c57_3 c57_2
def c58_4 : Cell 58 4 := addPrime c57_4 c57_3
def c58_5 : Cell 58 5 := addPrime c57_5 c57_4
def c58_6 : Cell 58 6 := addPrime c57_6 c57_5
def c58_7 : Cell 58 7 := addPrime c57_7 c57_6
def c59_1 : Cell 59 1 := addPrime c58_1 (unitCell 58)
def c59_2 : Cell 59 2 := addPrime c58_2 c58_1
def c59_3 : Cell 59 3 := addPrime c58_3 c58_2
def c59_4 : Cell 59 4 := addPrime c58_4 c58_3
def c59_5 : Cell 59 5 := addPrime c58_5 c58_4
def c59_6 : Cell 59 6 := addPrime c58_6 c58_5
def c59_7 : Cell 59 7 := addPrime c58_7 c58_6
def snapshot60_1 : ℕ := eval% (propose 60 1 37011976)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c60_1 : Cell 60 1 := checkpoint (addPrime c59_1 (unitCell 59)) snapshot60_1 (by decide +kernel)
def snapshot60_2 : ℕ := eval% (propose 60 2 67720521)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c60_2 : Cell 60 2 := checkpoint (addPrime c59_2 c59_1) snapshot60_2 (by decide +kernel)
def snapshot60_3 : ℕ := eval% (propose 60 3 94446554)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c60_3 : Cell 60 3 := checkpoint (addPrime c59_3 c59_2) snapshot60_3 (by decide +kernel)
def snapshot60_4 : ℕ := eval% (propose 60 4 120425052)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c60_4 : Cell 60 4 := checkpoint (addPrime c59_4 c59_3) snapshot60_4 (by decide +kernel)
def snapshot60_5 : ℕ := eval% (propose 60 5 144955633)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c60_5 : Cell 60 5 := checkpoint (addPrime c59_5 c59_4) snapshot60_5 (by decide +kernel)
def snapshot60_6 : ℕ := eval% (propose 60 6 167428885)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c60_6 : Cell 60 6 := checkpoint (addPrime c59_6 c59_5) snapshot60_6 (by decide +kernel)
def snapshot60_7 : ℕ := eval% (propose 60 7 189246028)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c60_7 : Cell 60 7 := checkpoint (addPrime c59_7 c59_6) snapshot60_7 (by decide +kernel)
end
end SevenCount.Numerical

namespace SevenCount.Numerical
noncomputable section
def c61_1 : Cell 61 1 := addPrime c60_1 (unitCell 60)
def c61_2 : Cell 61 2 := addPrime c60_2 c60_1
def c61_3 : Cell 61 3 := addPrime c60_3 c60_2
def c61_4 : Cell 61 4 := addPrime c60_4 c60_3
def c61_5 : Cell 61 5 := addPrime c60_5 c60_4
def c61_6 : Cell 61 6 := addPrime c60_6 c60_5
def c61_7 : Cell 61 7 := addPrime c60_7 c60_6
def c62_1 : Cell 62 1 := addPrime c61_1 (unitCell 61)
def c62_2 : Cell 62 2 := addPrime c61_2 c61_1
def c62_3 : Cell 62 3 := addPrime c61_3 c61_2
def c62_4 : Cell 62 4 := addPrime c61_4 c61_3
def c62_5 : Cell 62 5 := addPrime c61_5 c61_4
def c62_6 : Cell 62 6 := addPrime c61_6 c61_5
def c62_7 : Cell 62 7 := addPrime c61_7 c61_6
def c63_1 : Cell 63 1 := addPrime c62_1 (unitCell 62)
def c63_2 : Cell 63 2 := addPrime c62_2 c62_1
def c63_3 : Cell 63 3 := addPrime c62_3 c62_2
def c63_4 : Cell 63 4 := addPrime c62_4 c62_3
def c63_5 : Cell 63 5 := addPrime c62_5 c62_4
def c63_6 : Cell 63 6 := addPrime c62_6 c62_5
def c63_7 : Cell 63 7 := addPrime c62_7 c62_6
def snapshot64_1 : ℕ := eval% (propose 64 1 50015054)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c64_1 : Cell 64 1 := checkpoint (addPrime c63_1 (unitCell 63)) snapshot64_1 (by decide +kernel)
def snapshot64_2 : ℕ := eval% (propose 64 2 92090217)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c64_2 : Cell 64 2 := checkpoint (addPrime c63_2 c63_1) snapshot64_2 (by decide +kernel)
def snapshot64_3 : ℕ := eval% (propose 64 3 132081571)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c64_3 : Cell 64 3 := checkpoint (addPrime c63_3 c63_2) snapshot64_3 (by decide +kernel)
def snapshot64_4 : ℕ := eval% (propose 64 4 171060537)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c64_4 : Cell 64 4 := checkpoint (addPrime c63_4 c63_3) snapshot64_4 (by decide +kernel)
def snapshot64_5 : ℕ := eval% (propose 64 5 208072512)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c64_5 : Cell 64 5 := checkpoint (addPrime c63_5 c63_4) snapshot64_5 (by decide +kernel)
def snapshot64_6 : ℕ := eval% (propose 64 6 238781057)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c64_6 : Cell 64 6 := checkpoint (addPrime c63_6 c63_5) snapshot64_6 (by decide +kernel)
def snapshot64_7 : ℕ := eval% (propose 64 7 265507090)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c64_7 : Cell 64 7 := checkpoint (addPrime c63_7 c63_6) snapshot64_7 (by decide +kernel)
end
end SevenCount.Numerical

namespace SevenCount.Numerical
noncomputable section
def c65_1 : Cell 65 1 := addPrime c64_1 (unitCell 64)
def c65_2 : Cell 65 2 := addPrime c64_2 c64_1
def c65_3 : Cell 65 3 := addPrime c64_3 c64_2
def c65_4 : Cell 65 4 := addPrime c64_4 c64_3
def c65_5 : Cell 65 5 := addPrime c64_5 c64_4
def c65_6 : Cell 65 6 := addPrime c64_6 c64_5
def c65_7 : Cell 65 7 := addPrime c64_7 c64_6
def c66_1 : Cell 66 1 := addPrime c65_1 (unitCell 65)
def c66_2 : Cell 66 2 := addPrime c65_2 c65_1
def c66_3 : Cell 66 3 := addPrime c65_3 c65_2
def c66_4 : Cell 66 4 := addPrime c65_4 c65_3
def c66_5 : Cell 66 5 := addPrime c65_5 c65_4
def c66_6 : Cell 66 6 := addPrime c65_6 c65_5
def c66_7 : Cell 66 7 := addPrime c65_7 c65_6
def snapshot67_1 : ℕ := eval% (propose 67 1 61814516)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c67_1 : Cell 67 1 := checkpoint (addPrime c66_1 (unitCell 66)) snapshot67_1 (by decide +kernel)
def snapshot67_2 : ℕ := eval% (propose 67 2 122224213)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c67_2 : Cell 67 2 := checkpoint (addPrime c66_2 c66_1) snapshot67_2 (by decide +kernel)
def snapshot67_3 : ℕ := eval% (propose 67 3 175965537)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c67_3 : Cell 67 3 := checkpoint (addPrime c66_3 c66_2) snapshot67_3 (by decide +kernel)
def snapshot67_4 : ℕ := eval% (propose 67 4 225980590)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c67_4 : Cell 67 4 := checkpoint (addPrime c66_4 c66_3) snapshot67_4 (by decide +kernel)
def snapshot67_5 : ℕ := eval% (propose 67 5 268055753)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c67_5 : Cell 67 5 := checkpoint (addPrime c66_5 c66_4) snapshot67_5 (by decide +kernel)
def snapshot67_6 : ℕ := eval% (propose 67 6 308047107)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c67_6 : Cell 67 6 := checkpoint (addPrime c66_6 c66_5) snapshot67_6 (by decide +kernel)
def snapshot67_7 : ℕ := eval% (propose 67 7 347026073)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c67_7 : Cell 67 7 := checkpoint (addPrime c66_7 c66_6) snapshot67_7 (by decide +kernel)
end
end SevenCount.Numerical

namespace SevenCount.Numerical
noncomputable section
def c68_1 : Cell 68 1 := addPrime c67_1 (unitCell 67)
def c68_2 : Cell 68 2 := addPrime c67_2 c67_1
def c68_3 : Cell 68 3 := addPrime c67_3 c67_2
def c68_4 : Cell 68 4 := addPrime c67_4 c67_3
def c68_5 : Cell 68 5 := addPrime c67_5 c67_4
def c68_6 : Cell 68 6 := addPrime c67_6 c67_5
def c68_7 : Cell 68 7 := addPrime c67_7 c67_6
def c69_1 : Cell 69 1 := addPrime c68_1 (unitCell 68)
def c69_2 : Cell 69 2 := addPrime c68_2 c68_1
def c69_3 : Cell 69 3 := addPrime c68_3 c68_2
def c69_4 : Cell 69 4 := addPrime c68_4 c68_3
def c69_5 : Cell 69 5 := addPrime c68_5 c68_4
def c69_6 : Cell 69 6 := addPrime c68_6 c68_5
def c69_7 : Cell 69 7 := addPrime c68_7 c68_6
def snapshot70_1 : ℕ := eval% (propose 70 1 75588029)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c70_1 : Cell 70 1 := checkpoint (addPrime c69_1 (unitCell 69)) snapshot70_1 (by decide +kernel)
def snapshot70_2 : ℕ := eval% (propose 70 2 144797663)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c70_2 : Cell 70 2 := checkpoint (addPrime c69_2 c69_1) snapshot70_2 (by decide +kernel)
def snapshot70_3 : ℕ := eval% (propose 70 3 209495175)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c70_3 : Cell 70 3 := checkpoint (addPrime c69_3 c69_2) snapshot70_3 (by decide +kernel)
def snapshot70_4 : ℕ := eval% (propose 70 4 271309690)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c70_4 : Cell 70 4 := checkpoint (addPrime c69_4 c69_3) snapshot70_4 (by decide +kernel)
def snapshot70_5 : ℕ := eval% (propose 70 5 331719387)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c70_5 : Cell 70 5 := checkpoint (addPrime c69_5 c69_4) snapshot70_5 (by decide +kernel)
def snapshot70_6 : ℕ := eval% (propose 70 6 385460711)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c70_6 : Cell 70 6 := checkpoint (addPrime c69_6 c69_5) snapshot70_6 (by decide +kernel)
def snapshot70_7 : ℕ := eval% (propose 70 7 435475764)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def c70_7 : Cell 70 7 := checkpoint (addPrime c69_7 c69_6) snapshot70_7 (by decide +kernel)
end
end SevenCount.Numerical


namespace SevenCount
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

def borrow {n k : ℕ} (old : Cell n k) (cap : ℕ) (le : cap≤bound) : Limited n k cap :=
  ⟨old.bits,fun q h => old.exact q (lt_of_lt_of_le h le)⟩

def wideNext {n k a b : ℕ} (s : Limited n (k+1) a) (t : Limited n k b) (d c : ℕ)
    (weightOK : weight n=d) (skipOK : c≤a) (takeOK : c-d≤b) : Limited (n+1) (k+1) c :=
  ⟨if d<c then s.bits ||| (t.bits <<< d) else s.bits,by
    intro q hq
    rw [Finset.range_add_one,reach_step (by simp),weightOK]
    by_cases may : d<c
    · simp only [if_pos may,Nat.testBit_lor,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,s.exact q (by omega)]
      by_cases pos : d≤q
      · rw [t.exact _ (by omega)]
      · simp [pos]
    · simp [may,show ¬ d≤q by omega,s.exact q (by omega)]⟩

def narrow {n k c : ℕ} (old : Limited n k c) : Limited n k c :=
  ⟨old.bits &&& ((1 <<< c)-1),by
    intro q hq
    simp only [Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hq,
      decide_true,Bool.and_true]
    exact old.exact q hq⟩

end SevenCount

namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
noncomputable def l70_1 : Limited 70 1 153377620 := borrow Numerical.c70_1 153377620 (by decide)
noncomputable def l70_2 : Limited 70 2 261114960 := borrow Numerical.c70_2 261114960 (by decide)
noncomputable def l70_3 : Limited 70 3 364617447 := borrow Numerical.c70_3 364617447 (by decide)
noncomputable def l70_4 : Limited 70 4 460025968 := borrow Numerical.c70_4 460025968 (by decide)
noncomputable def l70_5 : Limited 70 5 549682896 := borrow Numerical.c70_5 549682896 (by decide)
noncomputable def l70_6 : Limited 70 6 635652633 := borrow Numerical.c70_6 635652633 (by decide)
noncomputable def l70_7 : Limited 70 7 716306294 := borrow Numerical.c70_7 716306294 (by decide)
theorem wt70 : weight 70=80653661 := by decide +kernel
noncomputable def l71_1 : Limited 71 1 117435727 := wideNext l70_1 (borrow (unitCell 70) 716306294 (by decide)) 80653661 117435727 wt70 (by decide) (by decide)
noncomputable def l71_2 : Limited 71 2 234031281 := wideNext l70_2 l70_1 80653661 234031281 wt70 (by decide) (by decide)
noncomputable def l71_3 : Limited 71 3 341768621 := wideNext l70_3 l70_2 80653661 341768621 wt70 (by decide) (by decide)
noncomputable def l71_4 : Limited 71 4 445271108 := wideNext l70_4 l70_3 80653661 445271108 wt70 (by decide) (by decide)
noncomputable def l71_5 : Limited 71 5 540679629 := wideNext l70_5 l70_4 80653661 540679629 wt70 (by decide) (by decide)
noncomputable def l71_6 : Limited 71 6 630336557 := wideNext l70_6 l70_5 80653661 630336557 wt70 (by decide) (by decide)
noncomputable def l71_7 : Limited 71 7 716306294 := wideNext l70_7 l70_6 80653661 716306294 wt70 (by decide) (by decide)
theorem wt71 : weight 71=85969737 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l72_1 : Limited 72 1 74981861 := limitedCheckpoint (narrow (wideNext l71_1 (borrow (unitCell 71) 716306294 (by decide)) 85969737 74981861 wt71 (by decide) (by decide))) v72_1 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v72_2 : ℕ := eval% (proposedLimit 72 2 166623399)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l72_2 : Limited 72 2 203405464 := limitedCheckpoint (wideNext l71_2 l71_1 85969737 203405464 wt71 (by decide) (by decide)) v72_2 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v72_3 : ℕ := eval% (proposedLimit 72 3 242211427)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l72_3 : Limited 72 3 320001018 := limitedCheckpoint (wideNext l71_3 l71_2 85969737 320001018 wt71 (by decide) (by decide)) v72_3 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v72_4 : ℕ := eval% (proposedLimit 72 4 311421061)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l72_4 : Limited 72 4 427738358 := limitedCheckpoint (wideNext l71_4 l71_3 85969737 427738358 wt71 (by decide) (by decide)) v72_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v72_5 : ℕ := eval% (proposedLimit 72 5 376118573)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l72_5 : Limited 72 5 531240845 := limitedCheckpoint (wideNext l71_5 l71_4 85969737 531240845 wt71 (by decide) (by decide)) v72_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v72_6 : ℕ := eval% (proposedLimit 72 6 437933088)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l72_6 : Limited 72 6 626649366 := limitedCheckpoint (wideNext l71_6 l71_5 85969737 626649366 wt71 (by decide) (by decide)) v72_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v72_7 : ℕ := eval% (proposedLimit 72 7 498342785)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l72_7 : Limited 72 7 716306294 := limitedCheckpoint (wideNext l71_7 l71_6 85969737 716306294 wt71 (by decide) (by decide)) v72_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt72 : weight 72=89656928 := by decide +kernel
noncomputable def l73_1 : Limited 73 1 33745572 := wideNext l72_1 (borrow (unitCell 72) 716306294 (by decide)) 89656928 33745572 wt72 (by decide) (by decide)
noncomputable def l73_2 : Limited 73 2 164638789 := wideNext l72_2 l72_1 89656928 164638789 wt72 (by decide) (by decide)
noncomputable def l73_3 : Limited 73 3 293062392 := wideNext l72_3 l72_2 89656928 293062392 wt72 (by decide) (by decide)
noncomputable def l73_4 : Limited 73 4 409657946 := wideNext l72_4 l72_3 89656928 409657946 wt72 (by decide) (by decide)
noncomputable def l73_5 : Limited 73 5 517395286 := wideNext l72_5 l72_4 89656928 517395286 wt72 (by decide) (by decide)
noncomputable def l73_6 : Limited 73 6 620897773 := wideNext l72_6 l72_5 89656928 620897773 wt72 (by decide) (by decide)
noncomputable def l73_7 : Limited 73 7 716306294 := wideNext l72_7 l72_6 89656928 716306294 wt72 (by decide) (by decide)
theorem wt73 : weight 73=95408521 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l74_2 : Limited 74 2 129154093 := limitedCheckpoint (narrow (wideNext l73_2 l73_1 95408521 129154093 wt73 (by decide) (by decide))) v74_2 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v74_3 : ℕ := eval% (proposedLimit 74 3 260047310)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l74_3 : Limited 74 3 260047310 := limitedCheckpoint (narrow (wideNext l73_3 l73_2 95408521 260047310 wt73 (by decide) (by decide))) v74_3 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v74_4 : ℕ := eval% (proposedLimit 74 4 351688848)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l74_4 : Limited 74 4 388470913 := limitedCheckpoint (wideNext l73_4 l73_3 95408521 388470913 wt73 (by decide) (by decide)) v74_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v74_5 : ℕ := eval% (proposedLimit 74 5 427276876)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l74_5 : Limited 74 5 505066467 := limitedCheckpoint (wideNext l73_5 l73_4 95408521 505066467 wt73 (by decide) (by decide)) v74_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v74_6 : ℕ := eval% (proposedLimit 74 6 496486510)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l74_6 : Limited 74 6 612803807 := limitedCheckpoint (wideNext l73_6 l73_5 95408521 612803807 wt73 (by decide) (by decide)) v74_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v74_7 : ℕ := eval% (proposedLimit 74 7 561184022)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l74_7 : Limited 74 7 716306294 := limitedCheckpoint (wideNext l73_7 l73_6 95408521 716306294 wt73 (by decide) (by decide)) v74_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt74 : weight 74=103502487 := by decide +kernel
noncomputable def l75_2 : Limited 75 2 88876792 := wideNext l74_2 (blank 74 1) 103502487 88876792 wt74 (by decide) (by decide)
noncomputable def l75_3 : Limited 75 3 232656580 := wideNext l74_3 l74_2 103502487 232656580 wt74 (by decide) (by decide)
noncomputable def l75_4 : Limited 75 4 363549797 := wideNext l74_4 l74_3 103502487 363549797 wt74 (by decide) (by decide)
noncomputable def l75_5 : Limited 75 5 491973400 := wideNext l74_5 l74_4 103502487 491973400 wt74 (by decide) (by decide)
noncomputable def l75_6 : Limited 75 6 608568954 := wideNext l74_6 l74_5 103502487 608568954 wt74 (by decide) (by decide)
noncomputable def l75_7 : Limited 75 7 716306294 := wideNext l74_7 l74_6 103502487 716306294 wt74 (by decide) (by decide)
theorem wt75 : weight 75=107737340 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l76_2 : Limited 76 2 50146944 := limitedCheckpoint (narrow (wideNext l75_2 (blank 75 1) 107737340 50146944 wt75 (by decide) (by decide))) v76_2 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v76_3 : ℕ := eval% (proposedLimit 76 3 196614132)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l76_3 : Limited 76 3 196614132 := limitedCheckpoint (narrow (wideNext l75_3 l75_2 107737340 196614132 wt75 (by decide) (by decide))) v76_3 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v76_4 : ℕ := eval% (proposedLimit 76 4 340393920)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l76_4 : Limited 76 4 340393920 := limitedCheckpoint (narrow (wideNext l75_4 l75_3 107737340 340393920 wt75 (by decide) (by decide))) v76_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v76_5 : ℕ := eval% (proposedLimit 76 5 471287137)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l76_5 : Limited 76 5 471287137 := limitedCheckpoint (narrow (wideNext l75_5 l75_4 107737340 471287137 wt75 (by decide) (by decide))) v76_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v76_6 : ℕ := eval% (proposedLimit 76 6 562928675)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l76_6 : Limited 76 6 599710740 := limitedCheckpoint (wideNext l75_6 l75_5 107737340 599710740 wt75 (by decide) (by decide)) v76_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v76_7 : ℕ := eval% (proposedLimit 76 7 638516703)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l76_7 : Limited 76 7 716306294 := limitedCheckpoint (wideNext l75_7 l75_6 107737340 716306294 wt75 (by decide) (by decide)) v76_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt76 : weight 76=116595554 := by decide +kernel
noncomputable def l77_2 : Limited 77 2 11986732 := wideNext l76_2 (blank 76 1) 116595554 11986732 wt76 (by decide) (by decide)
noncomputable def l77_3 : Limited 77 3 166742498 := wideNext l76_3 l76_2 116595554 166742498 wt76 (by decide) (by decide)
noncomputable def l77_4 : Limited 77 4 313209686 := wideNext l76_4 l76_3 116595554 313209686 wt76 (by decide) (by decide)
noncomputable def l77_5 : Limited 77 5 456989474 := wideNext l76_5 l76_4 116595554 456989474 wt76 (by decide) (by decide)
noncomputable def l77_6 : Limited 77 6 587882691 := wideNext l76_6 l76_5 116595554 587882691 wt76 (by decide) (by decide)
noncomputable def l77_7 : Limited 77 7 716306294 := wideNext l76_7 l76_6 116595554 716306294 wt76 (by decide) (by decide)
theorem wt77 : weight 77=128423603 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l78_3 : Limited 78 3 140410335 := limitedCheckpoint (narrow (wideNext l77_3 l77_2 128423603 140410335 wt77 (by decide) (by decide))) v78_3 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v78_4 : ℕ := eval% (proposedLimit 78 4 295166101)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l78_4 : Limited 78 4 295166101 := limitedCheckpoint (narrow (wideNext l77_4 l77_3 128423603 295166101 wt77 (by decide) (by decide))) v78_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v78_5 : ℕ := eval% (proposedLimit 78 5 441633289)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l78_5 : Limited 78 5 441633289 := limitedCheckpoint (narrow (wideNext l77_5 l77_4 128423603 441633289 wt77 (by decide) (by decide))) v78_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v78_6 : ℕ := eval% (proposedLimit 78 6 585413077)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l78_6 : Limited 78 6 585413077 := limitedCheckpoint (narrow (wideNext l77_6 l77_5 128423603 585413077 wt77 (by decide) (by decide))) v78_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v78_7 : ℕ := eval% (proposedLimit 78 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l78_7 : Limited 78 7 716306294 := limitedCheckpoint (narrow (wideNext l77_7 l77_6 128423603 716306294 wt77 (by decide) (by decide))) v78_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt78 : weight 78=130893217 := by decide +kernel
noncomputable def l79_3 : Limited 79 3 110829927 := wideNext l78_3 (blank 78 2) 130893217 110829927 wt78 (by decide) (by decide)
noncomputable def l79_4 : Limited 79 4 271303552 := wideNext l78_4 l78_3 130893217 271303552 wt78 (by decide) (by decide)
noncomputable def l79_5 : Limited 79 5 426059318 := wideNext l78_5 l78_4 130893217 426059318 wt78 (by decide) (by decide)
noncomputable def l79_6 : Limited 79 6 572526506 := wideNext l78_6 l78_5 130893217 572526506 wt78 (by decide) (by decide)
noncomputable def l79_7 : Limited 79 7 716306294 := wideNext l78_7 l78_6 130893217 716306294 wt78 (by decide) (by decide)
theorem wt79 : weight 79=143779788 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l80_3 : Limited 80 3 85264035 := limitedCheckpoint (narrow (wideNext l79_3 (blank 79 2) 143779788 85264035 wt79 (by decide) (by decide))) v80_3 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v80_4 : ℕ := eval% (proposedLimit 80 4 254609715)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l80_4 : Limited 80 4 254609715 := limitedCheckpoint (narrow (wideNext l79_4 l79_3 143779788 254609715 wt79 (by decide) (by decide))) v80_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v80_5 : ℕ := eval% (proposedLimit 80 5 415083340)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l80_5 : Limited 80 5 415083340 := limitedCheckpoint (narrow (wideNext l79_5 l79_4 143779788 415083340 wt79 (by decide) (by decide))) v80_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v80_6 : ℕ := eval% (proposedLimit 80 6 569839106)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l80_6 : Limited 80 6 569839106 := limitedCheckpoint (narrow (wideNext l79_6 l79_5 143779788 569839106 wt79 (by decide) (by decide))) v80_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v80_7 : ℕ := eval% (proposedLimit 80 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l80_7 : Limited 80 7 716306294 := limitedCheckpoint (narrow (wideNext l79_7 l79_6 143779788 716306294 wt79 (by decide) (by decide))) v80_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt80 : weight 80=146467188 := by decide +kernel
noncomputable def l81_3 : Limited 81 3 49989953 := wideNext l80_3 (blank 80 2) 146467188 49989953 wt80 (by decide) (by decide)
noncomputable def l81_4 : Limited 81 4 231731223 := wideNext l80_4 l80_3 146467188 231731223 wt80 (by decide) (by decide)
noncomputable def l81_5 : Limited 81 5 401076903 := wideNext l80_5 l80_4 146467188 401076903 wt80 (by decide) (by decide)
noncomputable def l81_6 : Limited 81 6 561550528 := wideNext l80_6 l80_5 146467188 561550528 wt80 (by decide) (by decide)
noncomputable def l81_7 : Limited 81 7 716306294 := wideNext l80_7 l80_6 146467188 716306294 wt80 (by decide) (by decide)
theorem wt81 : weight 81=154755766 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l82_3 : Limited 82 3 16557488 := limitedCheckpoint (narrow (wideNext l81_3 (blank 81 2) 154755766 16557488 wt81 (by decide) (by decide))) v82_3 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v82_4 : ℕ := eval% (proposedLimit 82 4 204745719)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l82_4 : Limited 82 4 204745719 := limitedCheckpoint (narrow (wideNext l81_4 l81_3 154755766 204745719 wt81 (by decide) (by decide))) v82_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v82_5 : ℕ := eval% (proposedLimit 82 5 386486989)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l82_5 : Limited 82 5 386486989 := limitedCheckpoint (narrow (wideNext l81_5 l81_4 154755766 386486989 wt81 (by decide) (by decide))) v82_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v82_6 : ℕ := eval% (proposedLimit 82 6 555832669)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l82_6 : Limited 82 6 555832669 := limitedCheckpoint (narrow (wideNext l81_6 l81_5 154755766 555832669 wt81 (by decide) (by decide))) v82_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v82_7 : ℕ := eval% (proposedLimit 82 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l82_7 : Limited 82 7 716306294 := limitedCheckpoint (narrow (wideNext l81_7 l81_6 154755766 716306294 wt81 (by decide) (by decide))) v82_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt82 : weight 82=160473625 := by decide +kernel
noncomputable def l83_4 : Limited 83 4 177031113 := wideNext l82_4 l82_3 160473625 177031113 wt82 (by decide) (by decide)
noncomputable def l83_5 : Limited 83 5 365219344 := wideNext l82_5 l82_4 160473625 365219344 wt82 (by decide) (by decide)
noncomputable def l83_6 : Limited 83 6 546960614 := wideNext l82_6 l82_5 160473625 546960614 wt82 (by decide) (by decide)
noncomputable def l83_7 : Limited 83 7 716306294 := wideNext l82_7 l82_6 160473625 716306294 wt82 (by decide) (by decide)
theorem wt83 : weight 83=169345680 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l84_4 : Limited 84 4 154901509 := limitedCheckpoint (narrow (wideNext l83_4 (blank 83 3) 169345680 154901509 wt83 (by decide) (by decide))) v84_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v84_5 : ℕ := eval% (proposedLimit 84 5 346376793)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l84_5 : Limited 84 5 346376793 := limitedCheckpoint (narrow (wideNext l83_5 l83_4 169345680 346376793 wt83 (by decide) (by decide))) v84_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v84_6 : ℕ := eval% (proposedLimit 84 6 534565024)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l84_6 : Limited 84 6 534565024 := limitedCheckpoint (narrow (wideNext l83_6 l83_5 169345680 534565024 wt83 (by decide) (by decide))) v84_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v84_7 : ℕ := eval% (proposedLimit 84 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l84_7 : Limited 84 7 716306294 := limitedCheckpoint (narrow (wideNext l83_7 l83_6 169345680 716306294 wt83 (by decide) (by decide))) v84_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt84 : weight 84=181741270 := by decide +kernel
noncomputable def l85_4 : Limited 85 4 138464396 := wideNext l84_4 (blank 84 3) 181741270 138464396 wt84 (by decide) (by decide)
noncomputable def l85_5 : Limited 85 5 336642779 := wideNext l84_5 l84_4 181741270 336642779 wt84 (by decide) (by decide)
noncomputable def l85_6 : Limited 85 6 528118063 := wideNext l84_6 l84_5 181741270 528118063 wt84 (by decide) (by decide)
noncomputable def l85_7 : Limited 85 7 716306294 := wideNext l84_7 l84_6 181741270 716306294 wt84 (by decide) (by decide)
theorem wt85 : weight 85=188188231 := by decide +kernel
noncomputable def l86_4 : Limited 86 4 107306075 := wideNext l85_4 (blank 85 3) 188188231 107306075 wt85 (by decide) (by decide)
noncomputable def l86_5 : Limited 86 5 326652627 := wideNext l85_5 l85_4 188188231 326652627 wt85 (by decide) (by decide)
noncomputable def l86_6 : Limited 86 6 524831010 := wideNext l85_6 l85_5 188188231 524831010 wt85 (by decide) (by decide)
noncomputable def l86_7 : Limited 86 7 716306294 := wideNext l85_7 l85_6 188188231 716306294 wt85 (by decide) (by decide)
theorem wt86 : weight 86=191475284 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l87_4 : Limited 87 4 64409965 := limitedCheckpoint (narrow (wideNext l86_4 (blank 86 3) 191475284 64409965 wt86 (by decide) (by decide))) v87_4 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v87_5 : ℕ := eval% (proposedLimit 87 5 298781359)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l87_5 : Limited 87 5 298781359 := limitedCheckpoint (narrow (wideNext l86_5 l86_4 191475284 298781359 wt86 (by decide) (by decide))) v87_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v87_6 : ℕ := eval% (proposedLimit 87 6 518127911)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l87_6 : Limited 87 6 518127911 := limitedCheckpoint (narrow (wideNext l86_6 l86_5 191475284 518127911 wt86 (by decide) (by decide))) v87_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v87_7 : ℕ := eval% (proposedLimit 87 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l87_7 : Limited 87 7 716306294 := limitedCheckpoint (narrow (wideNext l86_7 l86_6 191475284 716306294 wt86 (by decide) (by decide))) v87_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt87 : weight 87=198178383 := by decide +kernel
noncomputable def l88_4 : Limited 88 4 20421479 := wideNext l87_4 (blank 87 3) 198178383 20421479 wt87 (by decide) (by decide)
noncomputable def l88_5 : Limited 88 5 262588348 := wideNext l87_5 l87_4 198178383 262588348 wt87 (by decide) (by decide)
noncomputable def l88_6 : Limited 88 6 496959742 := wideNext l87_6 l87_5 198178383 496959742 wt87 (by decide) (by decide)
noncomputable def l88_7 : Limited 88 7 716306294 := wideNext l87_7 l87_6 198178383 716306294 wt87 (by decide) (by decide)
theorem wt88 : weight 88=219346552 := by decide +kernel
noncomputable def l89_5 : Limited 89 5 239768031 := wideNext l88_5 l88_4 219346552 239768031 wt88 (by decide) (by decide)
noncomputable def l89_6 : Limited 89 6 481934900 := wideNext l88_6 l88_5 219346552 481934900 wt88 (by decide) (by decide)
noncomputable def l89_7 : Limited 89 7 716306294 := wideNext l88_7 l88_6 219346552 716306294 wt88 (by decide) (by decide)
theorem wt89 : weight 89=234371394 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l90_5 : Limited 90 5 215799850 := limitedCheckpoint (narrow (wideNext l89_5 (blank 89 4) 234371394 215799850 wt89 (by decide) (by decide))) v90_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v90_6 : ℕ := eval% (proposedLimit 90 6 474139425)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l90_6 : Limited 90 6 474139425 := limitedCheckpoint (narrow (wideNext l89_6 l89_5 234371394 474139425 wt89 (by decide) (by decide))) v90_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v90_7 : ℕ := eval% (proposedLimit 90 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l90_7 : Limited 90 7 716306294 := limitedCheckpoint (narrow (wideNext l89_7 l89_6 234371394 716306294 wt89 (by decide) (by decide))) v90_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt90 : weight 90=242166869 := by decide +kernel
noncomputable def l91_5 : Limited 91 5 191243577 := wideNext l90_5 (blank 90 4) 242166869 191243577 wt90 (by decide) (by decide)
noncomputable def l91_6 : Limited 91 6 457966719 := wideNext l90_6 l90_5 242166869 457966719 wt90 (by decide) (by decide)
noncomputable def l91_7 : Limited 91 7 716306294 := wideNext l90_7 l90_6 242166869 716306294 wt90 (by decide) (by decide)
theorem wt91 : weight 91=258339575 := by decide +kernel
noncomputable def l92_5 : Limited 92 5 169904133 := wideNext l91_5 (blank 91 4) 258339575 169904133 wt91 (by decide) (by decide)
noncomputable def l92_6 : Limited 92 6 449583152 := wideNext l91_6 l91_5 258339575 449583152 wt91 (by decide) (by decide)
noncomputable def l92_7 : Limited 92 7 716306294 := wideNext l91_7 l91_6 258339575 716306294 wt91 (by decide) (by decide)
theorem wt92 : weight 92=266723142 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l93_5 : Limited 93 5 129626373 := limitedCheckpoint (narrow (wideNext l92_5 (blank 92 4) 266723142 129626373 wt92 (by decide) (by decide))) v93_5 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v93_6 : ℕ := eval% (proposedLimit 93 6 436627275)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l93_6 : Limited 93 6 436627275 := limitedCheckpoint (narrow (wideNext l92_6 l92_5 266723142 436627275 wt92 (by decide) (by decide))) v93_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v93_7 : ℕ := eval% (proposedLimit 93 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l93_7 : Limited 93 7 716306294 := limitedCheckpoint (narrow (wideNext l92_7 l92_6 266723142 716306294 wt92 (by decide) (by decide))) v93_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt93 : weight 93=279679019 := by decide +kernel
noncomputable def l94_5 : Limited 94 5 97563251 := wideNext l93_5 (blank 93 4) 279679019 97563251 wt93 (by decide) (by decide)
noncomputable def l94_6 : Limited 94 6 409305392 := wideNext l93_6 l93_5 279679019 409305392 wt93 (by decide) (by decide)
noncomputable def l94_7 : Limited 94 7 716306294 := wideNext l93_7 l93_6 279679019 716306294 wt93 (by decide) (by decide)
theorem wt94 : weight 94=307000902 := by decide +kernel
noncomputable def l95_5 : Limited 95 5 47638454 := wideNext l94_5 (blank 94 4) 307000902 47638454 wt94 (by decide) (by decide)
noncomputable def l95_6 : Limited 95 6 404564153 := wideNext l94_6 l94_5 307000902 404564153 wt94 (by decide) (by decide)
noncomputable def l95_7 : Limited 95 7 716306294 := wideNext l94_7 l94_6 307000902 716306294 wt94 (by decide) (by decide)
theorem wt95 : weight 95=311742141 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l96_6 : Limited 96 6 359380595 := limitedCheckpoint (narrow (wideNext l95_6 l95_5 311742141 359380595 wt95 (by decide) (by decide))) v96_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v96_7 : ℕ := eval% (proposedLimit 96 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l96_7 : Limited 96 7 716306294 := limitedCheckpoint (narrow (wideNext l95_7 l95_6 311742141 716306294 wt95 (by decide) (by decide))) v96_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt96 : weight 96=356925699 := by decide +kernel
noncomputable def l97_6 : Limited 97 6 343281187 := wideNext l96_6 (blank 96 5) 356925699 343281187 wt96 (by decide) (by decide)
noncomputable def l97_7 : Limited 97 7 716306294 := wideNext l96_7 l96_6 356925699 716306294 wt96 (by decide) (by decide)
theorem wt97 : weight 97=373025107 := by decide +kernel
noncomputable def l98_6 : Limited 98 6 315246119 := wideNext l97_6 (blank 97 5) 373025107 315246119 wt97 (by decide) (by decide)
noncomputable def l98_7 : Limited 98 7 716306294 := wideNext l97_7 l97_6 373025107 716306294 wt97 (by decide) (by decide)
theorem wt98 : weight 98=401060175 := by decide +kernel
noncomputable def l99_6 : Limited 99 6 297684015 := wideNext l98_6 (blank 98 5) 401060175 297684015 wt98 (by decide) (by decide)
noncomputable def l99_7 : Limited 99 7 716306294 := wideNext l98_7 l98_6 401060175 716306294 wt98 (by decide) (by decide)
theorem wt99 : weight 99=418622279 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l100_6 : Limited 100 6 279551356 := limitedCheckpoint (narrow (wideNext l99_6 (blank 99 5) 418622279 279551356 wt99 (by decide) (by decide))) v100_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v100_7 : ℕ := eval% (proposedLimit 100 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l100_7 : Limited 100 7 716306294 := limitedCheckpoint (narrow (wideNext l99_7 l99_6 418622279 716306294 wt99 (by decide) (by decide))) v100_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt100 : weight 100=436754938 := by decide +kernel
noncomputable def l101_6 : Limited 101 6 273378237 := wideNext l100_6 (blank 100 5) 436754938 273378237 wt100 (by decide) (by decide)
noncomputable def l101_7 : Limited 101 7 716306294 := wideNext l100_7 l100_6 436754938 716306294 wt100 (by decide) (by decide)
theorem wt101 : weight 101=442928057 := by decide +kernel
noncomputable def l102_6 : Limited 102 6 254465798 := wideNext l101_6 (blank 101 5) 442928057 254465798 wt101 (by decide) (by decide)
noncomputable def l102_7 : Limited 102 7 716306294 := wideNext l101_7 l101_6 442928057 716306294 wt101 (by decide) (by decide)
theorem wt102 : weight 102=461840496 := by decide +kernel
noncomputable def l103_6 : Limited 103 6 221607145 := wideNext l102_6 (blank 102 5) 461840496 221607145 wt102 (by decide) (by decide)
noncomputable def l103_7 : Limited 103 7 716306294 := wideNext l102_7 l102_6 461840496 716306294 wt102 (by decide) (by decide)
theorem wt103 : weight 103=494699149 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l104_6 : Limited 104 6 201068714 := limitedCheckpoint (narrow (wideNext l103_6 (blank 103 5) 494699149 201068714 wt103 (by decide) (by decide))) v104_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v104_7 : ℕ := eval% (proposedLimit 104 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l104_7 : Limited 104 7 716306294 := limitedCheckpoint (narrow (wideNext l103_7 l103_6 494699149 716306294 wt103 (by decide) (by decide))) v104_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt104 : weight 104=515237580 := by decide +kernel
noncomputable def l105_6 : Limited 105 6 179897304 := wideNext l104_6 (blank 104 5) 515237580 179897304 wt104 (by decide) (by decide)
noncomputable def l105_7 : Limited 105 7 716306294 := wideNext l104_7 l104_6 515237580 716306294 wt104 (by decide) (by decide)
theorem wt105 : weight 105=536408990 := by decide +kernel
noncomputable def l106_6 : Limited 106 6 172697284 := wideNext l105_6 (blank 105 5) 536408990 172697284 wt105 (by decide) (by decide)
noncomputable def l106_7 : Limited 106 7 716306294 := wideNext l105_7 l105_6 536408990 716306294 wt105 (by decide) (by decide)
theorem wt106 : weight 106=543609010 := by decide +kernel
noncomputable def l107_6 : Limited 107 6 150661854 := wideNext l106_6 (blank 106 5) 543609010 150661854 wt106 (by decide) (by decide)
noncomputable def l107_7 : Limited 107 7 716306294 := wideNext l106_7 l106_6 543609010 716306294 wt106 (by decide) (by decide)
theorem wt107 : weight 107=565644440 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l108_6 : Limited 108 6 127963205 := limitedCheckpoint (narrow (wideNext l107_6 (blank 107 5) 565644440 127963205 wt107 (by decide) (by decide))) v108_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v108_7 : ℕ := eval% (proposedLimit 108 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l108_7 : Limited 108 7 716306294 := limitedCheckpoint (narrow (wideNext l107_7 l107_6 565644440 716306294 wt107 (by decide) (by decide))) v108_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt108 : weight 108=588343089 := by decide +kernel
noncomputable def l109_6 : Limited 109 6 112455816 := wideNext l108_6 (blank 108 5) 588343089 112455816 wt108 (by decide) (by decide)
noncomputable def l109_7 : Limited 109 7 716306294 := wideNext l108_7 l108_6 588343089 716306294 wt108 (by decide) (by decide)
theorem wt109 : weight 109=603850478 := by decide +kernel
noncomputable def l110_6 : Limited 110 6 104588161 := wideNext l109_6 (blank 109 5) 603850478 104588161 wt109 (by decide) (by decide)
noncomputable def l110_7 : Limited 110 7 716306294 := wideNext l109_7 l109_6 603850478 716306294 wt109 (by decide) (by decide)
theorem wt110 : weight 110=611718133 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l111_6 : Limited 111 6 55755536 := limitedCheckpoint (narrow (wideNext l110_6 (blank 110 5) 611718133 55755536 wt110 (by decide) (by decide))) v111_6 (by decide +kernel)
end SevenCount.Direct

namespace SevenCount.Direct
noncomputable def v111_7 : ℕ := eval% (proposedLimit 111 7 716306294)
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l111_7 : Limited 111 7 716306294 := limitedCheckpoint (narrow (wideNext l110_7 l110_6 611718133 716306294 wt110 (by decide) (by decide))) v111_7 (by decide +kernel)
end SevenCount.Direct



namespace SevenCount.Direct
open FourthQuotientCount.DAG.Audit.Data
noncomputable section
theorem wt111 : weight 111=660550758 := by decide +kernel
noncomputable def l112_6 : Limited 112 6 12876310 := wideNext l111_6 (blank 111 5) 660550758 12876310 wt111 (by decide) (by decide)
noncomputable def l112_7 : Limited 112 7 716306294 := wideNext l111_7 l111_6 660550758 716306294 wt111 (by decide) (by decide)
theorem wt112 : weight 112=703429984 := by decide +kernel
noncomputable def l113_6 : Limited 113 6 4055979 := wideNext l112_6 (blank 112 5) 703429984 4055979 wt112 (by decide) (by decide)
noncomputable def l113_7 : Limited 113 7 716306294 := wideNext l112_7 l112_6 703429984 716306294 wt112 (by decide) (by decide)
theorem wt113 : weight 113=712250315 := by decide +kernel
end
end SevenCount.Direct

namespace SevenCount.Direct
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def l114_7 : Limited 114 7 716306294 := limitedCheckpoint (narrow (wideNext l113_7 l113_6 712250315 716306294 wt113 (by decide) (by decide))) v114_7 (by decide +kernel)
end SevenCount.Direct




namespace SevenCount
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

private theorem lastWeights : (List.range 18).all (fun j => decide (bound ≤ weight (114+j)))=true :=
  by decide +kernel

theorem active_primes (k q : ℕ) (hq : q<bound) :
    FourthRep.Reach k q ↔ Reach weight (range 114) k q := by
  rw [Index88.index_iff]
  have lower (j : ℕ) (hj : j ≤ 18) : Reach weight (range (114+j)) k q ↔ Reach weight (range 114) k q := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have big := of_decide_eq_true (List.all_eq_true.mp lastWeights j (List.mem_range.mpr (by omega)))
      have low : ¬ weight (114+j) ≤ q := by omega
      have prior := ih (by omega)
      change Reach weight (range ((114+j)+1)) k q ↔ _
      cases k with
      | zero => rw [empty_card,empty_card]
      | succ k =>
        have changed : Reach weight (range ((114+j)+1)) (k+1) q ↔ Reach weight (range (114+j)) (k+1) q := by
          rw [Finset.range_add_one,reach_step (p:=114+j) (by simp)]
          simp [low]
        exact changed.trans prior
  exact lower 18 (by decide)

end SevenCount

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


namespace Prefix88

open Finset FourthWindow
open SevenCount.Tally (slice extend)
open scoped Classical

abbrev cut : ℕ := 716306294
abbrev width : ℕ := 1417710524
abbrev bitmap := SevenCount.Direct.v114_7

private theorem bitmap_exact (q : ℕ) (lo : q < cut) :
    bitmap.testBit q = true ↔ FourthRep.Reach 7 q :=
  (SevenCount.Direct.l114_7.exact q lo).trans (SevenCount.active_primes 7 q lo).symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lower_mass :
    (FourthRep.primes 353).card = 67 ∧
    (∑ p ∈ FourthRep.primes 353, FourthRep.weight p) = 731043172 := by decide +kernel

private theorem high_card (k q : ℕ) (enough : 67 ≤ k) (h : FourthRep.Reach k q) :
    731043172 ≤ q := by
  obtain ⟨s,sub,size,weight_sum⟩ := h
  have left (p : ℕ) (hp : p ∈ FourthRep.primes 353) :
      FourthRep.weight p ≤ FourthRep.weight 353 := by
    have small := mem_range.mp (mem_filter.mp hp).1
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 4)
  have right (p : ℕ) (hp : p ∈ s \ FourthRep.primes 353) :
      FourthRep.weight 353 ≤ FourthRep.weight p := by
    have mem := mem_sdiff.mp hp
    have props := (mem_filter.mp (sub mem.1)).2
    have ge : 353 ≤ p := by
      by_contra no
      exact mem.2 (mem_filter.mpr ⟨mem_range.mpr (by omega), props⟩)
    exact Nat.div_le_div_right (Nat.pow_le_pow_left ge 4)
  have size_le' : (FourthRep.primes 353).card ≤ s.card := by rw [lower_mass.1, size]; exact enough
  have bound := FourthRep.minimum_sum (FourthRep.primes 353) s
    FourthRep.weight (FourthRep.weight 353) left right size_le'
  rwa [lower_mass.2, weight_sum] at bound

private theorem of_seven (q : ℕ) (within : q < width) (h : FourthRep.Reach 7 q) :
    FourthRep.BRep (240*q+88) := by
  have small : 240*q+88 ≤ FourthRep.B := by omega
  exact (FourthRep.rep_iff small).mpr ⟨81, by decide, 7, by decide, q, by omega, by omega, h⟩

private theorem low_exact (q : ℕ) (lo : q < cut) :
    FourthRep.BRep (240*q+88) ↔ FourthRep.Reach 7 q := by
  constructor
  · intro rep
    have small : 240*q+88 ≤ FourthRep.B := by omega
    obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff small).mp rep
    simp only [FourthRep.offsets, mem_insert, mem_singleton] at he
    have alternatives : (k=7 ∧ t=q) ∨ (k=72 ∧ t=q) := by
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases alternatives with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact found
    · have beyond := high_card 72 q (by decide) found
      omega
  · exact of_seven q (by omega)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop0 : FourthWinFast.pop 16777216 (slice bitmap 0 16777216) = 2715315 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop1 : FourthWinFast.pop 16777216 (slice bitmap 16777216 16777216) = 209768 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop2 : FourthWinFast.pop 16777216 (slice bitmap 33554432 16777216) = 55304 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop3 : FourthWinFast.pop 16777216 (slice bitmap 50331648 16777216) = 28494 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop4 : FourthWinFast.pop 16777216 (slice bitmap 67108864 16777216) = 12534 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop5 : FourthWinFast.pop 16777216 (slice bitmap 83886080 16777216) = 5682 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop6 : FourthWinFast.pop 16777216 (slice bitmap 100663296 16777216) = 2739 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop7 : FourthWinFast.pop 16777216 (slice bitmap 117440512 16777216) = 1720 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop8 : FourthWinFast.pop 16777216 (slice bitmap 134217728 16777216) = 1163 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop9 : FourthWinFast.pop 16777216 (slice bitmap 150994944 16777216) = 608 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop10 : FourthWinFast.pop 16777216 (slice bitmap 167772160 16777216) = 285 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop11 : FourthWinFast.pop 16777216 (slice bitmap 184549376 16777216) = 173 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop12 : FourthWinFast.pop 16777216 (slice bitmap 201326592 16777216) = 100 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop13 : FourthWinFast.pop 16777216 (slice bitmap 218103808 16777216) = 89 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop14 : FourthWinFast.pop 16777216 (slice bitmap 234881024 16777216) = 44 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop15 : FourthWinFast.pop 16777216 (slice bitmap 251658240 16777216) = 41 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop16 : FourthWinFast.pop 16777216 (slice bitmap 268435456 16777216) = 19 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop17 : FourthWinFast.pop 16777216 (slice bitmap 285212672 16777216) = 25 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop18 : FourthWinFast.pop 16777216 (slice bitmap 301989888 16777216) = 6 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop19 : FourthWinFast.pop 16777216 (slice bitmap 318767104 16777216) = 13 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop20 : FourthWinFast.pop 16777216 (slice bitmap 335544320 16777216) = 12 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop21 : FourthWinFast.pop 16777216 (slice bitmap 352321536 16777216) = 10 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop22 : FourthWinFast.pop 16777216 (slice bitmap 369098752 16777216) = 11 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop23 : FourthWinFast.pop 16777216 (slice bitmap 385875968 16777216) = 5 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop24 : FourthWinFast.pop 16777216 (slice bitmap 402653184 16777216) = 4 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop25 : FourthWinFast.pop 16777216 (slice bitmap 419430400 16777216) = 5 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop26 : FourthWinFast.pop 16777216 (slice bitmap 436207616 16777216) = 5 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop27 : FourthWinFast.pop 16777216 (slice bitmap 452984832 16777216) = 3 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop28 : FourthWinFast.pop 16777216 (slice bitmap 469762048 16777216) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop29 : FourthWinFast.pop 16777216 (slice bitmap 486539264 16777216) = 2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop30 : FourthWinFast.pop 16777216 (slice bitmap 503316480 16777216) = 1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop31 : FourthWinFast.pop 16777216 (slice bitmap 520093696 16777216) = 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop32 : FourthWinFast.pop 16777216 (slice bitmap 536870912 16777216) = 2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop33 : FourthWinFast.pop 16777216 (slice bitmap 553648128 16777216) = 1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop34 : FourthWinFast.pop 16777216 (slice bitmap 570425344 16777216) = 1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop35 : FourthWinFast.pop 16777216 (slice bitmap 587202560 16777216) = 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop36 : FourthWinFast.pop 16777216 (slice bitmap 603979776 16777216) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop37 : FourthWinFast.pop 16777216 (slice bitmap 620756992 16777216) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop38 : FourthWinFast.pop 16777216 (slice bitmap 637534208 16777216) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop39 : FourthWinFast.pop 16777216 (slice bitmap 654311424 16777216) = 1 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop40 : FourthWinFast.pop 16777216 (slice bitmap 671088640 16777216) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop41 : FourthWinFast.pop 16777216 (slice bitmap 687865856 16777216) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pop42 : FourthWinFast.pop 11663222 (slice bitmap 704643072 11663222) = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem prefix_tally : missingSum bitmap 716306294 = 3034186 := by
  have h0 : missingSum bitmap 0=0 := by simp [missingSum]
  have h1 : missingSum bitmap 16777216 = 2715315 := @extend bitmap 0 16777216 0 2715315 h0 pop0 (by decide)
  have h2 : missingSum bitmap 33554432 = 2925083 := @extend bitmap 16777216 16777216 2715315 209768 h1 pop1 (by decide)
  have h3 : missingSum bitmap 50331648 = 2980387 := @extend bitmap 33554432 16777216 2925083 55304 h2 pop2 (by decide)
  have h4 : missingSum bitmap 67108864 = 3008881 := @extend bitmap 50331648 16777216 2980387 28494 h3 pop3 (by decide)
  have h5 : missingSum bitmap 83886080 = 3021415 := @extend bitmap 67108864 16777216 3008881 12534 h4 pop4 (by decide)
  have h6 : missingSum bitmap 100663296 = 3027097 := @extend bitmap 83886080 16777216 3021415 5682 h5 pop5 (by decide)
  have h7 : missingSum bitmap 117440512 = 3029836 := @extend bitmap 100663296 16777216 3027097 2739 h6 pop6 (by decide)
  have h8 : missingSum bitmap 134217728 = 3031556 := @extend bitmap 117440512 16777216 3029836 1720 h7 pop7 (by decide)
  have h9 : missingSum bitmap 150994944 = 3032719 := @extend bitmap 134217728 16777216 3031556 1163 h8 pop8 (by decide)
  have h10 : missingSum bitmap 167772160 = 3033327 := @extend bitmap 150994944 16777216 3032719 608 h9 pop9 (by decide)
  have h11 : missingSum bitmap 184549376 = 3033612 := @extend bitmap 167772160 16777216 3033327 285 h10 pop10 (by decide)
  have h12 : missingSum bitmap 201326592 = 3033785 := @extend bitmap 184549376 16777216 3033612 173 h11 pop11 (by decide)
  have h13 : missingSum bitmap 218103808 = 3033885 := @extend bitmap 201326592 16777216 3033785 100 h12 pop12 (by decide)
  have h14 : missingSum bitmap 234881024 = 3033974 := @extend bitmap 218103808 16777216 3033885 89 h13 pop13 (by decide)
  have h15 : missingSum bitmap 251658240 = 3034018 := @extend bitmap 234881024 16777216 3033974 44 h14 pop14 (by decide)
  have h16 : missingSum bitmap 268435456 = 3034059 := @extend bitmap 251658240 16777216 3034018 41 h15 pop15 (by decide)
  have h17 : missingSum bitmap 285212672 = 3034078 := @extend bitmap 268435456 16777216 3034059 19 h16 pop16 (by decide)
  have h18 : missingSum bitmap 301989888 = 3034103 := @extend bitmap 285212672 16777216 3034078 25 h17 pop17 (by decide)
  have h19 : missingSum bitmap 318767104 = 3034109 := @extend bitmap 301989888 16777216 3034103 6 h18 pop18 (by decide)
  have h20 : missingSum bitmap 335544320 = 3034122 := @extend bitmap 318767104 16777216 3034109 13 h19 pop19 (by decide)
  have h21 : missingSum bitmap 352321536 = 3034134 := @extend bitmap 335544320 16777216 3034122 12 h20 pop20 (by decide)
  have h22 : missingSum bitmap 369098752 = 3034144 := @extend bitmap 352321536 16777216 3034134 10 h21 pop21 (by decide)
  have h23 : missingSum bitmap 385875968 = 3034155 := @extend bitmap 369098752 16777216 3034144 11 h22 pop22 (by decide)
  have h24 : missingSum bitmap 402653184 = 3034160 := @extend bitmap 385875968 16777216 3034155 5 h23 pop23 (by decide)
  have h25 : missingSum bitmap 419430400 = 3034164 := @extend bitmap 402653184 16777216 3034160 4 h24 pop24 (by decide)
  have h26 : missingSum bitmap 436207616 = 3034169 := @extend bitmap 419430400 16777216 3034164 5 h25 pop25 (by decide)
  have h27 : missingSum bitmap 452984832 = 3034174 := @extend bitmap 436207616 16777216 3034169 5 h26 pop26 (by decide)
  have h28 : missingSum bitmap 469762048 = 3034177 := @extend bitmap 452984832 16777216 3034174 3 h27 pop27 (by decide)
  have h29 : missingSum bitmap 486539264 = 3034177 := @extend bitmap 469762048 16777216 3034177 0 h28 pop28 (by decide)
  have h30 : missingSum bitmap 503316480 = 3034179 := @extend bitmap 486539264 16777216 3034177 2 h29 pop29 (by decide)
  have h31 : missingSum bitmap 520093696 = 3034180 := @extend bitmap 503316480 16777216 3034179 1 h30 pop30 (by decide)
  have h32 : missingSum bitmap 536870912 = 3034180 := @extend bitmap 520093696 16777216 3034180 0 h31 pop31 (by decide)
  have h33 : missingSum bitmap 553648128 = 3034182 := @extend bitmap 536870912 16777216 3034180 2 h32 pop32 (by decide)
  have h34 : missingSum bitmap 570425344 = 3034183 := @extend bitmap 553648128 16777216 3034182 1 h33 pop33 (by decide)
  have h35 : missingSum bitmap 587202560 = 3034184 := @extend bitmap 570425344 16777216 3034183 1 h34 pop34 (by decide)
  have h36 : missingSum bitmap 603979776 = 3034184 := @extend bitmap 587202560 16777216 3034184 0 h35 pop35 (by decide)
  have h37 : missingSum bitmap 620756992 = 3034184 := @extend bitmap 603979776 16777216 3034184 0 h36 pop36 (by decide)
  have h38 : missingSum bitmap 637534208 = 3034184 := @extend bitmap 620756992 16777216 3034184 0 h37 pop37 (by decide)
  have h39 : missingSum bitmap 654311424 = 3034184 := @extend bitmap 637534208 16777216 3034184 0 h38 pop38 (by decide)
  have h40 : missingSum bitmap 671088640 = 3034185 := @extend bitmap 654311424 16777216 3034184 1 h39 pop39 (by decide)
  have h41 : missingSum bitmap 687865856 = 3034185 := @extend bitmap 671088640 16777216 3034185 0 h40 pop40 (by decide)
  have h42 : missingSum bitmap 704643072 = 3034185 := @extend bitmap 687865856 16777216 3034185 0 h41 pop41 (by decide)
  have h43 : missingSum bitmap 716306294 = 3034186 := @extend bitmap 704643072 11663222 3034185 1 h42 pop42 (by decide)
  exact h43

private theorem as_filter :
    ((range cut).filter (fun q => ¬ FourthRep.BRep (240*q+88))) =
    ((range cut).filter (fun q => bitmap.testBit q = false)) := by
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨inside, missing⟩
    exact ⟨inside, Bool.eq_false_iff.mpr
      (fun hit => missing ((low_exact q inside).mpr ((bitmap_exact q inside).mp hit)))⟩
  · rintro ⟨inside, gap⟩
    refine ⟨inside, ?_⟩
    intro rep
    have hit := (bitmap_exact q inside).mpr ((low_exact q inside).mp rep)
    simp [gap] at hit

end Prefix88

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  classical
  change ((Finset.range Prefix88.cut).filter (fun q => ¬ FourthRep.BRep (240*q+88))).card = 3034186
  rw [Prefix88.as_filter]
  simpa [FourthWindow.missingSum] using Prefix88.prefix_tally
