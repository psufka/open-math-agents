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

namespace FourthQuotientCount.DAG.Audit.Data.Central
abbrev wt := FourthQuotientCount.DAG.Audit.Data.weight
end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v1_1 := mixPlain 0 1 (wt 0)
theorem h1_1 : CellOK wt 1 1 v1_1 := cell_step_plain wt 0 0 0 1 (cell_empty wt 0 1) (cell_unit wt 0)
def v2_1 := mixPlain v1_1 1 (wt 1)
theorem h2_1 : CellOK wt 2 1 v2_1 := cell_step_plain wt 1 0 v1_1 1 h1_1 (cell_unit wt 1)
def v2_2 := mixPlain 0 v1_1 (wt 1)
theorem h2_2 : CellOK wt 2 2 v2_2 := cell_step_plain wt 1 1 0 v1_1 (cell_empty wt 1 2) h1_1
def v3_1 := mixPlain v2_1 1 (wt 2)
theorem h3_1 : CellOK wt 3 1 v3_1 := cell_step_plain wt 2 0 v2_1 1 h2_1 (cell_unit wt 2)
def v3_2 := mixPlain v2_2 v2_1 (wt 2)
theorem h3_2 : CellOK wt 3 2 v3_2 := cell_step_plain wt 2 1 v2_2 v2_1 h2_2 h2_1
def v3_3 := mixPlain 0 v2_2 (wt 2)
theorem h3_3 : CellOK wt 3 3 v3_3 := cell_step_plain wt 2 2 0 v2_2 (cell_empty wt 2 3) h2_2
def v4_1 := mixPlain v3_1 1 (wt 3)
theorem h4_1 : CellOK wt 4 1 v4_1 := cell_step_plain wt 3 0 v3_1 1 h3_1 (cell_unit wt 3)
def v4_2 := mixPlain v3_2 v3_1 (wt 3)
theorem h4_2 : CellOK wt 4 2 v4_2 := cell_step_plain wt 3 1 v3_2 v3_1 h3_2 h3_1
def v4_3 := mixPlain v3_3 v3_2 (wt 3)
theorem h4_3 : CellOK wt 4 3 v4_3 := cell_step_plain wt 3 2 v3_3 v3_2 h3_3 h3_2
def v4_4 := mixPlain 0 v3_3 (wt 3)
theorem h4_4 : CellOK wt 4 4 v4_4 := cell_step_plain wt 3 3 0 v3_3 (cell_empty wt 3 4) h3_3
def v5_1 := mixPlain v4_1 1 (wt 4)
theorem h5_1 : CellOK wt 5 1 v5_1 := cell_step_plain wt 4 0 v4_1 1 h4_1 (cell_unit wt 4)
def v5_2 := mixPlain v4_2 v4_1 (wt 4)
theorem h5_2 : CellOK wt 5 2 v5_2 := cell_step_plain wt 4 1 v4_2 v4_1 h4_2 h4_1
def v5_3 := mixPlain v4_3 v4_2 (wt 4)
theorem h5_3 : CellOK wt 5 3 v5_3 := cell_step_plain wt 4 2 v4_3 v4_2 h4_3 h4_2
def v5_4 := mixPlain v4_4 v4_3 (wt 4)
theorem h5_4 : CellOK wt 5 4 v5_4 := cell_step_plain wt 4 3 v4_4 v4_3 h4_4 h4_3
def v5_5 := mixPlain 0 v4_4 (wt 4)
theorem h5_5 : CellOK wt 5 5 v5_5 := cell_step_plain wt 4 4 0 v4_4 (cell_empty wt 4 5) h4_4
def v6_1 := mixPlain v5_1 1 (wt 5)
theorem h6_1 : CellOK wt 6 1 v6_1 := cell_step_plain wt 5 0 v5_1 1 h5_1 (cell_unit wt 5)
def v6_2 := mixPlain v5_2 v5_1 (wt 5)
theorem h6_2 : CellOK wt 6 2 v6_2 := cell_step_plain wt 5 1 v5_2 v5_1 h5_2 h5_1
def v6_3 := mixPlain v5_3 v5_2 (wt 5)
theorem h6_3 : CellOK wt 6 3 v6_3 := cell_step_plain wt 5 2 v5_3 v5_2 h5_3 h5_2
def v6_4 := mixPlain v5_4 v5_3 (wt 5)
theorem h6_4 : CellOK wt 6 4 v6_4 := cell_step_plain wt 5 3 v5_4 v5_3 h5_4 h5_3
def v6_5 := mixPlain v5_5 v5_4 (wt 5)
theorem h6_5 : CellOK wt 6 5 v6_5 := cell_step_plain wt 5 4 v5_5 v5_4 h5_5 h5_4
def v6_6 := mixPlain 0 v5_5 (wt 5)
theorem h6_6 : CellOK wt 6 6 v6_6 := cell_step_plain wt 5 5 0 v5_5 (cell_empty wt 5 6) h5_5
def v7_1 := mixPlain v6_1 1 (wt 6)
theorem h7_1 : CellOK wt 7 1 v7_1 := cell_step_plain wt 6 0 v6_1 1 h6_1 (cell_unit wt 6)
def v7_2 := mixPlain v6_2 v6_1 (wt 6)
theorem h7_2 : CellOK wt 7 2 v7_2 := cell_step_plain wt 6 1 v6_2 v6_1 h6_2 h6_1
def v7_3 := mixPlain v6_3 v6_2 (wt 6)
theorem h7_3 : CellOK wt 7 3 v7_3 := cell_step_plain wt 6 2 v6_3 v6_2 h6_3 h6_2
def v7_4 := mixPlain v6_4 v6_3 (wt 6)
theorem h7_4 : CellOK wt 7 4 v7_4 := cell_step_plain wt 6 3 v6_4 v6_3 h6_4 h6_3
def v7_5 := mixPlain v6_5 v6_4 (wt 6)
theorem h7_5 : CellOK wt 7 5 v7_5 := cell_step_plain wt 6 4 v6_5 v6_4 h6_5 h6_4
def v7_6 := mixPlain v6_6 v6_5 (wt 6)
theorem h7_6 : CellOK wt 7 6 v7_6 := cell_step_plain wt 6 5 v6_6 v6_5 h6_6 h6_5
def v7_7 := mixPlain 0 v6_6 (wt 6)
theorem h7_7 : CellOK wt 7 7 v7_7 := cell_step_plain wt 6 6 0 v6_6 (cell_empty wt 6 7) h6_6
def v8_1 := mixPlain v7_1 1 (wt 7)
theorem h8_1 : CellOK wt 8 1 v8_1 := cell_step_plain wt 7 0 v7_1 1 h7_1 (cell_unit wt 7)
def v8_2 := mixPlain v7_2 v7_1 (wt 7)
theorem h8_2 : CellOK wt 8 2 v8_2 := cell_step_plain wt 7 1 v7_2 v7_1 h7_2 h7_1
def v8_3 := mixPlain v7_3 v7_2 (wt 7)
theorem h8_3 : CellOK wt 8 3 v8_3 := cell_step_plain wt 7 2 v7_3 v7_2 h7_3 h7_2
def v8_4 := mixPlain v7_4 v7_3 (wt 7)
theorem h8_4 : CellOK wt 8 4 v8_4 := cell_step_plain wt 7 3 v7_4 v7_3 h7_4 h7_3
def v8_5 := mixPlain v7_5 v7_4 (wt 7)
theorem h8_5 : CellOK wt 8 5 v8_5 := cell_step_plain wt 7 4 v7_5 v7_4 h7_5 h7_4
def v8_6 := mixPlain v7_6 v7_5 (wt 7)
theorem h8_6 : CellOK wt 8 6 v8_6 := cell_step_plain wt 7 5 v7_6 v7_5 h7_6 h7_5
def v8_7 := mixPlain v7_7 v7_6 (wt 7)
theorem h8_7 : CellOK wt 8 7 v8_7 := cell_step_plain wt 7 6 v7_7 v7_6 h7_7 h7_6
def v8_8 := mixPlain 0 v7_7 (wt 7)
theorem h8_8 : CellOK wt 8 8 v8_8 := cell_step_plain wt 7 7 0 v7_7 (cell_empty wt 7 8) h7_7
def v9_1 := mixPlain v8_1 1 (wt 8)
theorem h9_1 : CellOK wt 9 1 v9_1 := cell_step_plain wt 8 0 v8_1 1 h8_1 (cell_unit wt 8)
def v9_2 := mixPlain v8_2 v8_1 (wt 8)
theorem h9_2 : CellOK wt 9 2 v9_2 := cell_step_plain wt 8 1 v8_2 v8_1 h8_2 h8_1
def v9_3 := mixPlain v8_3 v8_2 (wt 8)
theorem h9_3 : CellOK wt 9 3 v9_3 := cell_step_plain wt 8 2 v8_3 v8_2 h8_3 h8_2
def v9_4 := mixPlain v8_4 v8_3 (wt 8)
theorem h9_4 : CellOK wt 9 4 v9_4 := cell_step_plain wt 8 3 v8_4 v8_3 h8_4 h8_3
def v9_5 := mixPlain v8_5 v8_4 (wt 8)
theorem h9_5 : CellOK wt 9 5 v9_5 := cell_step_plain wt 8 4 v8_5 v8_4 h8_5 h8_4
def v9_6 := mixPlain v8_6 v8_5 (wt 8)
theorem h9_6 : CellOK wt 9 6 v9_6 := cell_step_plain wt 8 5 v8_6 v8_5 h8_6 h8_5
def v9_7 := mixPlain v8_7 v8_6 (wt 8)
theorem h9_7 : CellOK wt 9 7 v9_7 := cell_step_plain wt 8 6 v8_7 v8_6 h8_7 h8_6
def v9_8 := mixPlain v8_8 v8_7 (wt 8)
theorem h9_8 : CellOK wt 9 8 v9_8 := cell_step_plain wt 8 7 v8_8 v8_7 h8_8 h8_7
def v9_9 := mixPlain 0 v8_8 (wt 8)
theorem h9_9 : CellOK wt 9 9 v9_9 := cell_step_plain wt 8 8 0 v8_8 (cell_empty wt 8 9) h8_8
def v10_1 := mixPlain v9_1 1 (wt 9)
theorem h10_1 : CellOK wt 10 1 v10_1 := cell_step_plain wt 9 0 v9_1 1 h9_1 (cell_unit wt 9)
def v10_2 := mixPlain v9_2 v9_1 (wt 9)
theorem h10_2 : CellOK wt 10 2 v10_2 := cell_step_plain wt 9 1 v9_2 v9_1 h9_2 h9_1
def v10_3 := mixPlain v9_3 v9_2 (wt 9)
theorem h10_3 : CellOK wt 10 3 v10_3 := cell_step_plain wt 9 2 v9_3 v9_2 h9_3 h9_2
def v10_4 := mixPlain v9_4 v9_3 (wt 9)
theorem h10_4 : CellOK wt 10 4 v10_4 := cell_step_plain wt 9 3 v9_4 v9_3 h9_4 h9_3
def v10_5 := mixPlain v9_5 v9_4 (wt 9)
theorem h10_5 : CellOK wt 10 5 v10_5 := cell_step_plain wt 9 4 v9_5 v9_4 h9_5 h9_4
def v10_6 := mixPlain v9_6 v9_5 (wt 9)
theorem h10_6 : CellOK wt 10 6 v10_6 := cell_step_plain wt 9 5 v9_6 v9_5 h9_6 h9_5
def v10_7 := mixPlain v9_7 v9_6 (wt 9)
theorem h10_7 : CellOK wt 10 7 v10_7 := cell_step_plain wt 9 6 v9_7 v9_6 h9_7 h9_6
def v10_8 := mixPlain v9_8 v9_7 (wt 9)
theorem h10_8 : CellOK wt 10 8 v10_8 := cell_step_plain wt 9 7 v9_8 v9_7 h9_8 h9_7
def v10_9 := mixPlain v9_9 v9_8 (wt 9)
theorem h10_9 : CellOK wt 10 9 v10_9 := cell_step_plain wt 9 8 v9_9 v9_8 h9_9 h9_8
def v10_10 := mixPlain 0 v9_9 (wt 9)
theorem h10_10 : CellOK wt 10 10 v10_10 := cell_step_plain wt 9 9 0 v9_9 (cell_empty wt 9 10) h9_9
def v11_1 := mixPlain v10_1 1 (wt 10)
theorem h11_1 : CellOK wt 11 1 v11_1 := cell_step_plain wt 10 0 v10_1 1 h10_1 (cell_unit wt 10)
def v11_2 := mixPlain v10_2 v10_1 (wt 10)
theorem h11_2 : CellOK wt 11 2 v11_2 := cell_step_plain wt 10 1 v10_2 v10_1 h10_2 h10_1
def v11_3 := mixPlain v10_3 v10_2 (wt 10)
theorem h11_3 : CellOK wt 11 3 v11_3 := cell_step_plain wt 10 2 v10_3 v10_2 h10_3 h10_2
def v11_4 := mixPlain v10_4 v10_3 (wt 10)
theorem h11_4 : CellOK wt 11 4 v11_4 := cell_step_plain wt 10 3 v10_4 v10_3 h10_4 h10_3
def v11_5 := mixPlain v10_5 v10_4 (wt 10)
theorem h11_5 : CellOK wt 11 5 v11_5 := cell_step_plain wt 10 4 v10_5 v10_4 h10_5 h10_4
def v11_6 := mixPlain v10_6 v10_5 (wt 10)
theorem h11_6 : CellOK wt 11 6 v11_6 := cell_step_plain wt 10 5 v10_6 v10_5 h10_6 h10_5
def v11_7 := mixPlain v10_7 v10_6 (wt 10)
theorem h11_7 : CellOK wt 11 7 v11_7 := cell_step_plain wt 10 6 v10_7 v10_6 h10_7 h10_6
def v11_8 := mixPlain v10_8 v10_7 (wt 10)
theorem h11_8 : CellOK wt 11 8 v11_8 := cell_step_plain wt 10 7 v10_8 v10_7 h10_8 h10_7
def v11_9 := mixPlain v10_9 v10_8 (wt 10)
theorem h11_9 : CellOK wt 11 9 v11_9 := cell_step_plain wt 10 8 v10_9 v10_8 h10_9 h10_8
def v11_10 := mixPlain v10_10 v10_9 (wt 10)
theorem h11_10 : CellOK wt 11 10 v11_10 := cell_step_plain wt 10 9 v10_10 v10_9 h10_10 h10_9
def v11_11 := mixPlain 0 v10_10 (wt 10)
theorem h11_11 : CellOK wt 11 11 v11_11 := cell_step_plain wt 10 10 0 v10_10 (cell_empty wt 10 11) h10_10
def v12_1 := mixPlain v11_1 1 (wt 11)
theorem h12_1 : CellOK wt 12 1 v12_1 := cell_step_plain wt 11 0 v11_1 1 h11_1 (cell_unit wt 11)
def v12_2 := mixPlain v11_2 v11_1 (wt 11)
theorem h12_2 : CellOK wt 12 2 v12_2 := cell_step_plain wt 11 1 v11_2 v11_1 h11_2 h11_1
def v12_3 := mixPlain v11_3 v11_2 (wt 11)
theorem h12_3 : CellOK wt 12 3 v12_3 := cell_step_plain wt 11 2 v11_3 v11_2 h11_3 h11_2
def v12_4 := mixPlain v11_4 v11_3 (wt 11)
theorem h12_4 : CellOK wt 12 4 v12_4 := cell_step_plain wt 11 3 v11_4 v11_3 h11_4 h11_3
def v12_5 := mixPlain v11_5 v11_4 (wt 11)
theorem h12_5 : CellOK wt 12 5 v12_5 := cell_step_plain wt 11 4 v11_5 v11_4 h11_5 h11_4
def v12_6 := mixPlain v11_6 v11_5 (wt 11)
theorem h12_6 : CellOK wt 12 6 v12_6 := cell_step_plain wt 11 5 v11_6 v11_5 h11_6 h11_5
def v12_7 := mixPlain v11_7 v11_6 (wt 11)
theorem h12_7 : CellOK wt 12 7 v12_7 := cell_step_plain wt 11 6 v11_7 v11_6 h11_7 h11_6
def v12_8 := mixPlain v11_8 v11_7 (wt 11)
theorem h12_8 : CellOK wt 12 8 v12_8 := cell_step_plain wt 11 7 v11_8 v11_7 h11_8 h11_7
def v12_9 := mixPlain v11_9 v11_8 (wt 11)
theorem h12_9 : CellOK wt 12 9 v12_9 := cell_step_plain wt 11 8 v11_9 v11_8 h11_9 h11_8
def v12_10 := mixPlain v11_10 v11_9 (wt 11)
theorem h12_10 : CellOK wt 12 10 v12_10 := cell_step_plain wt 11 9 v11_10 v11_9 h11_10 h11_9
def v12_11 := mixPlain v11_11 v11_10 (wt 11)
theorem h12_11 : CellOK wt 12 11 v12_11 := cell_step_plain wt 11 10 v11_11 v11_10 h11_11 h11_10
def v12_12 := mixPlain 0 v11_11 (wt 11)
theorem h12_12 : CellOK wt 12 12 v12_12 := cell_step_plain wt 11 11 0 v11_11 (cell_empty wt 11 12) h11_11
def v13_1 := mixPlain v12_1 1 (wt 12)
theorem h13_1 : CellOK wt 13 1 v13_1 := cell_step_plain wt 12 0 v12_1 1 h12_1 (cell_unit wt 12)
def v13_2 := mixPlain v12_2 v12_1 (wt 12)
theorem h13_2 : CellOK wt 13 2 v13_2 := cell_step_plain wt 12 1 v12_2 v12_1 h12_2 h12_1
def v13_3 := mixPlain v12_3 v12_2 (wt 12)
theorem h13_3 : CellOK wt 13 3 v13_3 := cell_step_plain wt 12 2 v12_3 v12_2 h12_3 h12_2
def v13_4 := mixPlain v12_4 v12_3 (wt 12)
theorem h13_4 : CellOK wt 13 4 v13_4 := cell_step_plain wt 12 3 v12_4 v12_3 h12_4 h12_3
def v13_5 := mixPlain v12_5 v12_4 (wt 12)
theorem h13_5 : CellOK wt 13 5 v13_5 := cell_step_plain wt 12 4 v12_5 v12_4 h12_5 h12_4
def v13_6 := mixPlain v12_6 v12_5 (wt 12)
theorem h13_6 : CellOK wt 13 6 v13_6 := cell_step_plain wt 12 5 v12_6 v12_5 h12_6 h12_5
def v13_7 := mixPlain v12_7 v12_6 (wt 12)
theorem h13_7 : CellOK wt 13 7 v13_7 := cell_step_plain wt 12 6 v12_7 v12_6 h12_7 h12_6
def v13_8 := mixPlain v12_8 v12_7 (wt 12)
theorem h13_8 : CellOK wt 13 8 v13_8 := cell_step_plain wt 12 7 v12_8 v12_7 h12_8 h12_7
def v13_9 := mixPlain v12_9 v12_8 (wt 12)
theorem h13_9 : CellOK wt 13 9 v13_9 := cell_step_plain wt 12 8 v12_9 v12_8 h12_9 h12_8
def v13_10 := mixPlain v12_10 v12_9 (wt 12)
theorem h13_10 : CellOK wt 13 10 v13_10 := cell_step_plain wt 12 9 v12_10 v12_9 h12_10 h12_9
def v13_11 := mixPlain v12_11 v12_10 (wt 12)
theorem h13_11 : CellOK wt 13 11 v13_11 := cell_step_plain wt 12 10 v12_11 v12_10 h12_11 h12_10
def v13_12 := mixPlain v12_12 v12_11 (wt 12)
theorem h13_12 : CellOK wt 13 12 v13_12 := cell_step_plain wt 12 11 v12_12 v12_11 h12_12 h12_11
def v13_13 := mixPlain 0 v12_12 (wt 12)
theorem h13_13 : CellOK wt 13 13 v13_13 := cell_step_plain wt 12 12 0 v12_12 (cell_empty wt 12 13) h12_12
def v14_1 := mixPlain v13_1 1 (wt 13)
theorem h14_1 : CellOK wt 14 1 v14_1 := cell_step_plain wt 13 0 v13_1 1 h13_1 (cell_unit wt 13)
def v14_2 := mixPlain v13_2 v13_1 (wt 13)
theorem h14_2 : CellOK wt 14 2 v14_2 := cell_step_plain wt 13 1 v13_2 v13_1 h13_2 h13_1
def v14_3 := mixPlain v13_3 v13_2 (wt 13)
theorem h14_3 : CellOK wt 14 3 v14_3 := cell_step_plain wt 13 2 v13_3 v13_2 h13_3 h13_2
def v14_4 := mixPlain v13_4 v13_3 (wt 13)
theorem h14_4 : CellOK wt 14 4 v14_4 := cell_step_plain wt 13 3 v13_4 v13_3 h13_4 h13_3
def v14_5 := mixPlain v13_5 v13_4 (wt 13)
theorem h14_5 : CellOK wt 14 5 v14_5 := cell_step_plain wt 13 4 v13_5 v13_4 h13_5 h13_4
def v14_6 := mixPlain v13_6 v13_5 (wt 13)
theorem h14_6 : CellOK wt 14 6 v14_6 := cell_step_plain wt 13 5 v13_6 v13_5 h13_6 h13_5
def v14_7 := mixPlain v13_7 v13_6 (wt 13)
theorem h14_7 : CellOK wt 14 7 v14_7 := cell_step_plain wt 13 6 v13_7 v13_6 h13_7 h13_6
def v14_8 := mixPlain v13_8 v13_7 (wt 13)
theorem h14_8 : CellOK wt 14 8 v14_8 := cell_step_plain wt 13 7 v13_8 v13_7 h13_8 h13_7
def v14_9 := mixPlain v13_9 v13_8 (wt 13)
theorem h14_9 : CellOK wt 14 9 v14_9 := cell_step_plain wt 13 8 v13_9 v13_8 h13_9 h13_8
def v14_10 := mixPlain v13_10 v13_9 (wt 13)
theorem h14_10 : CellOK wt 14 10 v14_10 := cell_step_plain wt 13 9 v13_10 v13_9 h13_10 h13_9
def v14_11 := mixPlain v13_11 v13_10 (wt 13)
theorem h14_11 : CellOK wt 14 11 v14_11 := cell_step_plain wt 13 10 v13_11 v13_10 h13_11 h13_10
def v14_12 := mixPlain v13_12 v13_11 (wt 13)
theorem h14_12 : CellOK wt 14 12 v14_12 := cell_step_plain wt 13 11 v13_12 v13_11 h13_12 h13_11
def v14_13 := mixPlain v13_13 v13_12 (wt 13)
theorem h14_13 : CellOK wt 14 13 v14_13 := cell_step_plain wt 13 12 v13_13 v13_12 h13_13 h13_12
def v14_14 := mixPlain 0 v13_13 (wt 13)
theorem h14_14 : CellOK wt 14 14 v14_14 := cell_step_plain wt 13 13 0 v13_13 (cell_empty wt 13 14) h13_13
def v15_1 := mixPlain v14_1 1 (wt 14)
theorem h15_1 : CellOK wt 15 1 v15_1 := cell_step_plain wt 14 0 v14_1 1 h14_1 (cell_unit wt 14)
def v15_2 := mixPlain v14_2 v14_1 (wt 14)
theorem h15_2 : CellOK wt 15 2 v15_2 := cell_step_plain wt 14 1 v14_2 v14_1 h14_2 h14_1
def v15_3 := mixPlain v14_3 v14_2 (wt 14)
theorem h15_3 : CellOK wt 15 3 v15_3 := cell_step_plain wt 14 2 v14_3 v14_2 h14_3 h14_2
def v15_4 := mixPlain v14_4 v14_3 (wt 14)
theorem h15_4 : CellOK wt 15 4 v15_4 := cell_step_plain wt 14 3 v14_4 v14_3 h14_4 h14_3
def v15_5 := mixPlain v14_5 v14_4 (wt 14)
theorem h15_5 : CellOK wt 15 5 v15_5 := cell_step_plain wt 14 4 v14_5 v14_4 h14_5 h14_4
def v15_6 := mixPlain v14_6 v14_5 (wt 14)
theorem h15_6 : CellOK wt 15 6 v15_6 := cell_step_plain wt 14 5 v14_6 v14_5 h14_6 h14_5
def v15_7 := mixPlain v14_7 v14_6 (wt 14)
theorem h15_7 : CellOK wt 15 7 v15_7 := cell_step_plain wt 14 6 v14_7 v14_6 h14_7 h14_6
def v15_8 := mixPlain v14_8 v14_7 (wt 14)
theorem h15_8 : CellOK wt 15 8 v15_8 := cell_step_plain wt 14 7 v14_8 v14_7 h14_8 h14_7
def v15_9 := mixPlain v14_9 v14_8 (wt 14)
theorem h15_9 : CellOK wt 15 9 v15_9 := cell_step_plain wt 14 8 v14_9 v14_8 h14_9 h14_8
def v15_10 := mixPlain v14_10 v14_9 (wt 14)
theorem h15_10 : CellOK wt 15 10 v15_10 := cell_step_plain wt 14 9 v14_10 v14_9 h14_10 h14_9
def v15_11 := mixPlain v14_11 v14_10 (wt 14)
theorem h15_11 : CellOK wt 15 11 v15_11 := cell_step_plain wt 14 10 v14_11 v14_10 h14_11 h14_10
def v15_12 := mixPlain v14_12 v14_11 (wt 14)
theorem h15_12 : CellOK wt 15 12 v15_12 := cell_step_plain wt 14 11 v14_12 v14_11 h14_12 h14_11
def v15_13 := mixPlain v14_13 v14_12 (wt 14)
theorem h15_13 : CellOK wt 15 13 v15_13 := cell_step_plain wt 14 12 v14_13 v14_12 h14_13 h14_12
def v15_14 := mixPlain v14_14 v14_13 (wt 14)
theorem h15_14 : CellOK wt 15 14 v15_14 := cell_step_plain wt 14 13 v14_14 v14_13 h14_14 h14_13
def v15_15 := mixPlain 0 v14_14 (wt 14)
theorem h15_15 : CellOK wt 15 15 v15_15 := cell_step_plain wt 14 14 0 v14_14 (cell_empty wt 14 15) h14_14
def v16_1 := mixPlain v15_1 1 (wt 15)
theorem h16_1 : CellOK wt 16 1 v16_1 := cell_step_plain wt 15 0 v15_1 1 h15_1 (cell_unit wt 15)
def v16_2 := mixPlain v15_2 v15_1 (wt 15)
theorem h16_2 : CellOK wt 16 2 v16_2 := cell_step_plain wt 15 1 v15_2 v15_1 h15_2 h15_1
def v16_3 := mixPlain v15_3 v15_2 (wt 15)
theorem h16_3 : CellOK wt 16 3 v16_3 := cell_step_plain wt 15 2 v15_3 v15_2 h15_3 h15_2
def v16_4 := mixPlain v15_4 v15_3 (wt 15)
theorem h16_4 : CellOK wt 16 4 v16_4 := cell_step_plain wt 15 3 v15_4 v15_3 h15_4 h15_3
def v16_5 := mixPlain v15_5 v15_4 (wt 15)
theorem h16_5 : CellOK wt 16 5 v16_5 := cell_step_plain wt 15 4 v15_5 v15_4 h15_5 h15_4
def v16_6 := mixPlain v15_6 v15_5 (wt 15)
theorem h16_6 : CellOK wt 16 6 v16_6 := cell_step_plain wt 15 5 v15_6 v15_5 h15_6 h15_5
def v16_7 := mixPlain v15_7 v15_6 (wt 15)
theorem h16_7 : CellOK wt 16 7 v16_7 := cell_step_plain wt 15 6 v15_7 v15_6 h15_7 h15_6
def v16_8 := mixPlain v15_8 v15_7 (wt 15)
theorem h16_8 : CellOK wt 16 8 v16_8 := cell_step_plain wt 15 7 v15_8 v15_7 h15_8 h15_7
def v16_9 := mixPlain v15_9 v15_8 (wt 15)
theorem h16_9 : CellOK wt 16 9 v16_9 := cell_step_plain wt 15 8 v15_9 v15_8 h15_9 h15_8
def v16_10 := mixPlain v15_10 v15_9 (wt 15)
theorem h16_10 : CellOK wt 16 10 v16_10 := cell_step_plain wt 15 9 v15_10 v15_9 h15_10 h15_9
def v16_11 := mixPlain v15_11 v15_10 (wt 15)
theorem h16_11 : CellOK wt 16 11 v16_11 := cell_step_plain wt 15 10 v15_11 v15_10 h15_11 h15_10
def v16_12 := mixPlain v15_12 v15_11 (wt 15)
theorem h16_12 : CellOK wt 16 12 v16_12 := cell_step_plain wt 15 11 v15_12 v15_11 h15_12 h15_11
def v16_13 := mixPlain v15_13 v15_12 (wt 15)
theorem h16_13 : CellOK wt 16 13 v16_13 := cell_step_plain wt 15 12 v15_13 v15_12 h15_13 h15_12
def v16_14 := mixPlain v15_14 v15_13 (wt 15)
theorem h16_14 : CellOK wt 16 14 v16_14 := cell_step_plain wt 15 13 v15_14 v15_13 h15_14 h15_13
def v16_15 := mixPlain v15_15 v15_14 (wt 15)
theorem h16_15 : CellOK wt 16 15 v16_15 := cell_step_plain wt 15 14 v15_15 v15_14 h15_15 h15_14
def v17_1 := mixPlain v16_1 1 (wt 16)
theorem h17_1 : CellOK wt 17 1 v17_1 := cell_step_plain wt 16 0 v16_1 1 h16_1 (cell_unit wt 16)
def v17_2 := mixPlain v16_2 v16_1 (wt 16)
theorem h17_2 : CellOK wt 17 2 v17_2 := cell_step_plain wt 16 1 v16_2 v16_1 h16_2 h16_1
def v17_3 := mixPlain v16_3 v16_2 (wt 16)
theorem h17_3 : CellOK wt 17 3 v17_3 := cell_step_plain wt 16 2 v16_3 v16_2 h16_3 h16_2
def v17_4 := mixPlain v16_4 v16_3 (wt 16)
theorem h17_4 : CellOK wt 17 4 v17_4 := cell_step_plain wt 16 3 v16_4 v16_3 h16_4 h16_3
def v17_5 := mixPlain v16_5 v16_4 (wt 16)
theorem h17_5 : CellOK wt 17 5 v17_5 := cell_step_plain wt 16 4 v16_5 v16_4 h16_5 h16_4
def v17_6 := mixPlain v16_6 v16_5 (wt 16)
theorem h17_6 : CellOK wt 17 6 v17_6 := cell_step_plain wt 16 5 v16_6 v16_5 h16_6 h16_5
def v17_7 := mixPlain v16_7 v16_6 (wt 16)
theorem h17_7 : CellOK wt 17 7 v17_7 := cell_step_plain wt 16 6 v16_7 v16_6 h16_7 h16_6
def v17_8 := mixPlain v16_8 v16_7 (wt 16)
theorem h17_8 : CellOK wt 17 8 v17_8 := cell_step_plain wt 16 7 v16_8 v16_7 h16_8 h16_7
def v17_9 := mixPlain v16_9 v16_8 (wt 16)
theorem h17_9 : CellOK wt 17 9 v17_9 := cell_step_plain wt 16 8 v16_9 v16_8 h16_9 h16_8
def v17_10 := mixPlain v16_10 v16_9 (wt 16)
theorem h17_10 : CellOK wt 17 10 v17_10 := cell_step_plain wt 16 9 v16_10 v16_9 h16_10 h16_9
def v17_11 := mixPlain v16_11 v16_10 (wt 16)
theorem h17_11 : CellOK wt 17 11 v17_11 := cell_step_plain wt 16 10 v16_11 v16_10 h16_11 h16_10
def v17_12 := mixPlain v16_12 v16_11 (wt 16)
theorem h17_12 : CellOK wt 17 12 v17_12 := cell_step_plain wt 16 11 v16_12 v16_11 h16_12 h16_11
def v17_13 := mixPlain v16_13 v16_12 (wt 16)
theorem h17_13 : CellOK wt 17 13 v17_13 := cell_step_plain wt 16 12 v16_13 v16_12 h16_13 h16_12
def v17_14 := mixPlain v16_14 v16_13 (wt 16)
theorem h17_14 : CellOK wt 17 14 v17_14 := cell_step_plain wt 16 13 v16_14 v16_13 h16_14 h16_13
def v17_15 := mixPlain v16_15 v16_14 (wt 16)
theorem h17_15 : CellOK wt 17 15 v17_15 := cell_step_plain wt 16 14 v16_15 v16_14 h16_15 h16_14
def v18_1 := mixPlain v17_1 1 (wt 17)
theorem h18_1 : CellOK wt 18 1 v18_1 := cell_step_plain wt 17 0 v17_1 1 h17_1 (cell_unit wt 17)
def v18_2 := mixPlain v17_2 v17_1 (wt 17)
theorem h18_2 : CellOK wt 18 2 v18_2 := cell_step_plain wt 17 1 v17_2 v17_1 h17_2 h17_1
def v18_3 := mixPlain v17_3 v17_2 (wt 17)
theorem h18_3 : CellOK wt 18 3 v18_3 := cell_step_plain wt 17 2 v17_3 v17_2 h17_3 h17_2
def v18_4 := mixPlain v17_4 v17_3 (wt 17)
theorem h18_4 : CellOK wt 18 4 v18_4 := cell_step_plain wt 17 3 v17_4 v17_3 h17_4 h17_3
def v18_5 := mixPlain v17_5 v17_4 (wt 17)
theorem h18_5 : CellOK wt 18 5 v18_5 := cell_step_plain wt 17 4 v17_5 v17_4 h17_5 h17_4
def v18_6 := mixPlain v17_6 v17_5 (wt 17)
theorem h18_6 : CellOK wt 18 6 v18_6 := cell_step_plain wt 17 5 v17_6 v17_5 h17_6 h17_5
def v18_7 := mixPlain v17_7 v17_6 (wt 17)
theorem h18_7 : CellOK wt 18 7 v18_7 := cell_step_plain wt 17 6 v17_7 v17_6 h17_7 h17_6
def v18_8 := mixPlain v17_8 v17_7 (wt 17)
theorem h18_8 : CellOK wt 18 8 v18_8 := cell_step_plain wt 17 7 v17_8 v17_7 h17_8 h17_7
def v18_9 := mixPlain v17_9 v17_8 (wt 17)
theorem h18_9 : CellOK wt 18 9 v18_9 := cell_step_plain wt 17 8 v17_9 v17_8 h17_9 h17_8
def v18_10 := mixPlain v17_10 v17_9 (wt 17)
theorem h18_10 : CellOK wt 18 10 v18_10 := cell_step_plain wt 17 9 v17_10 v17_9 h17_10 h17_9
def v18_11 := mixPlain v17_11 v17_10 (wt 17)
theorem h18_11 : CellOK wt 18 11 v18_11 := cell_step_plain wt 17 10 v17_11 v17_10 h17_11 h17_10
def v18_12 := mixPlain v17_12 v17_11 (wt 17)
theorem h18_12 : CellOK wt 18 12 v18_12 := cell_step_plain wt 17 11 v17_12 v17_11 h17_12 h17_11
def v18_13 := mixPlain v17_13 v17_12 (wt 17)
theorem h18_13 : CellOK wt 18 13 v18_13 := cell_step_plain wt 17 12 v17_13 v17_12 h17_13 h17_12
def v18_14 := mixPlain v17_14 v17_13 (wt 17)
theorem h18_14 : CellOK wt 18 14 v18_14 := cell_step_plain wt 17 13 v17_14 v17_13 h17_14 h17_13
def v18_15 := mixPlain v17_15 v17_14 (wt 17)
theorem h18_15 : CellOK wt 18 15 v18_15 := cell_step_plain wt 17 14 v17_15 v17_14 h17_15 h17_14
def v19_1 := mixPlain v18_1 1 (wt 18)
theorem h19_1 : CellOK wt 19 1 v19_1 := cell_step_plain wt 18 0 v18_1 1 h18_1 (cell_unit wt 18)
def v19_2 := mixPlain v18_2 v18_1 (wt 18)
theorem h19_2 : CellOK wt 19 2 v19_2 := cell_step_plain wt 18 1 v18_2 v18_1 h18_2 h18_1
def v19_3 := mixPlain v18_3 v18_2 (wt 18)
theorem h19_3 : CellOK wt 19 3 v19_3 := cell_step_plain wt 18 2 v18_3 v18_2 h18_3 h18_2
def v19_4 := mixPlain v18_4 v18_3 (wt 18)
theorem h19_4 : CellOK wt 19 4 v19_4 := cell_step_plain wt 18 3 v18_4 v18_3 h18_4 h18_3
def v19_5 := mixPlain v18_5 v18_4 (wt 18)
theorem h19_5 : CellOK wt 19 5 v19_5 := cell_step_plain wt 18 4 v18_5 v18_4 h18_5 h18_4
def v19_6 := mixPlain v18_6 v18_5 (wt 18)
theorem h19_6 : CellOK wt 19 6 v19_6 := cell_step_plain wt 18 5 v18_6 v18_5 h18_6 h18_5
def v19_7 := mixPlain v18_7 v18_6 (wt 18)
theorem h19_7 : CellOK wt 19 7 v19_7 := cell_step_plain wt 18 6 v18_7 v18_6 h18_7 h18_6
def v19_8 := mixPlain v18_8 v18_7 (wt 18)
theorem h19_8 : CellOK wt 19 8 v19_8 := cell_step_plain wt 18 7 v18_8 v18_7 h18_8 h18_7
def v19_9 := mixPlain v18_9 v18_8 (wt 18)
theorem h19_9 : CellOK wt 19 9 v19_9 := cell_step_plain wt 18 8 v18_9 v18_8 h18_9 h18_8
def v19_10 := mixPlain v18_10 v18_9 (wt 18)
theorem h19_10 : CellOK wt 19 10 v19_10 := cell_step_plain wt 18 9 v18_10 v18_9 h18_10 h18_9
def v19_11 := mixPlain v18_11 v18_10 (wt 18)
theorem h19_11 : CellOK wt 19 11 v19_11 := cell_step_plain wt 18 10 v18_11 v18_10 h18_11 h18_10
def v19_12 := mixPlain v18_12 v18_11 (wt 18)
theorem h19_12 : CellOK wt 19 12 v19_12 := cell_step_plain wt 18 11 v18_12 v18_11 h18_12 h18_11
def v19_13 := mixPlain v18_13 v18_12 (wt 18)
theorem h19_13 : CellOK wt 19 13 v19_13 := cell_step_plain wt 18 12 v18_13 v18_12 h18_13 h18_12
def v19_14 := mixPlain v18_14 v18_13 (wt 18)
theorem h19_14 : CellOK wt 19 14 v19_14 := cell_step_plain wt 18 13 v18_14 v18_13 h18_14 h18_13
def v19_15 := mixPlain v18_15 v18_14 (wt 18)
theorem h19_15 : CellOK wt 19 15 v19_15 := cell_step_plain wt 18 14 v18_15 v18_14 h18_15 h18_14
def v20_1 := mixPlain v19_1 1 (wt 19)
theorem h20_1 : CellOK wt 20 1 v20_1 := cell_step_plain wt 19 0 v19_1 1 h19_1 (cell_unit wt 19)
def v20_2 := mixPlain v19_2 v19_1 (wt 19)
theorem h20_2 : CellOK wt 20 2 v20_2 := cell_step_plain wt 19 1 v19_2 v19_1 h19_2 h19_1
def v20_3 := mixPlain v19_3 v19_2 (wt 19)
theorem h20_3 : CellOK wt 20 3 v20_3 := cell_step_plain wt 19 2 v19_3 v19_2 h19_3 h19_2
def v20_4 := mixPlain v19_4 v19_3 (wt 19)
theorem h20_4 : CellOK wt 20 4 v20_4 := cell_step_plain wt 19 3 v19_4 v19_3 h19_4 h19_3
def v20_5 := mixPlain v19_5 v19_4 (wt 19)
theorem h20_5 : CellOK wt 20 5 v20_5 := cell_step_plain wt 19 4 v19_5 v19_4 h19_5 h19_4
def v20_6 := mixPlain v19_6 v19_5 (wt 19)
theorem h20_6 : CellOK wt 20 6 v20_6 := cell_step_plain wt 19 5 v19_6 v19_5 h19_6 h19_5
def v20_7 := mixPlain v19_7 v19_6 (wt 19)
theorem h20_7 : CellOK wt 20 7 v20_7 := cell_step_plain wt 19 6 v19_7 v19_6 h19_7 h19_6
def v20_8 := mixPlain v19_8 v19_7 (wt 19)
theorem h20_8 : CellOK wt 20 8 v20_8 := cell_step_plain wt 19 7 v19_8 v19_7 h19_8 h19_7
def v20_9 := mixPlain v19_9 v19_8 (wt 19)
theorem h20_9 : CellOK wt 20 9 v20_9 := cell_step_plain wt 19 8 v19_9 v19_8 h19_9 h19_8
def v20_10 := mixPlain v19_10 v19_9 (wt 19)
theorem h20_10 : CellOK wt 20 10 v20_10 := cell_step_plain wt 19 9 v19_10 v19_9 h19_10 h19_9
def v20_11 := mixPlain v19_11 v19_10 (wt 19)
theorem h20_11 : CellOK wt 20 11 v20_11 := cell_step_plain wt 19 10 v19_11 v19_10 h19_11 h19_10
def v20_12 := mixPlain v19_12 v19_11 (wt 19)
theorem h20_12 : CellOK wt 20 12 v20_12 := cell_step_plain wt 19 11 v19_12 v19_11 h19_12 h19_11
def v20_13 := mixPlain v19_13 v19_12 (wt 19)
theorem h20_13 : CellOK wt 20 13 v20_13 := cell_step_plain wt 19 12 v19_13 v19_12 h19_13 h19_12
def v20_14 := mixPlain v19_14 v19_13 (wt 19)
theorem h20_14 : CellOK wt 20 14 v20_14 := cell_step_plain wt 19 13 v19_14 v19_13 h19_14 h19_13
def v20_15 := mixPlain v19_15 v19_14 (wt 19)
theorem h20_15 : CellOK wt 20 15 v20_15 := cell_step_plain wt 19 14 v19_15 v19_14 h19_15 h19_14
def v21_1 := mixPlain v20_1 1 (wt 20)
theorem h21_1 : CellOK wt 21 1 v21_1 := cell_step_plain wt 20 0 v20_1 1 h20_1 (cell_unit wt 20)
def v21_2 := mixPlain v20_2 v20_1 (wt 20)
theorem h21_2 : CellOK wt 21 2 v21_2 := cell_step_plain wt 20 1 v20_2 v20_1 h20_2 h20_1
def v21_3 := mixPlain v20_3 v20_2 (wt 20)
theorem h21_3 : CellOK wt 21 3 v21_3 := cell_step_plain wt 20 2 v20_3 v20_2 h20_3 h20_2
def v21_4 := mixPlain v20_4 v20_3 (wt 20)
theorem h21_4 : CellOK wt 21 4 v21_4 := cell_step_plain wt 20 3 v20_4 v20_3 h20_4 h20_3
def v21_5 := mixPlain v20_5 v20_4 (wt 20)
theorem h21_5 : CellOK wt 21 5 v21_5 := cell_step_plain wt 20 4 v20_5 v20_4 h20_5 h20_4
def v21_6 := mixPlain v20_6 v20_5 (wt 20)
theorem h21_6 : CellOK wt 21 6 v21_6 := cell_step_plain wt 20 5 v20_6 v20_5 h20_6 h20_5
def v21_7 := mixPlain v20_7 v20_6 (wt 20)
theorem h21_7 : CellOK wt 21 7 v21_7 := cell_step_plain wt 20 6 v20_7 v20_6 h20_7 h20_6
def v21_8 := mixPlain v20_8 v20_7 (wt 20)
theorem h21_8 : CellOK wt 21 8 v21_8 := cell_step_plain wt 20 7 v20_8 v20_7 h20_8 h20_7
def v21_9 := mixPlain v20_9 v20_8 (wt 20)
theorem h21_9 : CellOK wt 21 9 v21_9 := cell_step_plain wt 20 8 v20_9 v20_8 h20_9 h20_8
def v21_10 := mixPlain v20_10 v20_9 (wt 20)
theorem h21_10 : CellOK wt 21 10 v21_10 := cell_step_plain wt 20 9 v20_10 v20_9 h20_10 h20_9
def v21_11 := mixPlain v20_11 v20_10 (wt 20)
theorem h21_11 : CellOK wt 21 11 v21_11 := cell_step_plain wt 20 10 v20_11 v20_10 h20_11 h20_10
def v21_12 := mixPlain v20_12 v20_11 (wt 20)
theorem h21_12 : CellOK wt 21 12 v21_12 := cell_step_plain wt 20 11 v20_12 v20_11 h20_12 h20_11
def v21_13 := mixPlain v20_13 v20_12 (wt 20)
theorem h21_13 : CellOK wt 21 13 v21_13 := cell_step_plain wt 20 12 v20_13 v20_12 h20_13 h20_12
def v21_14 := mixPlain v20_14 v20_13 (wt 20)
theorem h21_14 : CellOK wt 21 14 v21_14 := cell_step_plain wt 20 13 v20_14 v20_13 h20_14 h20_13
def v21_15 := mixPlain v20_15 v20_14 (wt 20)
theorem h21_15 : CellOK wt 21 15 v21_15 := cell_step_plain wt 20 14 v20_15 v20_14 h20_15 h20_14
def v22_1 := mixPlain v21_1 1 (wt 21)
theorem h22_1 : CellOK wt 22 1 v22_1 := cell_step_plain wt 21 0 v21_1 1 h21_1 (cell_unit wt 21)
def v22_2 := mixPlain v21_2 v21_1 (wt 21)
theorem h22_2 : CellOK wt 22 2 v22_2 := cell_step_plain wt 21 1 v21_2 v21_1 h21_2 h21_1
def v22_3 := mixPlain v21_3 v21_2 (wt 21)
theorem h22_3 : CellOK wt 22 3 v22_3 := cell_step_plain wt 21 2 v21_3 v21_2 h21_3 h21_2
def v22_4 := mixPlain v21_4 v21_3 (wt 21)
theorem h22_4 : CellOK wt 22 4 v22_4 := cell_step_plain wt 21 3 v21_4 v21_3 h21_4 h21_3
def v22_5 := mixPlain v21_5 v21_4 (wt 21)
theorem h22_5 : CellOK wt 22 5 v22_5 := cell_step_plain wt 21 4 v21_5 v21_4 h21_5 h21_4
def v22_6 := mixPlain v21_6 v21_5 (wt 21)
theorem h22_6 : CellOK wt 22 6 v22_6 := cell_step_plain wt 21 5 v21_6 v21_5 h21_6 h21_5
def v22_7 := mixPlain v21_7 v21_6 (wt 21)
theorem h22_7 : CellOK wt 22 7 v22_7 := cell_step_plain wt 21 6 v21_7 v21_6 h21_7 h21_6
def v22_8 := mixPlain v21_8 v21_7 (wt 21)
theorem h22_8 : CellOK wt 22 8 v22_8 := cell_step_plain wt 21 7 v21_8 v21_7 h21_8 h21_7
def v22_9 := mixPlain v21_9 v21_8 (wt 21)
theorem h22_9 : CellOK wt 22 9 v22_9 := cell_step_plain wt 21 8 v21_9 v21_8 h21_9 h21_8
def v22_10 := mixPlain v21_10 v21_9 (wt 21)
theorem h22_10 : CellOK wt 22 10 v22_10 := cell_step_plain wt 21 9 v21_10 v21_9 h21_10 h21_9
def v22_11 := mixPlain v21_11 v21_10 (wt 21)
theorem h22_11 : CellOK wt 22 11 v22_11 := cell_step_plain wt 21 10 v21_11 v21_10 h21_11 h21_10
def v22_12 := mixPlain v21_12 v21_11 (wt 21)
theorem h22_12 : CellOK wt 22 12 v22_12 := cell_step_plain wt 21 11 v21_12 v21_11 h21_12 h21_11
def v22_13 := mixPlain v21_13 v21_12 (wt 21)
theorem h22_13 : CellOK wt 22 13 v22_13 := cell_step_plain wt 21 12 v21_13 v21_12 h21_13 h21_12
def v22_14 := mixPlain v21_14 v21_13 (wt 21)
theorem h22_14 : CellOK wt 22 14 v22_14 := cell_step_plain wt 21 13 v21_14 v21_13 h21_14 h21_13
def v22_15 := mixPlain v21_15 v21_14 (wt 21)
theorem h22_15 : CellOK wt 22 15 v22_15 := cell_step_plain wt 21 14 v21_15 v21_14 h21_15 h21_14
def v23_1 : ℕ := eval% (mixPlain v22_1 1 (wt 22))
theorem h23_1 : CellOK wt 23 1 v23_1 := by
  have checked : v23_1 = mixPlain v22_1 1 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 0 v22_1 1 h22_1 (cell_unit wt 22)
def v23_2 : ℕ := eval% (mixPlain v22_2 v22_1 (wt 22))
theorem h23_2 : CellOK wt 23 2 v23_2 := by
  have checked : v23_2 = mixPlain v22_2 v22_1 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 1 v22_2 v22_1 h22_2 h22_1
def v23_3 : ℕ := eval% (mixPlain v22_3 v22_2 (wt 22))
theorem h23_3 : CellOK wt 23 3 v23_3 := by
  have checked : v23_3 = mixPlain v22_3 v22_2 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 2 v22_3 v22_2 h22_3 h22_2
def v23_4 : ℕ := eval% (mixPlain v22_4 v22_3 (wt 22))
theorem h23_4 : CellOK wt 23 4 v23_4 := by
  have checked : v23_4 = mixPlain v22_4 v22_3 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 3 v22_4 v22_3 h22_4 h22_3
def v23_5 : ℕ := eval% (mixPlain v22_5 v22_4 (wt 22))
theorem h23_5 : CellOK wt 23 5 v23_5 := by
  have checked : v23_5 = mixPlain v22_5 v22_4 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 4 v22_5 v22_4 h22_5 h22_4
def v23_6 : ℕ := eval% (mixPlain v22_6 v22_5 (wt 22))
theorem h23_6 : CellOK wt 23 6 v23_6 := by
  have checked : v23_6 = mixPlain v22_6 v22_5 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 5 v22_6 v22_5 h22_6 h22_5
def v23_7 : ℕ := eval% (mixPlain v22_7 v22_6 (wt 22))
theorem h23_7 : CellOK wt 23 7 v23_7 := by
  have checked : v23_7 = mixPlain v22_7 v22_6 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 6 v22_7 v22_6 h22_7 h22_6
def v23_8 : ℕ := eval% (mixPlain v22_8 v22_7 (wt 22))
theorem h23_8 : CellOK wt 23 8 v23_8 := by
  have checked : v23_8 = mixPlain v22_8 v22_7 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 7 v22_8 v22_7 h22_8 h22_7
def v23_9 : ℕ := eval% (mixPlain v22_9 v22_8 (wt 22))
theorem h23_9 : CellOK wt 23 9 v23_9 := by
  have checked : v23_9 = mixPlain v22_9 v22_8 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 8 v22_9 v22_8 h22_9 h22_8
def v23_10 : ℕ := eval% (mixPlain v22_10 v22_9 (wt 22))
theorem h23_10 : CellOK wt 23 10 v23_10 := by
  have checked : v23_10 = mixPlain v22_10 v22_9 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 9 v22_10 v22_9 h22_10 h22_9
def v23_11 : ℕ := eval% (mixPlain v22_11 v22_10 (wt 22))
theorem h23_11 : CellOK wt 23 11 v23_11 := by
  have checked : v23_11 = mixPlain v22_11 v22_10 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 10 v22_11 v22_10 h22_11 h22_10
def v23_12 : ℕ := eval% (mixPlain v22_12 v22_11 (wt 22))
theorem h23_12 : CellOK wt 23 12 v23_12 := by
  have checked : v23_12 = mixPlain v22_12 v22_11 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 11 v22_12 v22_11 h22_12 h22_11
def v23_13 : ℕ := eval% (mixPlain v22_13 v22_12 (wt 22))
theorem h23_13 : CellOK wt 23 13 v23_13 := by
  have checked : v23_13 = mixPlain v22_13 v22_12 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 12 v22_13 v22_12 h22_13 h22_12
def v23_14 : ℕ := eval% (mixPlain v22_14 v22_13 (wt 22))
theorem h23_14 : CellOK wt 23 14 v23_14 := by
  have checked : v23_14 = mixPlain v22_14 v22_13 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 13 v22_14 v22_13 h22_14 h22_13
def v23_15 : ℕ := eval% (mixPlain v22_15 v22_14 (wt 22))
theorem h23_15 : CellOK wt 23 15 v23_15 := by
  have checked : v23_15 = mixPlain v22_15 v22_14 (wt 22) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 22 14 v22_15 v22_14 h22_15 h22_14

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v24_1 := mixPlain v23_1 1 (wt 23)
theorem h24_1 : CellOK wt 24 1 v24_1 := cell_step_plain wt 23 0 v23_1 1 h23_1 (cell_unit wt 23)
def v24_2 := mixPlain v23_2 v23_1 (wt 23)
theorem h24_2 : CellOK wt 24 2 v24_2 := cell_step_plain wt 23 1 v23_2 v23_1 h23_2 h23_1
def v24_3 := mixPlain v23_3 v23_2 (wt 23)
theorem h24_3 : CellOK wt 24 3 v24_3 := cell_step_plain wt 23 2 v23_3 v23_2 h23_3 h23_2
def v24_4 := mixPlain v23_4 v23_3 (wt 23)
theorem h24_4 : CellOK wt 24 4 v24_4 := cell_step_plain wt 23 3 v23_4 v23_3 h23_4 h23_3
def v24_5 := mixPlain v23_5 v23_4 (wt 23)
theorem h24_5 : CellOK wt 24 5 v24_5 := cell_step_plain wt 23 4 v23_5 v23_4 h23_5 h23_4
def v24_6 := mixPlain v23_6 v23_5 (wt 23)
theorem h24_6 : CellOK wt 24 6 v24_6 := cell_step_plain wt 23 5 v23_6 v23_5 h23_6 h23_5
def v24_7 := mixPlain v23_7 v23_6 (wt 23)
theorem h24_7 : CellOK wt 24 7 v24_7 := cell_step_plain wt 23 6 v23_7 v23_6 h23_7 h23_6
def v24_8 := mixPlain v23_8 v23_7 (wt 23)
theorem h24_8 : CellOK wt 24 8 v24_8 := cell_step_plain wt 23 7 v23_8 v23_7 h23_8 h23_7
def v24_9 := mixPlain v23_9 v23_8 (wt 23)
theorem h24_9 : CellOK wt 24 9 v24_9 := cell_step_plain wt 23 8 v23_9 v23_8 h23_9 h23_8
def v24_10 := mixPlain v23_10 v23_9 (wt 23)
theorem h24_10 : CellOK wt 24 10 v24_10 := cell_step_plain wt 23 9 v23_10 v23_9 h23_10 h23_9
def v24_11 := mixPlain v23_11 v23_10 (wt 23)
theorem h24_11 : CellOK wt 24 11 v24_11 := cell_step_plain wt 23 10 v23_11 v23_10 h23_11 h23_10
def v24_12 := mixPlain v23_12 v23_11 (wt 23)
theorem h24_12 : CellOK wt 24 12 v24_12 := cell_step_plain wt 23 11 v23_12 v23_11 h23_12 h23_11
def v24_13 := mixPlain v23_13 v23_12 (wt 23)
theorem h24_13 : CellOK wt 24 13 v24_13 := cell_step_plain wt 23 12 v23_13 v23_12 h23_13 h23_12
def v24_14 := mixPlain v23_14 v23_13 (wt 23)
theorem h24_14 : CellOK wt 24 14 v24_14 := cell_step_plain wt 23 13 v23_14 v23_13 h23_14 h23_13
def v24_15 := mixPlain v23_15 v23_14 (wt 23)
theorem h24_15 : CellOK wt 24 15 v24_15 := cell_step_plain wt 23 14 v23_15 v23_14 h23_15 h23_14
def v25_1 := mixPlain v24_1 1 (wt 24)
theorem h25_1 : CellOK wt 25 1 v25_1 := cell_step_plain wt 24 0 v24_1 1 h24_1 (cell_unit wt 24)
def v25_2 := mixPlain v24_2 v24_1 (wt 24)
theorem h25_2 : CellOK wt 25 2 v25_2 := cell_step_plain wt 24 1 v24_2 v24_1 h24_2 h24_1
def v25_3 := mixPlain v24_3 v24_2 (wt 24)
theorem h25_3 : CellOK wt 25 3 v25_3 := cell_step_plain wt 24 2 v24_3 v24_2 h24_3 h24_2
def v25_4 := mixPlain v24_4 v24_3 (wt 24)
theorem h25_4 : CellOK wt 25 4 v25_4 := cell_step_plain wt 24 3 v24_4 v24_3 h24_4 h24_3
def v25_5 := mixPlain v24_5 v24_4 (wt 24)
theorem h25_5 : CellOK wt 25 5 v25_5 := cell_step_plain wt 24 4 v24_5 v24_4 h24_5 h24_4
def v25_6 := mixPlain v24_6 v24_5 (wt 24)
theorem h25_6 : CellOK wt 25 6 v25_6 := cell_step_plain wt 24 5 v24_6 v24_5 h24_6 h24_5
def v25_7 := mixPlain v24_7 v24_6 (wt 24)
theorem h25_7 : CellOK wt 25 7 v25_7 := cell_step_plain wt 24 6 v24_7 v24_6 h24_7 h24_6
def v25_8 := mixPlain v24_8 v24_7 (wt 24)
theorem h25_8 : CellOK wt 25 8 v25_8 := cell_step_plain wt 24 7 v24_8 v24_7 h24_8 h24_7
def v25_9 := mixPlain v24_9 v24_8 (wt 24)
theorem h25_9 : CellOK wt 25 9 v25_9 := cell_step_plain wt 24 8 v24_9 v24_8 h24_9 h24_8
def v25_10 := mixPlain v24_10 v24_9 (wt 24)
theorem h25_10 : CellOK wt 25 10 v25_10 := cell_step_plain wt 24 9 v24_10 v24_9 h24_10 h24_9
def v25_11 := mixPlain v24_11 v24_10 (wt 24)
theorem h25_11 : CellOK wt 25 11 v25_11 := cell_step_plain wt 24 10 v24_11 v24_10 h24_11 h24_10
def v25_12 := mixPlain v24_12 v24_11 (wt 24)
theorem h25_12 : CellOK wt 25 12 v25_12 := cell_step_plain wt 24 11 v24_12 v24_11 h24_12 h24_11
def v25_13 := mixPlain v24_13 v24_12 (wt 24)
theorem h25_13 : CellOK wt 25 13 v25_13 := cell_step_plain wt 24 12 v24_13 v24_12 h24_13 h24_12
def v25_14 := mixPlain v24_14 v24_13 (wt 24)
theorem h25_14 : CellOK wt 25 14 v25_14 := cell_step_plain wt 24 13 v24_14 v24_13 h24_14 h24_13
def v25_15 := mixPlain v24_15 v24_14 (wt 24)
theorem h25_15 : CellOK wt 25 15 v25_15 := cell_step_plain wt 24 14 v24_15 v24_14 h24_15 h24_14
def v26_1 := mixPlain v25_1 1 (wt 25)
theorem h26_1 : CellOK wt 26 1 v26_1 := cell_step_plain wt 25 0 v25_1 1 h25_1 (cell_unit wt 25)
def v26_2 := mixPlain v25_2 v25_1 (wt 25)
theorem h26_2 : CellOK wt 26 2 v26_2 := cell_step_plain wt 25 1 v25_2 v25_1 h25_2 h25_1
def v26_3 := mixPlain v25_3 v25_2 (wt 25)
theorem h26_3 : CellOK wt 26 3 v26_3 := cell_step_plain wt 25 2 v25_3 v25_2 h25_3 h25_2
def v26_4 := mixPlain v25_4 v25_3 (wt 25)
theorem h26_4 : CellOK wt 26 4 v26_4 := cell_step_plain wt 25 3 v25_4 v25_3 h25_4 h25_3
def v26_5 := mixPlain v25_5 v25_4 (wt 25)
theorem h26_5 : CellOK wt 26 5 v26_5 := cell_step_plain wt 25 4 v25_5 v25_4 h25_5 h25_4
def v26_6 := mixPlain v25_6 v25_5 (wt 25)
theorem h26_6 : CellOK wt 26 6 v26_6 := cell_step_plain wt 25 5 v25_6 v25_5 h25_6 h25_5
def v26_7 := mixPlain v25_7 v25_6 (wt 25)
theorem h26_7 : CellOK wt 26 7 v26_7 := cell_step_plain wt 25 6 v25_7 v25_6 h25_7 h25_6
def v26_8 := mixPlain v25_8 v25_7 (wt 25)
theorem h26_8 : CellOK wt 26 8 v26_8 := cell_step_plain wt 25 7 v25_8 v25_7 h25_8 h25_7
def v26_9 := mixPlain v25_9 v25_8 (wt 25)
theorem h26_9 : CellOK wt 26 9 v26_9 := cell_step_plain wt 25 8 v25_9 v25_8 h25_9 h25_8
def v26_10 := mixPlain v25_10 v25_9 (wt 25)
theorem h26_10 : CellOK wt 26 10 v26_10 := cell_step_plain wt 25 9 v25_10 v25_9 h25_10 h25_9
def v26_11 := mixPlain v25_11 v25_10 (wt 25)
theorem h26_11 : CellOK wt 26 11 v26_11 := cell_step_plain wt 25 10 v25_11 v25_10 h25_11 h25_10
def v26_12 := mixPlain v25_12 v25_11 (wt 25)
theorem h26_12 : CellOK wt 26 12 v26_12 := cell_step_plain wt 25 11 v25_12 v25_11 h25_12 h25_11
def v26_13 := mixPlain v25_13 v25_12 (wt 25)
theorem h26_13 : CellOK wt 26 13 v26_13 := cell_step_plain wt 25 12 v25_13 v25_12 h25_13 h25_12
def v26_14 := mixPlain v25_14 v25_13 (wt 25)
theorem h26_14 : CellOK wt 26 14 v26_14 := cell_step_plain wt 25 13 v25_14 v25_13 h25_14 h25_13
def v26_15 := mixPlain v25_15 v25_14 (wt 25)
theorem h26_15 : CellOK wt 26 15 v26_15 := cell_step_plain wt 25 14 v25_15 v25_14 h25_15 h25_14
def v27_1 := mixPlain v26_1 1 (wt 26)
theorem h27_1 : CellOK wt 27 1 v27_1 := cell_step_plain wt 26 0 v26_1 1 h26_1 (cell_unit wt 26)
def v27_2 := mixPlain v26_2 v26_1 (wt 26)
theorem h27_2 : CellOK wt 27 2 v27_2 := cell_step_plain wt 26 1 v26_2 v26_1 h26_2 h26_1
def v27_3 := mixPlain v26_3 v26_2 (wt 26)
theorem h27_3 : CellOK wt 27 3 v27_3 := cell_step_plain wt 26 2 v26_3 v26_2 h26_3 h26_2
def v27_4 := mixPlain v26_4 v26_3 (wt 26)
theorem h27_4 : CellOK wt 27 4 v27_4 := cell_step_plain wt 26 3 v26_4 v26_3 h26_4 h26_3
def v27_5 := mixPlain v26_5 v26_4 (wt 26)
theorem h27_5 : CellOK wt 27 5 v27_5 := cell_step_plain wt 26 4 v26_5 v26_4 h26_5 h26_4
def v27_6 := mixPlain v26_6 v26_5 (wt 26)
theorem h27_6 : CellOK wt 27 6 v27_6 := cell_step_plain wt 26 5 v26_6 v26_5 h26_6 h26_5
def v27_7 := mixPlain v26_7 v26_6 (wt 26)
theorem h27_7 : CellOK wt 27 7 v27_7 := cell_step_plain wt 26 6 v26_7 v26_6 h26_7 h26_6
def v27_8 := mixPlain v26_8 v26_7 (wt 26)
theorem h27_8 : CellOK wt 27 8 v27_8 := cell_step_plain wt 26 7 v26_8 v26_7 h26_8 h26_7
def v27_9 := mixPlain v26_9 v26_8 (wt 26)
theorem h27_9 : CellOK wt 27 9 v27_9 := cell_step_plain wt 26 8 v26_9 v26_8 h26_9 h26_8
def v27_10 := mixPlain v26_10 v26_9 (wt 26)
theorem h27_10 : CellOK wt 27 10 v27_10 := cell_step_plain wt 26 9 v26_10 v26_9 h26_10 h26_9
def v27_11 := mixPlain v26_11 v26_10 (wt 26)
theorem h27_11 : CellOK wt 27 11 v27_11 := cell_step_plain wt 26 10 v26_11 v26_10 h26_11 h26_10
def v27_12 := mixPlain v26_12 v26_11 (wt 26)
theorem h27_12 : CellOK wt 27 12 v27_12 := cell_step_plain wt 26 11 v26_12 v26_11 h26_12 h26_11
def v27_13 := mixPlain v26_13 v26_12 (wt 26)
theorem h27_13 : CellOK wt 27 13 v27_13 := cell_step_plain wt 26 12 v26_13 v26_12 h26_13 h26_12
def v27_14 := mixPlain v26_14 v26_13 (wt 26)
theorem h27_14 : CellOK wt 27 14 v27_14 := cell_step_plain wt 26 13 v26_14 v26_13 h26_14 h26_13
def v27_15 := mixPlain v26_15 v26_14 (wt 26)
theorem h27_15 : CellOK wt 27 15 v27_15 := cell_step_plain wt 26 14 v26_15 v26_14 h26_15 h26_14
def v28_1 := mixPlain v27_1 1 (wt 27)
theorem h28_1 : CellOK wt 28 1 v28_1 := cell_step_plain wt 27 0 v27_1 1 h27_1 (cell_unit wt 27)
def v28_2 := mixPlain v27_2 v27_1 (wt 27)
theorem h28_2 : CellOK wt 28 2 v28_2 := cell_step_plain wt 27 1 v27_2 v27_1 h27_2 h27_1
def v28_3 := mixPlain v27_3 v27_2 (wt 27)
theorem h28_3 : CellOK wt 28 3 v28_3 := cell_step_plain wt 27 2 v27_3 v27_2 h27_3 h27_2
def v28_4 := mixPlain v27_4 v27_3 (wt 27)
theorem h28_4 : CellOK wt 28 4 v28_4 := cell_step_plain wt 27 3 v27_4 v27_3 h27_4 h27_3
def v28_5 := mixPlain v27_5 v27_4 (wt 27)
theorem h28_5 : CellOK wt 28 5 v28_5 := cell_step_plain wt 27 4 v27_5 v27_4 h27_5 h27_4
def v28_6 := mixPlain v27_6 v27_5 (wt 27)
theorem h28_6 : CellOK wt 28 6 v28_6 := cell_step_plain wt 27 5 v27_6 v27_5 h27_6 h27_5
def v28_7 := mixPlain v27_7 v27_6 (wt 27)
theorem h28_7 : CellOK wt 28 7 v28_7 := cell_step_plain wt 27 6 v27_7 v27_6 h27_7 h27_6
def v28_8 := mixPlain v27_8 v27_7 (wt 27)
theorem h28_8 : CellOK wt 28 8 v28_8 := cell_step_plain wt 27 7 v27_8 v27_7 h27_8 h27_7
def v28_9 := mixPlain v27_9 v27_8 (wt 27)
theorem h28_9 : CellOK wt 28 9 v28_9 := cell_step_plain wt 27 8 v27_9 v27_8 h27_9 h27_8
def v28_10 := mixPlain v27_10 v27_9 (wt 27)
theorem h28_10 : CellOK wt 28 10 v28_10 := cell_step_plain wt 27 9 v27_10 v27_9 h27_10 h27_9
def v28_11 := mixPlain v27_11 v27_10 (wt 27)
theorem h28_11 : CellOK wt 28 11 v28_11 := cell_step_plain wt 27 10 v27_11 v27_10 h27_11 h27_10
def v28_12 := clip (mixPlain v27_12 v27_11 (wt 27)) 4648883
theorem h28_12 : CellOK wt 28 12 v28_12 := cell_cut (cell_step_plain wt 27 11 v27_12 v27_11 h27_12 h27_11) 4648883
def v28_13 := mixPlain v27_13 v27_12 (wt 27)
theorem h28_13 : CellOK wt 28 13 v28_13 := cell_step_plain wt 27 12 v27_13 v27_12 h27_13 h27_12
def v28_14 := mixPlain v27_14 v27_13 (wt 27)
theorem h28_14 : CellOK wt 28 14 v28_14 := cell_step_plain wt 27 13 v27_14 v27_13 h27_14 h27_13
def v28_15 := mixPlain v27_15 v27_14 (wt 27)
theorem h28_15 : CellOK wt 28 15 v28_15 := cell_step_plain wt 27 14 v27_15 v27_14 h27_15 h27_14
def v29_1 := mixPlain v28_1 1 (wt 28)
theorem h29_1 : CellOK wt 29 1 v29_1 := cell_step_plain wt 28 0 v28_1 1 h28_1 (cell_unit wt 28)
def v29_2 := mixPlain v28_2 v28_1 (wt 28)
theorem h29_2 : CellOK wt 29 2 v29_2 := cell_step_plain wt 28 1 v28_2 v28_1 h28_2 h28_1
def v29_3 := mixPlain v28_3 v28_2 (wt 28)
theorem h29_3 : CellOK wt 29 3 v29_3 := cell_step_plain wt 28 2 v28_3 v28_2 h28_3 h28_2
def v29_4 := mixPlain v28_4 v28_3 (wt 28)
theorem h29_4 : CellOK wt 29 4 v29_4 := cell_step_plain wt 28 3 v28_4 v28_3 h28_4 h28_3
def v29_5 := mixPlain v28_5 v28_4 (wt 28)
theorem h29_5 : CellOK wt 29 5 v29_5 := cell_step_plain wt 28 4 v28_5 v28_4 h28_5 h28_4
def v29_6 := mixPlain v28_6 v28_5 (wt 28)
theorem h29_6 : CellOK wt 29 6 v29_6 := cell_step_plain wt 28 5 v28_6 v28_5 h28_6 h28_5
def v29_7 := mixPlain v28_7 v28_6 (wt 28)
theorem h29_7 : CellOK wt 29 7 v29_7 := cell_step_plain wt 28 6 v28_7 v28_6 h28_7 h28_6
def v29_8 := mixPlain v28_8 v28_7 (wt 28)
theorem h29_8 : CellOK wt 29 8 v29_8 := cell_step_plain wt 28 7 v28_8 v28_7 h28_8 h28_7
def v29_9 := mixPlain v28_9 v28_8 (wt 28)
theorem h29_9 : CellOK wt 29 9 v29_9 := cell_step_plain wt 28 8 v28_9 v28_8 h28_9 h28_8
def v29_10 := mixPlain v28_10 v28_9 (wt 28)
theorem h29_10 : CellOK wt 29 10 v29_10 := cell_step_plain wt 28 9 v28_10 v28_9 h28_10 h28_9
def v29_11 := mixPlain v28_11 v28_10 (wt 28)
theorem h29_11 : CellOK wt 29 11 v29_11 := cell_step_plain wt 28 10 v28_11 v28_10 h28_11 h28_10
def v29_12 := clip (mixPlain v28_12 v28_11 (wt 28)) 4648883
theorem h29_12 : CellOK wt 29 12 v29_12 := cell_cut (cell_step_plain wt 28 11 v28_12 v28_11 h28_12 h28_11) 4648883
def v29_13 := clip (mixPlain v28_13 v28_12 (wt 28)) 5189445
theorem h29_13 : CellOK wt 29 13 v29_13 := cell_cut (cell_step_plain wt 28 12 v28_13 v28_12 h28_13 h28_12) 5189445
def v29_14 := clip (mixPlain v28_14 v28_13 (wt 28)) 5739714
theorem h29_14 : CellOK wt 29 14 v29_14 := cell_cut (cell_step_plain wt 28 13 v28_14 v28_13 h28_14 h28_13) 5739714
def v29_15 := clip (mixPlain v28_15 v28_14 (wt 28)) 5977393
theorem h29_15 : CellOK wt 29 15 v29_15 := cell_cut (cell_step_plain wt 28 14 v28_15 v28_14 h28_15 h28_14) 5977393
def v30_1 : ℕ := eval% (mixPlain v29_1 1 (wt 29))
theorem h30_1 : CellOK wt 30 1 v30_1 := by
  have checked : v30_1 = mixPlain v29_1 1 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 0 v29_1 1 h29_1 (cell_unit wt 29)
def v30_2 : ℕ := eval% (mixPlain v29_2 v29_1 (wt 29))
theorem h30_2 : CellOK wt 30 2 v30_2 := by
  have checked : v30_2 = mixPlain v29_2 v29_1 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 1 v29_2 v29_1 h29_2 h29_1
def v30_3 : ℕ := eval% (mixPlain v29_3 v29_2 (wt 29))
theorem h30_3 : CellOK wt 30 3 v30_3 := by
  have checked : v30_3 = mixPlain v29_3 v29_2 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 2 v29_3 v29_2 h29_3 h29_2
def v30_4 : ℕ := eval% (mixPlain v29_4 v29_3 (wt 29))
theorem h30_4 : CellOK wt 30 4 v30_4 := by
  have checked : v30_4 = mixPlain v29_4 v29_3 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 3 v29_4 v29_3 h29_4 h29_3
def v30_5 : ℕ := eval% (mixPlain v29_5 v29_4 (wt 29))
theorem h30_5 : CellOK wt 30 5 v30_5 := by
  have checked : v30_5 = mixPlain v29_5 v29_4 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 4 v29_5 v29_4 h29_5 h29_4
def v30_6 : ℕ := eval% (mixPlain v29_6 v29_5 (wt 29))
theorem h30_6 : CellOK wt 30 6 v30_6 := by
  have checked : v30_6 = mixPlain v29_6 v29_5 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 5 v29_6 v29_5 h29_6 h29_5
def v30_7 : ℕ := eval% (mixPlain v29_7 v29_6 (wt 29))
theorem h30_7 : CellOK wt 30 7 v30_7 := by
  have checked : v30_7 = mixPlain v29_7 v29_6 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 6 v29_7 v29_6 h29_7 h29_6
def v30_8 : ℕ := eval% (mixPlain v29_8 v29_7 (wt 29))
theorem h30_8 : CellOK wt 30 8 v30_8 := by
  have checked : v30_8 = mixPlain v29_8 v29_7 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 7 v29_8 v29_7 h29_8 h29_7
def v30_9 : ℕ := eval% (mixPlain v29_9 v29_8 (wt 29))
theorem h30_9 : CellOK wt 30 9 v30_9 := by
  have checked : v30_9 = mixPlain v29_9 v29_8 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 8 v29_9 v29_8 h29_9 h29_8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_9_2724137 : Good wt ⟨30,9,2724137,2724994⟩ := cell_band h30_9 (by decide +kernel)
def v30_10 : ℕ := eval% (mixPlain v29_10 v29_9 (wt 29))
theorem h30_10 : CellOK wt 30 10 v30_10 := by
  have checked : v30_10 = mixPlain v29_10 v29_9 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 9 v29_10 v29_9 h29_10 h29_9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1525846 : Good wt ⟨30,10,1525846,1530917⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1691430 : Good wt ⟨30,10,1691430,1704142⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1880990 : Good wt ⟨30,10,1880990,1894420⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1894422 : Good wt ⟨30,10,1894422,1912503⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1927091 : Good wt ⟨30,10,1927091,1947385⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_1967521 : Good wt ⟨30,10,1967521,2020662⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2020664 : Good wt ⟨30,10,2020664,2052045⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2052047 : Good wt ⟨30,10,2052047,2084574⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2094317 : Good wt ⟨30,10,2094317,2138576⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2138578 : Good wt ⟨30,10,2138578,2164980⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2164982 : Good wt ⟨30,10,2164982,2176702⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2176704 : Good wt ⟨30,10,2176704,2219371⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2219373 : Good wt ⟨30,10,2219373,2248735⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2269216 : Good wt ⟨30,10,2269216,2333252⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2349110 : Good wt ⟨30,10,2349110,2371237⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2371239 : Good wt ⟨30,10,2371239,2402304⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2402306 : Good wt ⟨30,10,2402306,2442279⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2442281 : Good wt ⟨30,10,2442281,2481776⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2485116 : Good wt ⟨30,10,2485116,2635030⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2635032 : Good wt ⟨30,10,2635032,2664954⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2666064 : Good wt ⟨30,10,2666064,2682845⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2682847 : Good wt ⟨30,10,2682847,2701421⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2701423 : Good wt ⟨30,10,2701423,2720703⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2720705 : Good wt ⟨30,10,2720705,2728434⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2728436 : Good wt ⟨30,10,2728436,2763808⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2763810 : Good wt ⟨30,10,2763810,2771596⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2771598 : Good wt ⟨30,10,2771598,2784725⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2795515 : Good wt ⟨30,10,2795515,2875611⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2877237 : Good wt ⟨30,10,2877237,2913659⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2913661 : Good wt ⟨30,10,2913661,2933773⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2936697 : Good wt ⟨30,10,2936697,2941869⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2965726 : Good wt ⟨30,10,2965726,2998640⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_2998642 : Good wt ⟨30,10,2998642,3018126⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3018128 : Good wt ⟨30,10,3018128,3030294⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3030296 : Good wt ⟨30,10,3030296,3053669⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3053996 : Good wt ⟨30,10,3053996,3078142⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3078144 : Good wt ⟨30,10,3078144,3103268⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3103270 : Good wt ⟨30,10,3103270,3121442⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3121444 : Good wt ⟨30,10,3121444,3144396⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3219903 : Good wt ⟨30,10,3219903,3227443⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3262696 : Good wt ⟨30,10,3262696,3270942⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3278856 : Good wt ⟨30,10,3278856,3291491⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3369916 : Good wt ⟨30,10,3369916,3380558⟩ := cell_band h30_10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_10_3548241 : Good wt ⟨30,10,3548241,3552114⟩ := cell_band h30_10 (by decide +kernel)
def v30_11 : ℕ := eval% (mixPlain v29_11 v29_10 (wt 29))
theorem h30_11 : CellOK wt 30 11 v30_11 := by
  have checked : v30_11 = mixPlain v29_11 v29_10 (wt 29) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 29 10 v29_11 v29_10 h29_11 h29_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_1796974 : Good wt ⟨30,11,1796974,3854249⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_3854251 : Good wt ⟨30,11,3854251,4126480⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4188519 : Good wt ⟨30,11,4188519,4194488⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4215495 : Good wt ⟨30,11,4215495,4225723⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4235849 : Good wt ⟨30,11,4235849,4239410⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4250943 : Good wt ⟨30,11,4250943,4266855⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4270146 : Good wt ⟨30,11,4270146,4277463⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4278479 : Good wt ⟨30,11,4278479,4285016⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4318923 : Good wt ⟨30,11,4318923,4321069⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4321071 : Good wt ⟨30,11,4321071,4328219⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4431561 : Good wt ⟨30,11,4431561,4433538⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4467095 : Good wt ⟨30,11,4467095,4470107⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4487494 : Good wt ⟨30,11,4487494,4489731⟩ := cell_band h30_11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_11_4489733 : Good wt ⟨30,11,4489733,4492842⟩ := cell_band h30_11 (by decide +kernel)
def v30_12 : ℕ := eval% (clip (mixPlain v29_12 v29_11 (wt 29)) 4648883)
theorem h30_12 : CellOK wt 30 12 v30_12 := by
  have checked : v30_12 = clip (mixPlain v29_12 v29_11 (wt 29)) 4648883 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 11 v29_12 v29_11 h29_12 h29_11) 4648883
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_12_1664574 : Good wt ⟨30,12,1664574,4648883⟩ := cell_band h30_12 (by decide +kernel)
def v30_13 : ℕ := eval% (clip (mixPlain v29_13 v29_12 (wt 29)) 5189445)
theorem h30_13 : CellOK wt 30 13 v30_13 := by
  have checked : v30_13 = clip (mixPlain v29_13 v29_12 (wt 29)) 5189445 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 12 v29_13 v29_12 h29_13 h29_12) 5189445
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_13_1625470 : Good wt ⟨30,13,1625470,5189445⟩ := cell_band h30_13 (by decide +kernel)
def v30_14 : ℕ := eval% (clip (mixPlain v29_14 v29_13 (wt 29)) 5739714)
theorem h30_14 : CellOK wt 30 14 v30_14 := by
  have checked : v30_14 = clip (mixPlain v29_14 v29_13 (wt 29)) 5739714 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 13 v29_14 v29_13 h29_14 h29_13) 5739714
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_14_1737921 : Good wt ⟨30,14,1737921,5739714⟩ := cell_band h30_14 (by decide +kernel)
def v30_15 : ℕ := eval% (clip (mixPlain v29_15 v29_14 (wt 29)) 5977393)
theorem h30_15 : CellOK wt 30 15 v30_15 := by
  have checked : v30_15 = clip (mixPlain v29_15 v29_14 (wt 29)) 5977393 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 29 14 v29_15 v29_14 h29_15 h29_14) 5977393
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_30_15_2020438 : Good wt ⟨30,15,2020438,5977393⟩ := cell_band h30_15 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v31_1 := mixPlain v30_1 1 (wt 30)
theorem h31_1 : CellOK wt 31 1 v31_1 := cell_step_plain wt 30 0 v30_1 1 h30_1 (cell_unit wt 30)
def v31_2 := mixPlain v30_2 v30_1 (wt 30)
theorem h31_2 : CellOK wt 31 2 v31_2 := cell_step_plain wt 30 1 v30_2 v30_1 h30_2 h30_1
def v31_3 := mixPlain v30_3 v30_2 (wt 30)
theorem h31_3 : CellOK wt 31 3 v31_3 := cell_step_plain wt 30 2 v30_3 v30_2 h30_3 h30_2
def v31_4 := mixPlain v30_4 v30_3 (wt 30)
theorem h31_4 : CellOK wt 31 4 v31_4 := cell_step_plain wt 30 3 v30_4 v30_3 h30_4 h30_3
def v31_5 := mixPlain v30_5 v30_4 (wt 30)
theorem h31_5 : CellOK wt 31 5 v31_5 := cell_step_plain wt 30 4 v30_5 v30_4 h30_5 h30_4
def v31_6 := mixPlain v30_6 v30_5 (wt 30)
theorem h31_6 : CellOK wt 31 6 v31_6 := cell_step_plain wt 30 5 v30_6 v30_5 h30_6 h30_5
def v31_7 := mixPlain v30_7 v30_6 (wt 30)
theorem h31_7 : CellOK wt 31 7 v31_7 := cell_step_plain wt 30 6 v30_7 v30_6 h30_7 h30_6
def v31_8 := mixPlain v30_8 v30_7 (wt 30)
theorem h31_8 : CellOK wt 31 8 v31_8 := cell_step_plain wt 30 7 v30_8 v30_7 h30_8 h30_7
def v31_9 := mixPlain v30_9 v30_8 (wt 30)
theorem h31_9 : CellOK wt 31 9 v31_9 := cell_step_plain wt 30 8 v30_9 v30_8 h30_9 h30_8
def v31_10 := mixPlain v30_10 v30_9 (wt 30)
theorem h31_10 : CellOK wt 31 10 v31_10 := cell_step_plain wt 30 9 v30_10 v30_9 h30_10 h30_9
def v31_11 := mixPlain v30_11 v30_10 (wt 30)
theorem h31_11 : CellOK wt 31 11 v31_11 := cell_step_plain wt 30 10 v30_11 v30_10 h30_11 h30_10
def v32_1 := mixPlain v31_1 1 (wt 31)
theorem h32_1 : CellOK wt 32 1 v32_1 := cell_step_plain wt 31 0 v31_1 1 h31_1 (cell_unit wt 31)
def v32_2 := mixPlain v31_2 v31_1 (wt 31)
theorem h32_2 : CellOK wt 32 2 v32_2 := cell_step_plain wt 31 1 v31_2 v31_1 h31_2 h31_1
def v32_3 := mixPlain v31_3 v31_2 (wt 31)
theorem h32_3 : CellOK wt 32 3 v32_3 := cell_step_plain wt 31 2 v31_3 v31_2 h31_3 h31_2
def v32_4 := mixPlain v31_4 v31_3 (wt 31)
theorem h32_4 : CellOK wt 32 4 v32_4 := cell_step_plain wt 31 3 v31_4 v31_3 h31_4 h31_3
def v32_5 := mixPlain v31_5 v31_4 (wt 31)
theorem h32_5 : CellOK wt 32 5 v32_5 := cell_step_plain wt 31 4 v31_5 v31_4 h31_5 h31_4
def v32_6 := mixPlain v31_6 v31_5 (wt 31)
theorem h32_6 : CellOK wt 32 6 v32_6 := cell_step_plain wt 31 5 v31_6 v31_5 h31_6 h31_5
def v32_7 := mixPlain v31_7 v31_6 (wt 31)
theorem h32_7 : CellOK wt 32 7 v32_7 := cell_step_plain wt 31 6 v31_7 v31_6 h31_7 h31_6
def v32_8 := mixPlain v31_8 v31_7 (wt 31)
theorem h32_8 : CellOK wt 32 8 v32_8 := cell_step_plain wt 31 7 v31_8 v31_7 h31_8 h31_7
def v32_9 := mixPlain v31_9 v31_8 (wt 31)
theorem h32_9 : CellOK wt 32 9 v32_9 := cell_step_plain wt 31 8 v31_9 v31_8 h31_9 h31_8
def v32_10 := mixPlain v31_10 v31_9 (wt 31)
theorem h32_10 : CellOK wt 32 10 v32_10 := cell_step_plain wt 31 9 v31_10 v31_9 h31_10 h31_9
def v32_11 := mixPlain v31_11 v31_10 (wt 31)
theorem h32_11 : CellOK wt 32 11 v32_11 := cell_step_plain wt 31 10 v31_11 v31_10 h31_11 h31_10
def v33_1 := mixPlain v32_1 1 (wt 32)
theorem h33_1 : CellOK wt 33 1 v33_1 := cell_step_plain wt 32 0 v32_1 1 h32_1 (cell_unit wt 32)
def v33_2 := mixPlain v32_2 v32_1 (wt 32)
theorem h33_2 : CellOK wt 33 2 v33_2 := cell_step_plain wt 32 1 v32_2 v32_1 h32_2 h32_1
def v33_3 := mixPlain v32_3 v32_2 (wt 32)
theorem h33_3 : CellOK wt 33 3 v33_3 := cell_step_plain wt 32 2 v32_3 v32_2 h32_3 h32_2
def v33_4 := mixPlain v32_4 v32_3 (wt 32)
theorem h33_4 : CellOK wt 33 4 v33_4 := cell_step_plain wt 32 3 v32_4 v32_3 h32_4 h32_3
def v33_5 := mixPlain v32_5 v32_4 (wt 32)
theorem h33_5 : CellOK wt 33 5 v33_5 := cell_step_plain wt 32 4 v32_5 v32_4 h32_5 h32_4
def v33_6 := mixPlain v32_6 v32_5 (wt 32)
theorem h33_6 : CellOK wt 33 6 v33_6 := cell_step_plain wt 32 5 v32_6 v32_5 h32_6 h32_5
def v33_7 := mixPlain v32_7 v32_6 (wt 32)
theorem h33_7 : CellOK wt 33 7 v33_7 := cell_step_plain wt 32 6 v32_7 v32_6 h32_7 h32_6
def v33_8 := mixPlain v32_8 v32_7 (wt 32)
theorem h33_8 : CellOK wt 33 8 v33_8 := cell_step_plain wt 32 7 v32_8 v32_7 h32_8 h32_7
def v33_9 := mixPlain v32_9 v32_8 (wt 32)
theorem h33_9 : CellOK wt 33 9 v33_9 := cell_step_plain wt 32 8 v32_9 v32_8 h32_9 h32_8
def v33_10 := mixPlain v32_10 v32_9 (wt 32)
theorem h33_10 : CellOK wt 33 10 v33_10 := cell_step_plain wt 32 9 v32_10 v32_9 h32_10 h32_9
def v33_11 := mixPlain v32_11 v32_10 (wt 32)
theorem h33_11 : CellOK wt 33 11 v33_11 := cell_step_plain wt 32 10 v32_11 v32_10 h32_11 h32_10
def v34_1 := mixPlain v33_1 1 (wt 33)
theorem h34_1 : CellOK wt 34 1 v34_1 := cell_step_plain wt 33 0 v33_1 1 h33_1 (cell_unit wt 33)
def v34_2 := mixPlain v33_2 v33_1 (wt 33)
theorem h34_2 : CellOK wt 34 2 v34_2 := cell_step_plain wt 33 1 v33_2 v33_1 h33_2 h33_1
def v34_3 := mixPlain v33_3 v33_2 (wt 33)
theorem h34_3 : CellOK wt 34 3 v34_3 := cell_step_plain wt 33 2 v33_3 v33_2 h33_3 h33_2
def v34_4 := mixPlain v33_4 v33_3 (wt 33)
theorem h34_4 : CellOK wt 34 4 v34_4 := cell_step_plain wt 33 3 v33_4 v33_3 h33_4 h33_3
def v34_5 := mixPlain v33_5 v33_4 (wt 33)
theorem h34_5 : CellOK wt 34 5 v34_5 := cell_step_plain wt 33 4 v33_5 v33_4 h33_5 h33_4
def v34_6 := mixPlain v33_6 v33_5 (wt 33)
theorem h34_6 : CellOK wt 34 6 v34_6 := cell_step_plain wt 33 5 v33_6 v33_5 h33_6 h33_5
def v34_7 := mixPlain v33_7 v33_6 (wt 33)
theorem h34_7 : CellOK wt 34 7 v34_7 := cell_step_plain wt 33 6 v33_7 v33_6 h33_7 h33_6
def v34_8 := mixPlain v33_8 v33_7 (wt 33)
theorem h34_8 : CellOK wt 34 8 v34_8 := cell_step_plain wt 33 7 v33_8 v33_7 h33_8 h33_7
def v34_9 := mixPlain v33_9 v33_8 (wt 33)
theorem h34_9 : CellOK wt 34 9 v34_9 := cell_step_plain wt 33 8 v33_9 v33_8 h33_9 h33_8
def v34_10 := mixPlain v33_10 v33_9 (wt 33)
theorem h34_10 : CellOK wt 34 10 v34_10 := cell_step_plain wt 33 9 v33_10 v33_9 h33_10 h33_9
def v34_11 := mixPlain v33_11 v33_10 (wt 33)
theorem h34_11 : CellOK wt 34 11 v34_11 := cell_step_plain wt 33 10 v33_11 v33_10 h33_11 h33_10
def v35_1 := mixPlain v34_1 1 (wt 34)
theorem h35_1 : CellOK wt 35 1 v35_1 := cell_step_plain wt 34 0 v34_1 1 h34_1 (cell_unit wt 34)
def v35_2 := mixPlain v34_2 v34_1 (wt 34)
theorem h35_2 : CellOK wt 35 2 v35_2 := cell_step_plain wt 34 1 v34_2 v34_1 h34_2 h34_1
def v35_3 := mixPlain v34_3 v34_2 (wt 34)
theorem h35_3 : CellOK wt 35 3 v35_3 := cell_step_plain wt 34 2 v34_3 v34_2 h34_3 h34_2
def v35_4 := mixPlain v34_4 v34_3 (wt 34)
theorem h35_4 : CellOK wt 35 4 v35_4 := cell_step_plain wt 34 3 v34_4 v34_3 h34_4 h34_3
def v35_5 := mixPlain v34_5 v34_4 (wt 34)
theorem h35_5 : CellOK wt 35 5 v35_5 := cell_step_plain wt 34 4 v34_5 v34_4 h34_5 h34_4
def v35_6 := mixPlain v34_6 v34_5 (wt 34)
theorem h35_6 : CellOK wt 35 6 v35_6 := cell_step_plain wt 34 5 v34_6 v34_5 h34_6 h34_5
def v35_7 := mixPlain v34_7 v34_6 (wt 34)
theorem h35_7 : CellOK wt 35 7 v35_7 := cell_step_plain wt 34 6 v34_7 v34_6 h34_7 h34_6
def v35_8 := mixPlain v34_8 v34_7 (wt 34)
theorem h35_8 : CellOK wt 35 8 v35_8 := cell_step_plain wt 34 7 v34_8 v34_7 h34_8 h34_7
def v35_9 := mixPlain v34_9 v34_8 (wt 34)
theorem h35_9 : CellOK wt 35 9 v35_9 := cell_step_plain wt 34 8 v34_9 v34_8 h34_9 h34_8
def v35_10 := mixPlain v34_10 v34_9 (wt 34)
theorem h35_10 : CellOK wt 35 10 v35_10 := cell_step_plain wt 34 9 v34_10 v34_9 h34_10 h34_9
def v35_11 := mixPlain v34_11 v34_10 (wt 34)
theorem h35_11 : CellOK wt 35 11 v35_11 := cell_step_plain wt 34 10 v34_11 v34_10 h34_11 h34_10
def v36_1 : ℕ := eval% (mixPlain v35_1 1 (wt 35))
theorem h36_1 : CellOK wt 36 1 v36_1 := by
  have checked : v36_1 = mixPlain v35_1 1 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 0 v35_1 1 h35_1 (cell_unit wt 35)
def v36_2 : ℕ := eval% (mixPlain v35_2 v35_1 (wt 35))
theorem h36_2 : CellOK wt 36 2 v36_2 := by
  have checked : v36_2 = mixPlain v35_2 v35_1 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 1 v35_2 v35_1 h35_2 h35_1
def v36_3 : ℕ := eval% (mixPlain v35_3 v35_2 (wt 35))
theorem h36_3 : CellOK wt 36 3 v36_3 := by
  have checked : v36_3 = mixPlain v35_3 v35_2 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 2 v35_3 v35_2 h35_3 h35_2
def v36_4 : ℕ := eval% (mixPlain v35_4 v35_3 (wt 35))
theorem h36_4 : CellOK wt 36 4 v36_4 := by
  have checked : v36_4 = mixPlain v35_4 v35_3 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 3 v35_4 v35_3 h35_4 h35_3
def v36_5 : ℕ := eval% (mixPlain v35_5 v35_4 (wt 35))
theorem h36_5 : CellOK wt 36 5 v36_5 := by
  have checked : v36_5 = mixPlain v35_5 v35_4 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 4 v35_5 v35_4 h35_5 h35_4
def v36_6 : ℕ := eval% (mixPlain v35_6 v35_5 (wt 35))
theorem h36_6 : CellOK wt 36 6 v36_6 := by
  have checked : v36_6 = mixPlain v35_6 v35_5 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 5 v35_6 v35_5 h35_6 h35_5
def v36_7 : ℕ := eval% (mixPlain v35_7 v35_6 (wt 35))
theorem h36_7 : CellOK wt 36 7 v36_7 := by
  have checked : v36_7 = mixPlain v35_7 v35_6 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 6 v35_7 v35_6 h35_7 h35_6
def v36_8 : ℕ := eval% (mixPlain v35_8 v35_7 (wt 35))
theorem h36_8 : CellOK wt 36 8 v36_8 := by
  have checked : v36_8 = mixPlain v35_8 v35_7 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 7 v35_8 v35_7 h35_8 h35_7
def v36_9 : ℕ := eval% (mixPlain v35_9 v35_8 (wt 35))
theorem h36_9 : CellOK wt 36 9 v36_9 := by
  have checked : v36_9 = mixPlain v35_9 v35_8 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 8 v35_9 v35_8 h35_9 h35_8
def v36_10 : ℕ := eval% (mixPlain v35_10 v35_9 (wt 35))
theorem h36_10 : CellOK wt 36 10 v36_10 := by
  have checked : v36_10 = mixPlain v35_10 v35_9 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 9 v35_10 v35_9 h35_10 h35_9
def v36_11 : ℕ := eval% (mixPlain v35_11 v35_10 (wt 35))
theorem h36_11 : CellOK wt 36 11 v36_11 := by
  have checked : v36_11 = mixPlain v35_11 v35_10 (wt 35) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 35 10 v35_11 v35_10 h35_11 h35_10

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v37_1 := mixPlain v36_1 1 (wt 36)
theorem h37_1 : CellOK wt 37 1 v37_1 := cell_step_plain wt 36 0 v36_1 1 h36_1 (cell_unit wt 36)
def v37_2 := mixPlain v36_2 v36_1 (wt 36)
theorem h37_2 : CellOK wt 37 2 v37_2 := cell_step_plain wt 36 1 v36_2 v36_1 h36_2 h36_1
def v37_3 := mixPlain v36_3 v36_2 (wt 36)
theorem h37_3 : CellOK wt 37 3 v37_3 := cell_step_plain wt 36 2 v36_3 v36_2 h36_3 h36_2
def v37_4 := mixPlain v36_4 v36_3 (wt 36)
theorem h37_4 : CellOK wt 37 4 v37_4 := cell_step_plain wt 36 3 v36_4 v36_3 h36_4 h36_3
def v37_5 := mixPlain v36_5 v36_4 (wt 36)
theorem h37_5 : CellOK wt 37 5 v37_5 := cell_step_plain wt 36 4 v36_5 v36_4 h36_5 h36_4
def v37_6 := mixPlain v36_6 v36_5 (wt 36)
theorem h37_6 : CellOK wt 37 6 v37_6 := cell_step_plain wt 36 5 v36_6 v36_5 h36_6 h36_5
def v37_7 := mixPlain v36_7 v36_6 (wt 36)
theorem h37_7 : CellOK wt 37 7 v37_7 := cell_step_plain wt 36 6 v36_7 v36_6 h36_7 h36_6
def v37_8 := mixPlain v36_8 v36_7 (wt 36)
theorem h37_8 : CellOK wt 37 8 v37_8 := cell_step_plain wt 36 7 v36_8 v36_7 h36_8 h36_7
def v37_9 := mixPlain v36_9 v36_8 (wt 36)
theorem h37_9 : CellOK wt 37 9 v37_9 := cell_step_plain wt 36 8 v36_9 v36_8 h36_9 h36_8
def v37_10 := mixPlain v36_10 v36_9 (wt 36)
theorem h37_10 : CellOK wt 37 10 v37_10 := cell_step_plain wt 36 9 v36_10 v36_9 h36_10 h36_9
def v37_11 := mixPlain v36_11 v36_10 (wt 36)
theorem h37_11 : CellOK wt 37 11 v37_11 := cell_step_plain wt 36 10 v36_11 v36_10 h36_11 h36_10
def v38_1 := mixPlain v37_1 1 (wt 37)
theorem h38_1 : CellOK wt 38 1 v38_1 := cell_step_plain wt 37 0 v37_1 1 h37_1 (cell_unit wt 37)
def v38_2 := mixPlain v37_2 v37_1 (wt 37)
theorem h38_2 : CellOK wt 38 2 v38_2 := cell_step_plain wt 37 1 v37_2 v37_1 h37_2 h37_1
def v38_3 := mixPlain v37_3 v37_2 (wt 37)
theorem h38_3 : CellOK wt 38 3 v38_3 := cell_step_plain wt 37 2 v37_3 v37_2 h37_3 h37_2
def v38_4 := mixPlain v37_4 v37_3 (wt 37)
theorem h38_4 : CellOK wt 38 4 v38_4 := cell_step_plain wt 37 3 v37_4 v37_3 h37_4 h37_3
def v38_5 := mixPlain v37_5 v37_4 (wt 37)
theorem h38_5 : CellOK wt 38 5 v38_5 := cell_step_plain wt 37 4 v37_5 v37_4 h37_5 h37_4
def v38_6 := mixPlain v37_6 v37_5 (wt 37)
theorem h38_6 : CellOK wt 38 6 v38_6 := cell_step_plain wt 37 5 v37_6 v37_5 h37_6 h37_5
def v38_7 := mixPlain v37_7 v37_6 (wt 37)
theorem h38_7 : CellOK wt 38 7 v38_7 := cell_step_plain wt 37 6 v37_7 v37_6 h37_7 h37_6
def v38_8 := mixPlain v37_8 v37_7 (wt 37)
theorem h38_8 : CellOK wt 38 8 v38_8 := cell_step_plain wt 37 7 v37_8 v37_7 h37_8 h37_7
def v38_9 := mixPlain v37_9 v37_8 (wt 37)
theorem h38_9 : CellOK wt 38 9 v38_9 := cell_step_plain wt 37 8 v37_9 v37_8 h37_9 h37_8
def v38_10 := mixPlain v37_10 v37_9 (wt 37)
theorem h38_10 : CellOK wt 38 10 v38_10 := cell_step_plain wt 37 9 v37_10 v37_9 h37_10 h37_9
def v38_11 := mixPlain v37_11 v37_10 (wt 37)
theorem h38_11 : CellOK wt 38 11 v38_11 := cell_step_plain wt 37 10 v37_11 v37_10 h37_11 h37_10
def v39_1 := mixPlain v38_1 1 (wt 38)
theorem h39_1 : CellOK wt 39 1 v39_1 := cell_step_plain wt 38 0 v38_1 1 h38_1 (cell_unit wt 38)
def v39_2 := mixPlain v38_2 v38_1 (wt 38)
theorem h39_2 : CellOK wt 39 2 v39_2 := cell_step_plain wt 38 1 v38_2 v38_1 h38_2 h38_1
def v39_3 := mixPlain v38_3 v38_2 (wt 38)
theorem h39_3 : CellOK wt 39 3 v39_3 := cell_step_plain wt 38 2 v38_3 v38_2 h38_3 h38_2
def v39_4 := mixPlain v38_4 v38_3 (wt 38)
theorem h39_4 : CellOK wt 39 4 v39_4 := cell_step_plain wt 38 3 v38_4 v38_3 h38_4 h38_3
def v39_5 := mixPlain v38_5 v38_4 (wt 38)
theorem h39_5 : CellOK wt 39 5 v39_5 := cell_step_plain wt 38 4 v38_5 v38_4 h38_5 h38_4
def v39_6 := mixPlain v38_6 v38_5 (wt 38)
theorem h39_6 : CellOK wt 39 6 v39_6 := cell_step_plain wt 38 5 v38_6 v38_5 h38_6 h38_5
def v39_7 := mixPlain v38_7 v38_6 (wt 38)
theorem h39_7 : CellOK wt 39 7 v39_7 := cell_step_plain wt 38 6 v38_7 v38_6 h38_7 h38_6
def v39_8 := mixPlain v38_8 v38_7 (wt 38)
theorem h39_8 : CellOK wt 39 8 v39_8 := cell_step_plain wt 38 7 v38_8 v38_7 h38_8 h38_7
def v39_9 := mixPlain v38_9 v38_8 (wt 38)
theorem h39_9 : CellOK wt 39 9 v39_9 := cell_step_plain wt 38 8 v38_9 v38_8 h38_9 h38_8
def v39_10 := mixPlain v38_10 v38_9 (wt 38)
theorem h39_10 : CellOK wt 39 10 v39_10 := cell_step_plain wt 38 9 v38_10 v38_9 h38_10 h38_9
def v39_11 := mixPlain v38_11 v38_10 (wt 38)
theorem h39_11 : CellOK wt 39 11 v39_11 := cell_step_plain wt 38 10 v38_11 v38_10 h38_11 h38_10
def v40_1 : ℕ := eval% (mixPlain v39_1 1 (wt 39))
theorem h40_1 : CellOK wt 40 1 v40_1 := by
  have checked : v40_1 = mixPlain v39_1 1 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 0 v39_1 1 h39_1 (cell_unit wt 39)
def v40_2 : ℕ := eval% (mixPlain v39_2 v39_1 (wt 39))
theorem h40_2 : CellOK wt 40 2 v40_2 := by
  have checked : v40_2 = mixPlain v39_2 v39_1 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 1 v39_2 v39_1 h39_2 h39_1
def v40_3 : ℕ := eval% (mixPlain v39_3 v39_2 (wt 39))
theorem h40_3 : CellOK wt 40 3 v40_3 := by
  have checked : v40_3 = mixPlain v39_3 v39_2 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 2 v39_3 v39_2 h39_3 h39_2
def v40_4 : ℕ := eval% (mixPlain v39_4 v39_3 (wt 39))
theorem h40_4 : CellOK wt 40 4 v40_4 := by
  have checked : v40_4 = mixPlain v39_4 v39_3 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 3 v39_4 v39_3 h39_4 h39_3
def v40_5 : ℕ := eval% (mixPlain v39_5 v39_4 (wt 39))
theorem h40_5 : CellOK wt 40 5 v40_5 := by
  have checked : v40_5 = mixPlain v39_5 v39_4 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 4 v39_5 v39_4 h39_5 h39_4
def v40_6 : ℕ := eval% (mixPlain v39_6 v39_5 (wt 39))
theorem h40_6 : CellOK wt 40 6 v40_6 := by
  have checked : v40_6 = mixPlain v39_6 v39_5 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 5 v39_6 v39_5 h39_6 h39_5
def v40_7 : ℕ := eval% (mixPlain v39_7 v39_6 (wt 39))
theorem h40_7 : CellOK wt 40 7 v40_7 := by
  have checked : v40_7 = mixPlain v39_7 v39_6 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 6 v39_7 v39_6 h39_7 h39_6
def v40_8 : ℕ := eval% (mixPlain v39_8 v39_7 (wt 39))
theorem h40_8 : CellOK wt 40 8 v40_8 := by
  have checked : v40_8 = mixPlain v39_8 v39_7 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 7 v39_8 v39_7 h39_8 h39_7
def v40_9 : ℕ := eval% (mixPlain v39_9 v39_8 (wt 39))
theorem h40_9 : CellOK wt 40 9 v40_9 := by
  have checked : v40_9 = mixPlain v39_9 v39_8 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 8 v39_9 v39_8 h39_9 h39_8
def v40_10 : ℕ := eval% (mixPlain v39_10 v39_9 (wt 39))
theorem h40_10 : CellOK wt 40 10 v40_10 := by
  have checked : v40_10 = mixPlain v39_10 v39_9 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 9 v39_10 v39_9 h39_10 h39_9
def v40_11 : ℕ := eval% (mixPlain v39_11 v39_10 (wt 39))
theorem h40_11 : CellOK wt 40 11 v40_11 := by
  have checked : v40_11 = mixPlain v39_11 v39_10 (wt 39) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 39 10 v39_11 v39_10 h39_11 h39_10

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v41_1 := mixPlain v40_1 1 (wt 40)
theorem h41_1 : CellOK wt 41 1 v41_1 := cell_step_plain wt 40 0 v40_1 1 h40_1 (cell_unit wt 40)
def v41_2 := mixPlain v40_2 v40_1 (wt 40)
theorem h41_2 : CellOK wt 41 2 v41_2 := cell_step_plain wt 40 1 v40_2 v40_1 h40_2 h40_1
def v41_3 := mixPlain v40_3 v40_2 (wt 40)
theorem h41_3 : CellOK wt 41 3 v41_3 := cell_step_plain wt 40 2 v40_3 v40_2 h40_3 h40_2
def v41_4 := mixPlain v40_4 v40_3 (wt 40)
theorem h41_4 : CellOK wt 41 4 v41_4 := cell_step_plain wt 40 3 v40_4 v40_3 h40_4 h40_3
def v41_5 := mixPlain v40_5 v40_4 (wt 40)
theorem h41_5 : CellOK wt 41 5 v41_5 := cell_step_plain wt 40 4 v40_5 v40_4 h40_5 h40_4
def v41_6 := mixPlain v40_6 v40_5 (wt 40)
theorem h41_6 : CellOK wt 41 6 v41_6 := cell_step_plain wt 40 5 v40_6 v40_5 h40_6 h40_5
def v41_7 := mixPlain v40_7 v40_6 (wt 40)
theorem h41_7 : CellOK wt 41 7 v41_7 := cell_step_plain wt 40 6 v40_7 v40_6 h40_7 h40_6
def v41_8 := mixPlain v40_8 v40_7 (wt 40)
theorem h41_8 : CellOK wt 41 8 v41_8 := cell_step_plain wt 40 7 v40_8 v40_7 h40_8 h40_7
def v41_9 := mixPlain v40_9 v40_8 (wt 40)
theorem h41_9 : CellOK wt 41 9 v41_9 := cell_step_plain wt 40 8 v40_9 v40_8 h40_9 h40_8
def v41_10 := mixPlain v40_10 v40_9 (wt 40)
theorem h41_10 : CellOK wt 41 10 v41_10 := cell_step_plain wt 40 9 v40_10 v40_9 h40_10 h40_9
def v41_11 := mixPlain v40_11 v40_10 (wt 40)
theorem h41_11 : CellOK wt 41 11 v41_11 := cell_step_plain wt 40 10 v40_11 v40_10 h40_11 h40_10
def v42_1 : ℕ := eval% (mixPlain v41_1 1 (wt 41))
theorem h42_1 : CellOK wt 42 1 v42_1 := by
  have checked : v42_1 = mixPlain v41_1 1 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 0 v41_1 1 h41_1 (cell_unit wt 41)
def v42_2 : ℕ := eval% (mixPlain v41_2 v41_1 (wt 41))
theorem h42_2 : CellOK wt 42 2 v42_2 := by
  have checked : v42_2 = mixPlain v41_2 v41_1 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 1 v41_2 v41_1 h41_2 h41_1
def v42_3 : ℕ := eval% (mixPlain v41_3 v41_2 (wt 41))
theorem h42_3 : CellOK wt 42 3 v42_3 := by
  have checked : v42_3 = mixPlain v41_3 v41_2 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 2 v41_3 v41_2 h41_3 h41_2
def v42_4 : ℕ := eval% (mixPlain v41_4 v41_3 (wt 41))
theorem h42_4 : CellOK wt 42 4 v42_4 := by
  have checked : v42_4 = mixPlain v41_4 v41_3 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 3 v41_4 v41_3 h41_4 h41_3
def v42_5 : ℕ := eval% (mixPlain v41_5 v41_4 (wt 41))
theorem h42_5 : CellOK wt 42 5 v42_5 := by
  have checked : v42_5 = mixPlain v41_5 v41_4 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 4 v41_5 v41_4 h41_5 h41_4
def v42_6 : ℕ := eval% (mixPlain v41_6 v41_5 (wt 41))
theorem h42_6 : CellOK wt 42 6 v42_6 := by
  have checked : v42_6 = mixPlain v41_6 v41_5 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 5 v41_6 v41_5 h41_6 h41_5
def v42_7 : ℕ := eval% (mixPlain v41_7 v41_6 (wt 41))
theorem h42_7 : CellOK wt 42 7 v42_7 := by
  have checked : v42_7 = mixPlain v41_7 v41_6 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 6 v41_7 v41_6 h41_7 h41_6
def v42_8 : ℕ := eval% (mixPlain v41_8 v41_7 (wt 41))
theorem h42_8 : CellOK wt 42 8 v42_8 := by
  have checked : v42_8 = mixPlain v41_8 v41_7 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 7 v41_8 v41_7 h41_8 h41_7
def v42_9 : ℕ := eval% (mixPlain v41_9 v41_8 (wt 41))
theorem h42_9 : CellOK wt 42 9 v42_9 := by
  have checked : v42_9 = mixPlain v41_9 v41_8 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 8 v41_9 v41_8 h41_9 h41_8
def v42_10 : ℕ := eval% (mixPlain v41_10 v41_9 (wt 41))
theorem h42_10 : CellOK wt 42 10 v42_10 := by
  have checked : v42_10 = mixPlain v41_10 v41_9 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 9 v41_10 v41_9 h41_10 h41_9
def v42_11 : ℕ := eval% (mixPlain v41_11 v41_10 (wt 41))
theorem h42_11 : CellOK wt 42 11 v42_11 := by
  have checked : v42_11 = mixPlain v41_11 v41_10 (wt 41) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 41 10 v41_11 v41_10 h41_11 h41_10

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v43_1 := mixPlain v42_1 1 (wt 42)
theorem h43_1 : CellOK wt 43 1 v43_1 := cell_step_plain wt 42 0 v42_1 1 h42_1 (cell_unit wt 42)
def v43_2 := mixPlain v42_2 v42_1 (wt 42)
theorem h43_2 : CellOK wt 43 2 v43_2 := cell_step_plain wt 42 1 v42_2 v42_1 h42_2 h42_1
def v43_3 := mixPlain v42_3 v42_2 (wt 42)
theorem h43_3 : CellOK wt 43 3 v43_3 := cell_step_plain wt 42 2 v42_3 v42_2 h42_3 h42_2
def v43_4 := mixPlain v42_4 v42_3 (wt 42)
theorem h43_4 : CellOK wt 43 4 v43_4 := cell_step_plain wt 42 3 v42_4 v42_3 h42_4 h42_3
def v43_5 := mixPlain v42_5 v42_4 (wt 42)
theorem h43_5 : CellOK wt 43 5 v43_5 := cell_step_plain wt 42 4 v42_5 v42_4 h42_5 h42_4
def v43_6 := mixPlain v42_6 v42_5 (wt 42)
theorem h43_6 : CellOK wt 43 6 v43_6 := cell_step_plain wt 42 5 v42_6 v42_5 h42_6 h42_5
def v43_7 := mixPlain v42_7 v42_6 (wt 42)
theorem h43_7 : CellOK wt 43 7 v43_7 := cell_step_plain wt 42 6 v42_7 v42_6 h42_7 h42_6
def v43_8 := mixPlain v42_8 v42_7 (wt 42)
theorem h43_8 : CellOK wt 43 8 v43_8 := cell_step_plain wt 42 7 v42_8 v42_7 h42_8 h42_7
def v43_9 := mixPlain v42_9 v42_8 (wt 42)
theorem h43_9 : CellOK wt 43 9 v43_9 := cell_step_plain wt 42 8 v42_9 v42_8 h42_9 h42_8
def v43_10 := mixPlain v42_10 v42_9 (wt 42)
theorem h43_10 : CellOK wt 43 10 v43_10 := cell_step_plain wt 42 9 v42_10 v42_9 h42_10 h42_9
def v43_11 := mixPlain v42_11 v42_10 (wt 42)
theorem h43_11 : CellOK wt 43 11 v43_11 := cell_step_plain wt 42 10 v42_11 v42_10 h42_11 h42_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_43_11_1796974 : Good wt ⟨43,11,1796974,30358099⟩ := cell_band h43_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v44_1 : ℕ := eval% (mixPlain v43_1 1 (wt 43))
theorem h44_1 : CellOK wt 44 1 v44_1 := by
  have checked : v44_1 = mixPlain v43_1 1 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 0 v43_1 1 h43_1 (cell_unit wt 43)
def v44_2 : ℕ := eval% (mixPlain v43_2 v43_1 (wt 43))
theorem h44_2 : CellOK wt 44 2 v44_2 := by
  have checked : v44_2 = mixPlain v43_2 v43_1 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 1 v43_2 v43_1 h43_2 h43_1
def v44_3 : ℕ := eval% (mixPlain v43_3 v43_2 (wt 43))
theorem h44_3 : CellOK wt 44 3 v44_3 := by
  have checked : v44_3 = mixPlain v43_3 v43_2 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 2 v43_3 v43_2 h43_3 h43_2
def v44_4 : ℕ := eval% (mixPlain v43_4 v43_3 (wt 43))
theorem h44_4 : CellOK wt 44 4 v44_4 := by
  have checked : v44_4 = mixPlain v43_4 v43_3 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 3 v43_4 v43_3 h43_4 h43_3
def v44_5 : ℕ := eval% (mixPlain v43_5 v43_4 (wt 43))
theorem h44_5 : CellOK wt 44 5 v44_5 := by
  have checked : v44_5 = mixPlain v43_5 v43_4 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 4 v43_5 v43_4 h43_5 h43_4
def v44_6 : ℕ := eval% (mixPlain v43_6 v43_5 (wt 43))
theorem h44_6 : CellOK wt 44 6 v44_6 := by
  have checked : v44_6 = mixPlain v43_6 v43_5 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 5 v43_6 v43_5 h43_6 h43_5
def v44_7 : ℕ := eval% (mixPlain v43_7 v43_6 (wt 43))
theorem h44_7 : CellOK wt 44 7 v44_7 := by
  have checked : v44_7 = mixPlain v43_7 v43_6 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 6 v43_7 v43_6 h43_7 h43_6
def v44_8 : ℕ := eval% (mixPlain v43_8 v43_7 (wt 43))
theorem h44_8 : CellOK wt 44 8 v44_8 := by
  have checked : v44_8 = mixPlain v43_8 v43_7 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 7 v43_8 v43_7 h43_8 h43_7
def v44_9 : ℕ := eval% (mixPlain v43_9 v43_8 (wt 43))
theorem h44_9 : CellOK wt 44 9 v44_9 := by
  have checked : v44_9 = mixPlain v43_9 v43_8 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 8 v43_9 v43_8 h43_9 h43_8
def v44_10 : ℕ := eval% (mixPlain v43_10 v43_9 (wt 43))
theorem h44_10 : CellOK wt 44 10 v44_10 := by
  have checked : v44_10 = mixPlain v43_10 v43_9 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 9 v43_10 v43_9 h43_10 h43_9
def v44_11 : ℕ := eval% (mixPlain v43_11 v43_10 (wt 43))
theorem h44_11 : CellOK wt 44 11 v44_11 := by
  have checked : v44_11 = mixPlain v43_11 v43_10 (wt 43) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 43 10 v43_11 v43_10 h43_11 h43_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_44_11_1796974 : Good wt ⟨44,11,1796974,34583004⟩ := cell_band h44_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v45_1 := mixPlain v44_1 1 (wt 44)
theorem h45_1 : CellOK wt 45 1 v45_1 := cell_step_plain wt 44 0 v44_1 1 h44_1 (cell_unit wt 44)
def v45_2 := mixPlain v44_2 v44_1 (wt 44)
theorem h45_2 : CellOK wt 45 2 v45_2 := cell_step_plain wt 44 1 v44_2 v44_1 h44_2 h44_1
def v45_3 := mixPlain v44_3 v44_2 (wt 44)
theorem h45_3 : CellOK wt 45 3 v45_3 := cell_step_plain wt 44 2 v44_3 v44_2 h44_3 h44_2
def v45_4 := mixPlain v44_4 v44_3 (wt 44)
theorem h45_4 : CellOK wt 45 4 v45_4 := cell_step_plain wt 44 3 v44_4 v44_3 h44_4 h44_3
def v45_5 := mixPlain v44_5 v44_4 (wt 44)
theorem h45_5 : CellOK wt 45 5 v45_5 := cell_step_plain wt 44 4 v44_5 v44_4 h44_5 h44_4
def v45_6 := mixPlain v44_6 v44_5 (wt 44)
theorem h45_6 : CellOK wt 45 6 v45_6 := cell_step_plain wt 44 5 v44_6 v44_5 h44_6 h44_5
def v45_7 := mixPlain v44_7 v44_6 (wt 44)
theorem h45_7 : CellOK wt 45 7 v45_7 := cell_step_plain wt 44 6 v44_7 v44_6 h44_7 h44_6
def v45_8 := mixPlain v44_8 v44_7 (wt 44)
theorem h45_8 : CellOK wt 45 8 v45_8 := cell_step_plain wt 44 7 v44_8 v44_7 h44_8 h44_7
def v45_9 := mixPlain v44_9 v44_8 (wt 44)
theorem h45_9 : CellOK wt 45 9 v45_9 := cell_step_plain wt 44 8 v44_9 v44_8 h44_9 h44_8
def v45_10 := mixPlain v44_10 v44_9 (wt 44)
theorem h45_10 : CellOK wt 45 10 v45_10 := cell_step_plain wt 44 9 v44_10 v44_9 h44_10 h44_9
def v45_11 := mixPlain v44_11 v44_10 (wt 44)
theorem h45_11 : CellOK wt 45 11 v45_11 := cell_step_plain wt 44 10 v44_11 v44_10 h44_11 h44_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_45_11_1796974 : Good wt ⟨45,11,1796974,39810330⟩ := cell_band h45_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v46_1 : ℕ := eval% (mixPlain v45_1 1 (wt 45))
theorem h46_1 : CellOK wt 46 1 v46_1 := by
  have checked : v46_1 = mixPlain v45_1 1 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 0 v45_1 1 h45_1 (cell_unit wt 45)
def v46_2 : ℕ := eval% (mixPlain v45_2 v45_1 (wt 45))
theorem h46_2 : CellOK wt 46 2 v46_2 := by
  have checked : v46_2 = mixPlain v45_2 v45_1 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 1 v45_2 v45_1 h45_2 h45_1
def v46_3 : ℕ := eval% (mixPlain v45_3 v45_2 (wt 45))
theorem h46_3 : CellOK wt 46 3 v46_3 := by
  have checked : v46_3 = mixPlain v45_3 v45_2 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 2 v45_3 v45_2 h45_3 h45_2
def v46_4 : ℕ := eval% (mixPlain v45_4 v45_3 (wt 45))
theorem h46_4 : CellOK wt 46 4 v46_4 := by
  have checked : v46_4 = mixPlain v45_4 v45_3 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 3 v45_4 v45_3 h45_4 h45_3
def v46_5 : ℕ := eval% (mixPlain v45_5 v45_4 (wt 45))
theorem h46_5 : CellOK wt 46 5 v46_5 := by
  have checked : v46_5 = mixPlain v45_5 v45_4 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 4 v45_5 v45_4 h45_5 h45_4
def v46_6 : ℕ := eval% (mixPlain v45_6 v45_5 (wt 45))
theorem h46_6 : CellOK wt 46 6 v46_6 := by
  have checked : v46_6 = mixPlain v45_6 v45_5 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 5 v45_6 v45_5 h45_6 h45_5
def v46_7 : ℕ := eval% (mixPlain v45_7 v45_6 (wt 45))
theorem h46_7 : CellOK wt 46 7 v46_7 := by
  have checked : v46_7 = mixPlain v45_7 v45_6 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 6 v45_7 v45_6 h45_7 h45_6
def v46_8 : ℕ := eval% (mixPlain v45_8 v45_7 (wt 45))
theorem h46_8 : CellOK wt 46 8 v46_8 := by
  have checked : v46_8 = mixPlain v45_8 v45_7 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 7 v45_8 v45_7 h45_8 h45_7
def v46_9 : ℕ := eval% (mixPlain v45_9 v45_8 (wt 45))
theorem h46_9 : CellOK wt 46 9 v46_9 := by
  have checked : v46_9 = mixPlain v45_9 v45_8 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 8 v45_9 v45_8 h45_9 h45_8
def v46_10 : ℕ := eval% (mixPlain v45_10 v45_9 (wt 45))
theorem h46_10 : CellOK wt 46 10 v46_10 := by
  have checked : v46_10 = mixPlain v45_10 v45_9 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 9 v45_10 v45_9 h45_10 h45_9
def v46_11 : ℕ := eval% (mixPlain v45_11 v45_10 (wt 45))
theorem h46_11 : CellOK wt 46 11 v46_11 := by
  have checked : v46_11 = mixPlain v45_11 v45_10 (wt 45) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 45 10 v45_11 v45_10 h45_11 h45_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_46_11_1796974 : Good wt ⟨46,11,1796974,44440981⟩ := cell_band h46_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v47_1 := mixPlain v46_1 1 (wt 46)
theorem h47_1 : CellOK wt 47 1 v47_1 := cell_step_plain wt 46 0 v46_1 1 h46_1 (cell_unit wt 46)
def v47_2 := mixPlain v46_2 v46_1 (wt 46)
theorem h47_2 : CellOK wt 47 2 v47_2 := cell_step_plain wt 46 1 v46_2 v46_1 h46_2 h46_1
def v47_3 := mixPlain v46_3 v46_2 (wt 46)
theorem h47_3 : CellOK wt 47 3 v47_3 := cell_step_plain wt 46 2 v46_3 v46_2 h46_3 h46_2
def v47_4 := mixPlain v46_4 v46_3 (wt 46)
theorem h47_4 : CellOK wt 47 4 v47_4 := cell_step_plain wt 46 3 v46_4 v46_3 h46_4 h46_3
def v47_5 := mixPlain v46_5 v46_4 (wt 46)
theorem h47_5 : CellOK wt 47 5 v47_5 := cell_step_plain wt 46 4 v46_5 v46_4 h46_5 h46_4
def v47_6 := mixPlain v46_6 v46_5 (wt 46)
theorem h47_6 : CellOK wt 47 6 v47_6 := cell_step_plain wt 46 5 v46_6 v46_5 h46_6 h46_5
def v47_7 := mixPlain v46_7 v46_6 (wt 46)
theorem h47_7 : CellOK wt 47 7 v47_7 := cell_step_plain wt 46 6 v46_7 v46_6 h46_7 h46_6
def v47_8 := mixPlain v46_8 v46_7 (wt 46)
theorem h47_8 : CellOK wt 47 8 v47_8 := cell_step_plain wt 46 7 v46_8 v46_7 h46_8 h46_7
def v47_9 := mixPlain v46_9 v46_8 (wt 46)
theorem h47_9 : CellOK wt 47 9 v47_9 := cell_step_plain wt 46 8 v46_9 v46_8 h46_9 h46_8
def v47_10 := mixPlain v46_10 v46_9 (wt 46)
theorem h47_10 : CellOK wt 47 10 v47_10 := cell_step_plain wt 46 9 v46_10 v46_9 h46_10 h46_9
def v47_11 := mixPlain v46_11 v46_10 (wt 46)
theorem h47_11 : CellOK wt 47 11 v47_11 := cell_step_plain wt 46 10 v46_11 v46_10 h46_11 h46_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_47_11_1796974 : Good wt ⟨47,11,1796974,50498699⟩ := cell_band h47_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v48_1 : ℕ := eval% (mixPlain v47_1 1 (wt 47))
theorem h48_1 : CellOK wt 48 1 v48_1 := by
  have checked : v48_1 = mixPlain v47_1 1 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 0 v47_1 1 h47_1 (cell_unit wt 47)
def v48_2 : ℕ := eval% (mixPlain v47_2 v47_1 (wt 47))
theorem h48_2 : CellOK wt 48 2 v48_2 := by
  have checked : v48_2 = mixPlain v47_2 v47_1 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 1 v47_2 v47_1 h47_2 h47_1
def v48_3 : ℕ := eval% (mixPlain v47_3 v47_2 (wt 47))
theorem h48_3 : CellOK wt 48 3 v48_3 := by
  have checked : v48_3 = mixPlain v47_3 v47_2 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 2 v47_3 v47_2 h47_3 h47_2
def v48_4 : ℕ := eval% (mixPlain v47_4 v47_3 (wt 47))
theorem h48_4 : CellOK wt 48 4 v48_4 := by
  have checked : v48_4 = mixPlain v47_4 v47_3 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 3 v47_4 v47_3 h47_4 h47_3
def v48_5 : ℕ := eval% (mixPlain v47_5 v47_4 (wt 47))
theorem h48_5 : CellOK wt 48 5 v48_5 := by
  have checked : v48_5 = mixPlain v47_5 v47_4 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 4 v47_5 v47_4 h47_5 h47_4
def v48_6 : ℕ := eval% (mixPlain v47_6 v47_5 (wt 47))
theorem h48_6 : CellOK wt 48 6 v48_6 := by
  have checked : v48_6 = mixPlain v47_6 v47_5 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 5 v47_6 v47_5 h47_6 h47_5
def v48_7 : ℕ := eval% (mixPlain v47_7 v47_6 (wt 47))
theorem h48_7 : CellOK wt 48 7 v48_7 := by
  have checked : v48_7 = mixPlain v47_7 v47_6 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 6 v47_7 v47_6 h47_7 h47_6
def v48_8 : ℕ := eval% (mixPlain v47_8 v47_7 (wt 47))
theorem h48_8 : CellOK wt 48 8 v48_8 := by
  have checked : v48_8 = mixPlain v47_8 v47_7 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 7 v47_8 v47_7 h47_8 h47_7
def v48_9 : ℕ := eval% (mixPlain v47_9 v47_8 (wt 47))
theorem h48_9 : CellOK wt 48 9 v48_9 := by
  have checked : v48_9 = mixPlain v47_9 v47_8 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 8 v47_9 v47_8 h47_9 h47_8
def v48_10 : ℕ := eval% (mixPlain v47_10 v47_9 (wt 47))
theorem h48_10 : CellOK wt 48 10 v48_10 := by
  have checked : v48_10 = mixPlain v47_10 v47_9 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 9 v47_10 v47_9 h47_10 h47_9
def v48_11 : ℕ := eval% (mixPlain v47_11 v47_10 (wt 47))
theorem h48_11 : CellOK wt 48 11 v48_11 := by
  have checked : v48_11 = mixPlain v47_11 v47_10 (wt 47) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 47 10 v47_11 v47_10 h47_11 h47_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_48_11_1796974 : Good wt ⟨48,11,1796974,56131326⟩ := cell_band h48_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v49_1 := mixPlain v48_1 1 (wt 48)
theorem h49_1 : CellOK wt 49 1 v49_1 := cell_step_plain wt 48 0 v48_1 1 h48_1 (cell_unit wt 48)
def v49_2 := mixPlain v48_2 v48_1 (wt 48)
theorem h49_2 : CellOK wt 49 2 v49_2 := cell_step_plain wt 48 1 v48_2 v48_1 h48_2 h48_1
def v49_3 := mixPlain v48_3 v48_2 (wt 48)
theorem h49_3 : CellOK wt 49 3 v49_3 := cell_step_plain wt 48 2 v48_3 v48_2 h48_3 h48_2
def v49_4 := mixPlain v48_4 v48_3 (wt 48)
theorem h49_4 : CellOK wt 49 4 v49_4 := cell_step_plain wt 48 3 v48_4 v48_3 h48_4 h48_3
def v49_5 := mixPlain v48_5 v48_4 (wt 48)
theorem h49_5 : CellOK wt 49 5 v49_5 := cell_step_plain wt 48 4 v48_5 v48_4 h48_5 h48_4
def v49_6 := mixPlain v48_6 v48_5 (wt 48)
theorem h49_6 : CellOK wt 49 6 v49_6 := cell_step_plain wt 48 5 v48_6 v48_5 h48_6 h48_5
def v49_7 := mixPlain v48_7 v48_6 (wt 48)
theorem h49_7 : CellOK wt 49 7 v49_7 := cell_step_plain wt 48 6 v48_7 v48_6 h48_7 h48_6
def v49_8 := mixPlain v48_8 v48_7 (wt 48)
theorem h49_8 : CellOK wt 49 8 v49_8 := cell_step_plain wt 48 7 v48_8 v48_7 h48_8 h48_7
def v49_9 := mixPlain v48_9 v48_8 (wt 48)
theorem h49_9 : CellOK wt 49 9 v49_9 := cell_step_plain wt 48 8 v48_9 v48_8 h48_9 h48_8
def v49_10 := mixPlain v48_10 v48_9 (wt 48)
theorem h49_10 : CellOK wt 49 10 v49_10 := cell_step_plain wt 48 9 v48_10 v48_9 h48_10 h48_9
def v49_11 := mixPlain v48_11 v48_10 (wt 48)
theorem h49_11 : CellOK wt 49 11 v49_11 := cell_step_plain wt 48 10 v48_11 v48_10 h48_11 h48_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_49_11_1796974 : Good wt ⟨49,11,1796974,61674023⟩ := cell_band h49_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v50_1 : ℕ := eval% (mixPlain v49_1 1 (wt 49))
theorem h50_1 : CellOK wt 50 1 v50_1 := by
  have checked : v50_1 = mixPlain v49_1 1 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 0 v49_1 1 h49_1 (cell_unit wt 49)
def v50_2 : ℕ := eval% (mixPlain v49_2 v49_1 (wt 49))
theorem h50_2 : CellOK wt 50 2 v50_2 := by
  have checked : v50_2 = mixPlain v49_2 v49_1 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 1 v49_2 v49_1 h49_2 h49_1
def v50_3 : ℕ := eval% (mixPlain v49_3 v49_2 (wt 49))
theorem h50_3 : CellOK wt 50 3 v50_3 := by
  have checked : v50_3 = mixPlain v49_3 v49_2 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 2 v49_3 v49_2 h49_3 h49_2
def v50_4 : ℕ := eval% (mixPlain v49_4 v49_3 (wt 49))
theorem h50_4 : CellOK wt 50 4 v50_4 := by
  have checked : v50_4 = mixPlain v49_4 v49_3 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 3 v49_4 v49_3 h49_4 h49_3
def v50_5 : ℕ := eval% (mixPlain v49_5 v49_4 (wt 49))
theorem h50_5 : CellOK wt 50 5 v50_5 := by
  have checked : v50_5 = mixPlain v49_5 v49_4 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 4 v49_5 v49_4 h49_5 h49_4
def v50_6 : ℕ := eval% (mixPlain v49_6 v49_5 (wt 49))
theorem h50_6 : CellOK wt 50 6 v50_6 := by
  have checked : v50_6 = mixPlain v49_6 v49_5 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 5 v49_6 v49_5 h49_6 h49_5
def v50_7 : ℕ := eval% (mixPlain v49_7 v49_6 (wt 49))
theorem h50_7 : CellOK wt 50 7 v50_7 := by
  have checked : v50_7 = mixPlain v49_7 v49_6 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 6 v49_7 v49_6 h49_7 h49_6
def v50_8 : ℕ := eval% (mixPlain v49_8 v49_7 (wt 49))
theorem h50_8 : CellOK wt 50 8 v50_8 := by
  have checked : v50_8 = mixPlain v49_8 v49_7 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 7 v49_8 v49_7 h49_8 h49_7
def v50_9 : ℕ := eval% (mixPlain v49_9 v49_8 (wt 49))
theorem h50_9 : CellOK wt 50 9 v50_9 := by
  have checked : v50_9 = mixPlain v49_9 v49_8 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 8 v49_9 v49_8 h49_9 h49_8
def v50_10 : ℕ := eval% (mixPlain v49_10 v49_9 (wt 49))
theorem h50_10 : CellOK wt 50 10 v50_10 := by
  have checked : v50_10 = mixPlain v49_10 v49_9 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 9 v49_10 v49_9 h49_10 h49_9
def v50_11 : ℕ := eval% (mixPlain v49_11 v49_10 (wt 49))
theorem h50_11 : CellOK wt 50 11 v50_11 := by
  have checked : v50_11 = mixPlain v49_11 v49_10 (wt 49) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 49 10 v49_11 v49_10 h49_11 h49_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_50_11_1796974 : Good wt ⟨50,11,1796974,68253019⟩ := cell_band h50_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v51_1 := mixPlain v50_1 1 (wt 50)
theorem h51_1 : CellOK wt 51 1 v51_1 := cell_step_plain wt 50 0 v50_1 1 h50_1 (cell_unit wt 50)
def v51_2 := mixPlain v50_2 v50_1 (wt 50)
theorem h51_2 : CellOK wt 51 2 v51_2 := cell_step_plain wt 50 1 v50_2 v50_1 h50_2 h50_1
def v51_3 := mixPlain v50_3 v50_2 (wt 50)
theorem h51_3 : CellOK wt 51 3 v51_3 := cell_step_plain wt 50 2 v50_3 v50_2 h50_3 h50_2
def v51_4 := mixPlain v50_4 v50_3 (wt 50)
theorem h51_4 : CellOK wt 51 4 v51_4 := cell_step_plain wt 50 3 v50_4 v50_3 h50_4 h50_3
def v51_5 := mixPlain v50_5 v50_4 (wt 50)
theorem h51_5 : CellOK wt 51 5 v51_5 := cell_step_plain wt 50 4 v50_5 v50_4 h50_5 h50_4
def v51_6 := mixPlain v50_6 v50_5 (wt 50)
theorem h51_6 : CellOK wt 51 6 v51_6 := cell_step_plain wt 50 5 v50_6 v50_5 h50_6 h50_5
def v51_7 := mixPlain v50_7 v50_6 (wt 50)
theorem h51_7 : CellOK wt 51 7 v51_7 := cell_step_plain wt 50 6 v50_7 v50_6 h50_7 h50_6
def v51_8 := mixPlain v50_8 v50_7 (wt 50)
theorem h51_8 : CellOK wt 51 8 v51_8 := cell_step_plain wt 50 7 v50_8 v50_7 h50_8 h50_7
def v51_9 := mixPlain v50_9 v50_8 (wt 50)
theorem h51_9 : CellOK wt 51 9 v51_9 := cell_step_plain wt 50 8 v50_9 v50_8 h50_9 h50_8
def v51_10 := mixPlain v50_10 v50_9 (wt 50)
theorem h51_10 : CellOK wt 51 10 v51_10 := cell_step_plain wt 50 9 v50_10 v50_9 h50_10 h50_9
def v51_11 := mixPlain v50_11 v50_10 (wt 50)
theorem h51_11 : CellOK wt 51 11 v51_11 := cell_step_plain wt 50 10 v50_11 v50_10 h50_11 h50_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_51_11_1796974 : Good wt ⟨51,11,1796974,75850871⟩ := cell_band h51_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v52_1 : ℕ := eval% (mixPlain v51_1 1 (wt 51))
theorem h52_1 : CellOK wt 52 1 v52_1 := by
  have checked : v52_1 = mixPlain v51_1 1 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 0 v51_1 1 h51_1 (cell_unit wt 51)
def v52_2 : ℕ := eval% (mixPlain v51_2 v51_1 (wt 51))
theorem h52_2 : CellOK wt 52 2 v52_2 := by
  have checked : v52_2 = mixPlain v51_2 v51_1 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 1 v51_2 v51_1 h51_2 h51_1
def v52_3 : ℕ := eval% (mixPlain v51_3 v51_2 (wt 51))
theorem h52_3 : CellOK wt 52 3 v52_3 := by
  have checked : v52_3 = mixPlain v51_3 v51_2 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 2 v51_3 v51_2 h51_3 h51_2
def v52_4 : ℕ := eval% (mixPlain v51_4 v51_3 (wt 51))
theorem h52_4 : CellOK wt 52 4 v52_4 := by
  have checked : v52_4 = mixPlain v51_4 v51_3 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 3 v51_4 v51_3 h51_4 h51_3
def v52_5 : ℕ := eval% (mixPlain v51_5 v51_4 (wt 51))
theorem h52_5 : CellOK wt 52 5 v52_5 := by
  have checked : v52_5 = mixPlain v51_5 v51_4 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 4 v51_5 v51_4 h51_5 h51_4
def v52_6 : ℕ := eval% (mixPlain v51_6 v51_5 (wt 51))
theorem h52_6 : CellOK wt 52 6 v52_6 := by
  have checked : v52_6 = mixPlain v51_6 v51_5 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 5 v51_6 v51_5 h51_6 h51_5
def v52_7 : ℕ := eval% (mixPlain v51_7 v51_6 (wt 51))
theorem h52_7 : CellOK wt 52 7 v52_7 := by
  have checked : v52_7 = mixPlain v51_7 v51_6 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 6 v51_7 v51_6 h51_7 h51_6
def v52_8 : ℕ := eval% (mixPlain v51_8 v51_7 (wt 51))
theorem h52_8 : CellOK wt 52 8 v52_8 := by
  have checked : v52_8 = mixPlain v51_8 v51_7 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 7 v51_8 v51_7 h51_8 h51_7
def v52_9 : ℕ := eval% (mixPlain v51_9 v51_8 (wt 51))
theorem h52_9 : CellOK wt 52 9 v52_9 := by
  have checked : v52_9 = mixPlain v51_9 v51_8 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 8 v51_9 v51_8 h51_9 h51_8
def v52_10 : ℕ := eval% (mixPlain v51_10 v51_9 (wt 51))
theorem h52_10 : CellOK wt 52 10 v52_10 := by
  have checked : v52_10 = mixPlain v51_10 v51_9 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 9 v51_10 v51_9 h51_10 h51_9
def v52_11 : ℕ := eval% (mixPlain v51_11 v51_10 (wt 51))
theorem h52_11 : CellOK wt 52 11 v52_11 := by
  have checked : v52_11 = mixPlain v51_11 v51_10 (wt 51) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 51 10 v51_11 v51_10 h51_11 h51_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_52_11_1796974 : Good wt ⟨52,11,1796974,82183027⟩ := cell_band h52_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v53_1 := mixPlain v52_1 1 (wt 52)
theorem h53_1 : CellOK wt 53 1 v53_1 := cell_step_plain wt 52 0 v52_1 1 h52_1 (cell_unit wt 52)
def v53_2 := mixPlain v52_2 v52_1 (wt 52)
theorem h53_2 : CellOK wt 53 2 v53_2 := cell_step_plain wt 52 1 v52_2 v52_1 h52_2 h52_1
def v53_3 := mixPlain v52_3 v52_2 (wt 52)
theorem h53_3 : CellOK wt 53 3 v53_3 := cell_step_plain wt 52 2 v52_3 v52_2 h52_3 h52_2
def v53_4 := mixPlain v52_4 v52_3 (wt 52)
theorem h53_4 : CellOK wt 53 4 v53_4 := cell_step_plain wt 52 3 v52_4 v52_3 h52_4 h52_3
def v53_5 := mixPlain v52_5 v52_4 (wt 52)
theorem h53_5 : CellOK wt 53 5 v53_5 := cell_step_plain wt 52 4 v52_5 v52_4 h52_5 h52_4
def v53_6 := mixPlain v52_6 v52_5 (wt 52)
theorem h53_6 : CellOK wt 53 6 v53_6 := cell_step_plain wt 52 5 v52_6 v52_5 h52_6 h52_5
def v53_7 := mixPlain v52_7 v52_6 (wt 52)
theorem h53_7 : CellOK wt 53 7 v53_7 := cell_step_plain wt 52 6 v52_7 v52_6 h52_7 h52_6
def v53_8 := mixPlain v52_8 v52_7 (wt 52)
theorem h53_8 : CellOK wt 53 8 v53_8 := cell_step_plain wt 52 7 v52_8 v52_7 h52_8 h52_7
def v53_9 := mixPlain v52_9 v52_8 (wt 52)
theorem h53_9 : CellOK wt 53 9 v53_9 := cell_step_plain wt 52 8 v52_9 v52_8 h52_9 h52_8
def v53_10 := mixPlain v52_10 v52_9 (wt 52)
theorem h53_10 : CellOK wt 53 10 v53_10 := cell_step_plain wt 52 9 v52_10 v52_9 h52_10 h52_9
def v53_11 := mixPlain v52_11 v52_10 (wt 52)
theorem h53_11 : CellOK wt 53 11 v53_11 := cell_step_plain wt 52 10 v52_11 v52_10 h52_11 h52_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_53_11_1796974 : Good wt ⟨53,11,1796974,93053469⟩ := cell_band h53_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v54_1 : ℕ := eval% (mixPlain v53_1 1 (wt 53))
theorem h54_1 : CellOK wt 54 1 v54_1 := by
  have checked : v54_1 = mixPlain v53_1 1 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 0 v53_1 1 h53_1 (cell_unit wt 53)
def v54_2 : ℕ := eval% (mixPlain v53_2 v53_1 (wt 53))
theorem h54_2 : CellOK wt 54 2 v54_2 := by
  have checked : v54_2 = mixPlain v53_2 v53_1 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 1 v53_2 v53_1 h53_2 h53_1
def v54_3 : ℕ := eval% (mixPlain v53_3 v53_2 (wt 53))
theorem h54_3 : CellOK wt 54 3 v54_3 := by
  have checked : v54_3 = mixPlain v53_3 v53_2 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 2 v53_3 v53_2 h53_3 h53_2
def v54_4 : ℕ := eval% (mixPlain v53_4 v53_3 (wt 53))
theorem h54_4 : CellOK wt 54 4 v54_4 := by
  have checked : v54_4 = mixPlain v53_4 v53_3 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 3 v53_4 v53_3 h53_4 h53_3
def v54_5 : ℕ := eval% (mixPlain v53_5 v53_4 (wt 53))
theorem h54_5 : CellOK wt 54 5 v54_5 := by
  have checked : v54_5 = mixPlain v53_5 v53_4 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 4 v53_5 v53_4 h53_5 h53_4
def v54_6 : ℕ := eval% (mixPlain v53_6 v53_5 (wt 53))
theorem h54_6 : CellOK wt 54 6 v54_6 := by
  have checked : v54_6 = mixPlain v53_6 v53_5 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 5 v53_6 v53_5 h53_6 h53_5
def v54_7 : ℕ := eval% (mixPlain v53_7 v53_6 (wt 53))
theorem h54_7 : CellOK wt 54 7 v54_7 := by
  have checked : v54_7 = mixPlain v53_7 v53_6 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 6 v53_7 v53_6 h53_7 h53_6
def v54_8 : ℕ := eval% (mixPlain v53_8 v53_7 (wt 53))
theorem h54_8 : CellOK wt 54 8 v54_8 := by
  have checked : v54_8 = mixPlain v53_8 v53_7 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 7 v53_8 v53_7 h53_8 h53_7
def v54_9 : ℕ := eval% (mixPlain v53_9 v53_8 (wt 53))
theorem h54_9 : CellOK wt 54 9 v54_9 := by
  have checked : v54_9 = mixPlain v53_9 v53_8 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 8 v53_9 v53_8 h53_9 h53_8
def v54_10 : ℕ := eval% (mixPlain v53_10 v53_9 (wt 53))
theorem h54_10 : CellOK wt 54 10 v54_10 := by
  have checked : v54_10 = mixPlain v53_10 v53_9 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 9 v53_10 v53_9 h53_10 h53_9
def v54_11 : ℕ := eval% (mixPlain v53_11 v53_10 (wt 53))
theorem h54_11 : CellOK wt 54 11 v54_11 := by
  have checked : v54_11 = mixPlain v53_11 v53_10 (wt 53) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 53 10 v53_11 v53_10 h53_11 h53_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_54_11_1796974 : Good wt ⟨54,11,1796974,101673064⟩ := cell_band h54_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v55_1 := clip (mixPlain v54_1 0 (wt 54)) 19818667
theorem h55_1 : CellOK wt 55 1 v55_1 := cell_cut (cell_step_plain wt 54 0 v54_1 0 h54_1 (cell_empty wt 54 0)) 19818667
def v55_2 := mixPlain v54_2 v54_1 (wt 54)
theorem h55_2 : CellOK wt 55 2 v55_2 := cell_step_plain wt 54 1 v54_2 v54_1 h54_2 h54_1
def v55_3 := mixPlain v54_3 v54_2 (wt 54)
theorem h55_3 : CellOK wt 55 3 v55_3 := cell_step_plain wt 54 2 v54_3 v54_2 h54_3 h54_2
def v55_4 := mixPlain v54_4 v54_3 (wt 54)
theorem h55_4 : CellOK wt 55 4 v55_4 := cell_step_plain wt 54 3 v54_4 v54_3 h54_4 h54_3
def v55_5 := mixPlain v54_5 v54_4 (wt 54)
theorem h55_5 : CellOK wt 55 5 v55_5 := cell_step_plain wt 54 4 v54_5 v54_4 h54_5 h54_4
def v55_6 := mixPlain v54_6 v54_5 (wt 54)
theorem h55_6 : CellOK wt 55 6 v55_6 := cell_step_plain wt 54 5 v54_6 v54_5 h54_6 h54_5
def v55_7 := mixPlain v54_7 v54_6 (wt 54)
theorem h55_7 : CellOK wt 55 7 v55_7 := cell_step_plain wt 54 6 v54_7 v54_6 h54_7 h54_6
def v55_8 := mixPlain v54_8 v54_7 (wt 54)
theorem h55_8 : CellOK wt 55 8 v55_8 := cell_step_plain wt 54 7 v54_8 v54_7 h54_8 h54_7
def v55_9 := mixPlain v54_9 v54_8 (wt 54)
theorem h55_9 : CellOK wt 55 9 v55_9 := cell_step_plain wt 54 8 v54_9 v54_8 h54_9 h54_8
def v55_10 := mixPlain v54_10 v54_9 (wt 54)
theorem h55_10 : CellOK wt 55 10 v55_10 := cell_step_plain wt 54 9 v54_10 v54_9 h54_10 h54_9
def v55_11 := mixPlain v54_11 v54_10 (wt 54)
theorem h55_11 : CellOK wt 55 11 v55_11 := cell_step_plain wt 54 10 v54_11 v54_10 h54_11 h54_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_55_11_1796974 : Good wt ⟨55,11,1796974,111416070⟩ := cell_band h55_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v56_1 : ℕ := eval% (clip (mixPlain v55_1 0 (wt 55)) 4357894)
theorem h56_1 : CellOK wt 56 1 v56_1 := by
  have checked : v56_1 = clip (mixPlain v55_1 0 (wt 55)) 4357894 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 55 0 v55_1 0 h55_1 (cell_empty wt 55 0)) 4357894
def v56_2 : ℕ := eval% (clip (mixPlain v55_2 v55_1 (wt 55)) 44349248)
theorem h56_2 : CellOK wt 56 2 v56_2 := by
  have checked : v56_2 = clip (mixPlain v55_2 v55_1 (wt 55)) 44349248 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 55 1 v55_2 v55_1 h55_2 h55_1) 44349248
def v56_3 : ℕ := eval% (mixPlain v55_3 v55_2 (wt 55))
theorem h56_3 : CellOK wt 56 3 v56_3 := by
  have checked : v56_3 = mixPlain v55_3 v55_2 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 2 v55_3 v55_2 h55_3 h55_2
def v56_4 : ℕ := eval% (mixPlain v55_4 v55_3 (wt 55))
theorem h56_4 : CellOK wt 56 4 v56_4 := by
  have checked : v56_4 = mixPlain v55_4 v55_3 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 3 v55_4 v55_3 h55_4 h55_3
def v56_5 : ℕ := eval% (mixPlain v55_5 v55_4 (wt 55))
theorem h56_5 : CellOK wt 56 5 v56_5 := by
  have checked : v56_5 = mixPlain v55_5 v55_4 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 4 v55_5 v55_4 h55_5 h55_4
def v56_6 : ℕ := eval% (mixPlain v55_6 v55_5 (wt 55))
theorem h56_6 : CellOK wt 56 6 v56_6 := by
  have checked : v56_6 = mixPlain v55_6 v55_5 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 5 v55_6 v55_5 h55_6 h55_5
def v56_7 : ℕ := eval% (mixPlain v55_7 v55_6 (wt 55))
theorem h56_7 : CellOK wt 56 7 v56_7 := by
  have checked : v56_7 = mixPlain v55_7 v55_6 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 6 v55_7 v55_6 h55_7 h55_6
def v56_8 : ℕ := eval% (mixPlain v55_8 v55_7 (wt 55))
theorem h56_8 : CellOK wt 56 8 v56_8 := by
  have checked : v56_8 = mixPlain v55_8 v55_7 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 7 v55_8 v55_7 h55_8 h55_7
def v56_9 : ℕ := eval% (mixPlain v55_9 v55_8 (wt 55))
theorem h56_9 : CellOK wt 56 9 v56_9 := by
  have checked : v56_9 = mixPlain v55_9 v55_8 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 8 v55_9 v55_8 h55_9 h55_8
def v56_10 : ℕ := eval% (mixPlain v55_10 v55_9 (wt 55))
theorem h56_10 : CellOK wt 56 10 v56_10 := by
  have checked : v56_10 = mixPlain v55_10 v55_9 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 9 v55_10 v55_9 h55_10 h55_9
def v56_11 : ℕ := eval% (mixPlain v55_11 v55_10 (wt 55))
theorem h56_11 : CellOK wt 56 11 v56_11 := by
  have checked : v56_11 = mixPlain v55_11 v55_10 (wt 55) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 55 10 v55_11 v55_10 h55_11 h55_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_56_11_1796974 : Good wt ⟨56,11,1796974,120291651⟩ := cell_band h56_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v57_2 := clip (mixPlain v56_2 v56_1 (wt 56)) 30336392
theorem h57_2 : CellOK wt 57 2 v57_2 := cell_cut (cell_step_plain wt 56 1 v56_2 v56_1 h56_2 h56_1) 30336392
def v57_3 := clip (mixPlain v56_3 v56_2 (wt 56)) 70327746
theorem h57_3 : CellOK wt 57 3 v57_3 := cell_cut (cell_step_plain wt 56 2 v56_3 v56_2 h56_3 h56_2) 70327746
def v57_4 := mixPlain v56_4 v56_3 (wt 56)
theorem h57_4 : CellOK wt 57 4 v57_4 := cell_step_plain wt 56 3 v56_4 v56_3 h56_4 h56_3
def v57_5 := mixPlain v56_5 v56_4 (wt 56)
theorem h57_5 : CellOK wt 57 5 v57_5 := cell_step_plain wt 56 4 v56_5 v56_4 h56_5 h56_4
def v57_6 := mixPlain v56_6 v56_5 (wt 56)
theorem h57_6 : CellOK wt 57 6 v57_6 := cell_step_plain wt 56 5 v56_6 v56_5 h56_6 h56_5
def v57_7 := mixPlain v56_7 v56_6 (wt 56)
theorem h57_7 : CellOK wt 57 7 v57_7 := cell_step_plain wt 56 6 v56_7 v56_6 h56_7 h56_6
def v57_8 := mixPlain v56_8 v56_7 (wt 56)
theorem h57_8 : CellOK wt 57 8 v57_8 := cell_step_plain wt 56 7 v56_8 v56_7 h56_8 h56_7
def v57_9 := mixPlain v56_9 v56_8 (wt 56)
theorem h57_9 : CellOK wt 57 9 v57_9 := cell_step_plain wt 56 8 v56_9 v56_8 h56_9 h56_8
def v57_10 := mixPlain v56_10 v56_9 (wt 56)
theorem h57_10 : CellOK wt 57 10 v57_10 := cell_step_plain wt 56 9 v56_10 v56_9 h56_10 h56_9
def v57_11 := mixPlain v56_11 v56_10 (wt 56)
theorem h57_11 : CellOK wt 57 11 v57_11 := cell_step_plain wt 56 10 v56_11 v56_10 h56_11 h56_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_57_11_1796974 : Good wt ⟨57,11,1796974,132000894⟩ := cell_band h57_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v58_2 : ℕ := eval% (clip (mixPlain v57_2 0 (wt 57)) 14987262)
theorem h58_2 : CellOK wt 58 2 v58_2 := by
  have checked : v58_2 = clip (mixPlain v57_2 0 (wt 57)) 14987262 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 57 1 v57_2 0 h57_2 (cell_empty wt 57 1)) 14987262
def v58_3 : ℕ := eval% (clip (mixPlain v57_3 v57_2 (wt 57)) 57062425)
theorem h58_3 : CellOK wt 58 3 v58_3 := by
  have checked : v58_3 = clip (mixPlain v57_3 v57_2 (wt 57)) 57062425 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 57 2 v57_3 v57_2 h57_3 h57_2) 57062425
def v58_4 : ℕ := eval% (clip (mixPlain v57_4 v57_3 (wt 57)) 97053779)
theorem h58_4 : CellOK wt 58 4 v58_4 := by
  have checked : v58_4 = clip (mixPlain v57_4 v57_3 (wt 57)) 97053779 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 57 3 v57_4 v57_3 h57_4 h57_3) 97053779
def v58_5 : ℕ := eval% (mixPlain v57_5 v57_4 (wt 57))
theorem h58_5 : CellOK wt 58 5 v58_5 := by
  have checked : v58_5 = mixPlain v57_5 v57_4 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 4 v57_5 v57_4 h57_5 h57_4
def v58_6 : ℕ := eval% (mixPlain v57_6 v57_5 (wt 57))
theorem h58_6 : CellOK wt 58 6 v58_6 := by
  have checked : v58_6 = mixPlain v57_6 v57_5 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 5 v57_6 v57_5 h57_6 h57_5
def v58_7 : ℕ := eval% (mixPlain v57_7 v57_6 (wt 57))
theorem h58_7 : CellOK wt 58 7 v58_7 := by
  have checked : v58_7 = mixPlain v57_7 v57_6 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 6 v57_7 v57_6 h57_7 h57_6
def v58_8 : ℕ := eval% (mixPlain v57_8 v57_7 (wt 57))
theorem h58_8 : CellOK wt 58 8 v58_8 := by
  have checked : v58_8 = mixPlain v57_8 v57_7 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 7 v57_8 v57_7 h57_8 h57_7
def v58_9 : ℕ := eval% (mixPlain v57_9 v57_8 (wt 57))
theorem h58_9 : CellOK wt 58 9 v58_9 := by
  have checked : v58_9 = mixPlain v57_9 v57_8 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 8 v57_9 v57_8 h57_9 h57_8
def v58_10 : ℕ := eval% (mixPlain v57_10 v57_9 (wt 57))
theorem h58_10 : CellOK wt 58 10 v58_10 := by
  have checked : v58_10 = mixPlain v57_10 v57_9 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 9 v57_10 v57_9 h57_10 h57_9
def v58_11 : ℕ := eval% (mixPlain v57_11 v57_10 (wt 57))
theorem h58_11 : CellOK wt 58 11 v58_11 := by
  have checked : v58_11 = mixPlain v57_11 v57_10 (wt 57) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 57 10 v57_11 v57_10 h57_11 h57_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_58_11_1796974 : Good wt ⟨58,11,1796974,142523112⟩ := cell_band h58_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v59_3 := clip (mixPlain v58_3 v58_2 (wt 58)) 45695807
theorem h59_3 : CellOK wt 59 3 v59_3 := cell_cut (cell_step_plain wt 58 2 v58_3 v58_2 h58_3 h58_2) 45695807
def v59_4 := clip (mixPlain v58_4 v58_3 (wt 58)) 87770970
theorem h59_4 : CellOK wt 59 4 v59_4 := cell_cut (cell_step_plain wt 58 3 v58_4 v58_3 h58_4 h58_3) 87770970
def v59_5 := clip (mixPlain v58_5 v58_4 (wt 58)) 127762324
theorem h59_5 : CellOK wt 59 5 v59_5 := cell_cut (cell_step_plain wt 58 4 v58_5 v58_4 h58_5 h58_4) 127762324
def v59_6 := mixPlain v58_6 v58_5 (wt 58)
theorem h59_6 : CellOK wt 59 6 v59_6 := cell_step_plain wt 58 5 v58_6 v58_5 h58_6 h58_5
def v59_7 := mixPlain v58_7 v58_6 (wt 58)
theorem h59_7 : CellOK wt 59 7 v59_7 := cell_step_plain wt 58 6 v58_7 v58_6 h58_7 h58_6
def v59_8 := mixPlain v58_8 v58_7 (wt 58)
theorem h59_8 : CellOK wt 59 8 v59_8 := cell_step_plain wt 58 7 v58_8 v58_7 h58_8 h58_7
def v59_9 := mixPlain v58_9 v58_8 (wt 58)
theorem h59_9 : CellOK wt 59 9 v59_9 := cell_step_plain wt 58 8 v58_9 v58_8 h58_9 h58_8
def v59_10 := clip (mixPlain v58_10 v58_9 (wt 58)) 220000000
theorem h59_10 : CellOK wt 59 10 v59_10 := cell_cut (cell_step_plain wt 58 9 v58_10 v58_9 h58_10 h58_9) 220000000
def v59_11 := clip (mixPlain v58_11 v58_10 (wt 58)) 220000000
theorem h59_11 : CellOK wt 59 11 v59_11 := cell_cut (cell_step_plain wt 58 10 v58_11 v58_10 h58_11 h58_10) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_59_11_1796974 : Good wt ⟨59,11,1796974,153957533⟩ := cell_band h59_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v60_3 : ℕ := eval% (clip (mixPlain v59_3 0 (wt 59)) 32692729)
theorem h60_3 : CellOK wt 60 3 v60_3 := by
  have checked : v60_3 = clip (mixPlain v59_3 0 (wt 59)) 32692729 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 2 v59_3 0 h59_3 (cell_empty wt 59 2)) 32692729
def v60_4 : ℕ := eval% (clip (mixPlain v59_4 v59_3 (wt 59)) 82707782)
theorem h60_4 : CellOK wt 60 4 v60_4 := by
  have checked : v60_4 = clip (mixPlain v59_4 v59_3 (wt 59)) 82707782 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 3 v59_4 v59_3 h59_4 h59_3) 82707782
def v60_5 : ℕ := eval% (clip (mixPlain v59_5 v59_4 (wt 59)) 124782945)
theorem h60_5 : CellOK wt 60 5 v60_5 := by
  have checked : v60_5 = clip (mixPlain v59_5 v59_4 (wt 59)) 124782945 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 4 v59_5 v59_4 h59_5 h59_4) 124782945
def v60_6 : ℕ := eval% (clip (mixPlain v59_6 v59_5 (wt 59)) 164774299)
theorem h60_6 : CellOK wt 60 6 v60_6 := by
  have checked : v60_6 = clip (mixPlain v59_6 v59_5 (wt 59)) 164774299 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 5 v59_6 v59_5 h59_6 h59_5) 164774299
def v60_7 : ℕ := eval% (mixPlain v59_7 v59_6 (wt 59))
theorem h60_7 : CellOK wt 60 7 v60_7 := by
  have checked : v60_7 = mixPlain v59_7 v59_6 (wt 59) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 59 6 v59_7 v59_6 h59_7 h59_6
def v60_8 : ℕ := eval% (mixPlain v59_8 v59_7 (wt 59))
theorem h60_8 : CellOK wt 60 8 v60_8 := by
  have checked : v60_8 = mixPlain v59_8 v59_7 (wt 59) := by decide +kernel
  rw [checked]
  exact cell_step_plain wt 59 7 v59_8 v59_7 h59_8 h59_7
def v60_9 : ℕ := eval% (clip (mixPlain v59_9 v59_8 (wt 59)) 220000000)
theorem h60_9 : CellOK wt 60 9 v60_9 := by
  have checked : v60_9 = clip (mixPlain v59_9 v59_8 (wt 59)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 8 v59_9 v59_8 h59_9 h59_8) 220000000
def v60_10 : ℕ := eval% (clip (mixPlain v59_10 v59_9 (wt 59)) 220000000)
theorem h60_10 : CellOK wt 60 10 v60_10 := by
  have checked : v60_10 = clip (mixPlain v59_10 v59_9 (wt 59)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 9 v59_10 v59_9 h59_10 h59_9) 220000000
def v60_11 : ℕ := eval% (clip (mixPlain v59_11 v59_10 (wt 59)) 220000000)
theorem h60_11 : CellOK wt 60 11 v60_11 := by
  have checked : v60_11 = clip (mixPlain v59_11 v59_10 (wt 59)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 59 10 v59_11 v59_10 h59_11 h59_10) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_60_11_1796974 : Good wt ⟨60,11,1796974,171888318⟩ := cell_band h60_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v61_3 := clip (mixPlain v60_3 0 (wt 60)) 17930371
theorem h61_3 : CellOK wt 61 3 v61_3 := cell_cut (cell_step_plain wt 60 2 v60_3 0 h60_3 (cell_empty wt 60 2)) 17930371
def v61_4 := clip (mixPlain v60_4 v60_3 (wt 60)) 71671695
theorem h61_4 : CellOK wt 61 4 v61_4 := cell_cut (cell_step_plain wt 60 3 v60_4 v60_3 h60_4 h60_3) 71671695
def v61_5 := clip (mixPlain v60_5 v60_4 (wt 60)) 121686748
theorem h61_5 : CellOK wt 61 5 v61_5 := cell_cut (cell_step_plain wt 60 4 v60_5 v60_4 h60_5 h60_4) 121686748
def v61_6 := clip (mixPlain v60_6 v60_5 (wt 60)) 163761911
theorem h61_6 : CellOK wt 61 6 v61_6 := cell_cut (cell_step_plain wt 60 5 v60_6 v60_5 h60_6 h60_5) 163761911
def v61_7 := clip (mixPlain v60_7 v60_6 (wt 60)) 203753265
theorem h61_7 : CellOK wt 61 7 v61_7 := cell_cut (cell_step_plain wt 60 6 v60_7 v60_6 h60_7 h60_6) 203753265
def v61_8 := clip (mixPlain v60_8 v60_7 (wt 60)) 220000000
theorem h61_8 : CellOK wt 61 8 v61_8 := cell_cut (cell_step_plain wt 60 7 v60_8 v60_7 h60_8 h60_7) 220000000
def v61_9 := clip (mixPlain v60_9 v60_8 (wt 60)) 220000000
theorem h61_9 : CellOK wt 61 9 v61_9 := cell_cut (cell_step_plain wt 60 8 v60_9 v60_8 h60_9 h60_8) 220000000
def v61_10 := clip (mixPlain v60_10 v60_9 (wt 60)) 220000000
theorem h61_10 : CellOK wt 61 10 v61_10 := cell_cut (cell_step_plain wt 60 9 v60_10 v60_9 h60_10 h60_9) 220000000
def v61_11 := clip (mixPlain v60_11 v60_10 (wt 60)) 220000000
theorem h61_11 : CellOK wt 61 11 v61_11 := cell_cut (cell_step_plain wt 60 10 v60_11 v60_10 h60_11 h60_10) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_61_11_1796974 : Good wt ⟨61,11,1796974,186235927⟩ := cell_band h61_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v62_4 : ℕ := eval% (clip (mixPlain v61_4 v61_3 (wt 61)) 57921725)
theorem h62_4 : CellOK wt 62 4 v62_4 := by
  have checked : v62_4 = clip (mixPlain v61_4 v61_3 (wt 61)) 57921725 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 3 v61_4 v61_3 h61_4 h61_3) 57921725
def v62_5 : ℕ := eval% (clip (mixPlain v61_5 v61_4 (wt 61)) 111663049)
theorem h62_5 : CellOK wt 62 5 v62_5 := by
  have checked : v62_5 = clip (mixPlain v61_5 v61_4 (wt 61)) 111663049 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 4 v61_5 v61_4 h61_5 h61_4) 111663049
def v62_6 : ℕ := eval% (clip (mixPlain v61_6 v61_5 (wt 61)) 161678102)
theorem h62_6 : CellOK wt 62 6 v62_6 := by
  have checked : v62_6 = clip (mixPlain v61_6 v61_5 (wt 61)) 161678102 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 5 v61_6 v61_5 h61_6 h61_5) 161678102
def v62_7 : ℕ := eval% (clip (mixPlain v61_7 v61_6 (wt 61)) 203753265)
theorem h62_7 : CellOK wt 62 7 v62_7 := by
  have checked : v62_7 = clip (mixPlain v61_7 v61_6 (wt 61)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 6 v61_7 v61_6 h61_7 h61_6) 203753265
def v62_8 : ℕ := eval% (clip (mixPlain v61_8 v61_7 (wt 61)) 220000000)
theorem h62_8 : CellOK wt 62 8 v62_8 := by
  have checked : v62_8 = clip (mixPlain v61_8 v61_7 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 7 v61_8 v61_7 h61_8 h61_7) 220000000
def v62_9 : ℕ := eval% (clip (mixPlain v61_9 v61_8 (wt 61)) 220000000)
theorem h62_9 : CellOK wt 62 9 v62_9 := by
  have checked : v62_9 = clip (mixPlain v61_9 v61_8 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 8 v61_9 v61_8 h61_9 h61_8) 220000000
def v62_10 : ℕ := eval% (clip (mixPlain v61_10 v61_9 (wt 61)) 220000000)
theorem h62_10 : CellOK wt 62 10 v62_10 := by
  have checked : v62_10 = clip (mixPlain v61_10 v61_9 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 9 v61_10 v61_9 h61_10 h61_9) 220000000
def v62_11 : ℕ := eval% (clip (mixPlain v61_11 v61_10 (wt 61)) 220000000)
theorem h62_11 : CellOK wt 62 11 v62_11 := by
  have checked : v62_11 = clip (mixPlain v61_11 v61_10 (wt 61)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 61 10 v61_11 v61_10 h61_11 h61_10) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_62_11_1796974 : Good wt ⟨62,11,1796974,202931593⟩ := cell_band h62_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v63_4 := clip (mixPlain v62_4 0 (wt 62)) 39587191
theorem h63_4 : CellOK wt 63 4 v63_4 := cell_cut (cell_step_plain wt 62 3 v62_4 0 h62_4 (cell_empty wt 62 3)) 39587191
def v63_5 := clip (mixPlain v62_5 v62_4 (wt 62)) 99996888
theorem h63_5 : CellOK wt 63 5 v63_5 := cell_cut (cell_step_plain wt 62 4 v62_5 v62_4 h62_5 h62_4) 99996888
def v63_6 := clip (mixPlain v62_6 v62_5 (wt 62)) 153738212
theorem h63_6 : CellOK wt 63 6 v63_6 := cell_cut (cell_step_plain wt 62 5 v62_6 v62_5 h62_6 h62_5) 153738212
def v63_7 := clip (mixPlain v62_7 v62_6 (wt 62)) 203753265
theorem h63_7 : CellOK wt 63 7 v63_7 := cell_cut (cell_step_plain wt 62 6 v62_7 v62_6 h62_7 h62_6) 203753265
def v63_8 := clip (mixPlain v62_8 v62_7 (wt 62)) 220000000
theorem h63_8 : CellOK wt 63 8 v63_8 := cell_cut (cell_step_plain wt 62 7 v62_8 v62_7 h62_8 h62_7) 220000000
def v63_9 := clip (mixPlain v62_9 v62_8 (wt 62)) 220000000
theorem h63_9 : CellOK wt 63 9 v63_9 := cell_cut (cell_step_plain wt 62 8 v62_9 v62_8 h62_9 h62_8) 220000000
def v63_10 := clip (mixPlain v62_10 v62_9 (wt 62)) 220000000
theorem h63_10 : CellOK wt 63 10 v63_10 := cell_cut (cell_step_plain wt 62 9 v62_10 v62_9 h62_10 h62_9) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_63_10_2094317 : Good wt ⟨63,10,2094317,185392425⟩ := cell_band h63_10 (by decide +kernel)
def v63_11 := clip (mixPlain v62_11 v62_10 (wt 62)) 220000000
theorem h63_11 : CellOK wt 63 11 v63_11 := cell_cut (cell_step_plain wt 62 10 v62_11 v62_10 h62_11 h62_10) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_63_11_1796974 : Good wt ⟨63,11,1796974,220000000⟩ := cell_band h63_11 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v64_4 : ℕ := eval% (clip (mixPlain v63_4 0 (wt 63)) 27787729)
theorem h64_4 : CellOK wt 64 4 v64_4 := by
  have checked : v64_4 = clip (mixPlain v63_4 0 (wt 63)) 27787729 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 3 v63_4 0 h63_4 (cell_empty wt 63 3)) 27787729
def v64_5 : ℕ := eval% (clip (mixPlain v63_5 v63_4 (wt 63)) 89602244)
theorem h64_5 : CellOK wt 64 5 v64_5 := by
  have checked : v64_5 = clip (mixPlain v63_5 v63_4 (wt 63)) 89602244 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 4 v63_5 v63_4 h63_5 h63_4) 89602244
def v64_6 : ℕ := eval% (clip (mixPlain v63_6 v63_5 (wt 63)) 150011941)
theorem h64_6 : CellOK wt 64 6 v64_6 := by
  have checked : v64_6 = clip (mixPlain v63_6 v63_5 (wt 63)) 150011941 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 5 v63_6 v63_5 h63_6 h63_5) 150011941
def v64_7 : ℕ := eval% (clip (mixPlain v63_7 v63_6 (wt 63)) 203753265)
theorem h64_7 : CellOK wt 64 7 v64_7 := by
  have checked : v64_7 = clip (mixPlain v63_7 v63_6 (wt 63)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 6 v63_7 v63_6 h63_7 h63_6) 203753265
def v64_8 : ℕ := eval% (clip (mixPlain v63_8 v63_7 (wt 63)) 220000000)
theorem h64_8 : CellOK wt 64 8 v64_8 := by
  have checked : v64_8 = clip (mixPlain v63_8 v63_7 (wt 63)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 7 v63_8 v63_7 h63_8 h63_7) 220000000
def v64_9 : ℕ := eval% (clip (mixPlain v63_9 v63_8 (wt 63)) 220000000)
theorem h64_9 : CellOK wt 64 9 v64_9 := by
  have checked : v64_9 = clip (mixPlain v63_9 v63_8 (wt 63)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 8 v63_9 v63_8 h63_9 h63_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_64_9_4125174 : Good wt ⟨64,9,4125174,166658874⟩ := cell_band h64_9 (by decide +kernel)
def v64_10 : ℕ := eval% (clip (mixPlain v63_10 v63_9 (wt 63)) 220000000)
theorem h64_10 : CellOK wt 64 10 v64_10 := by
  have checked : v64_10 = clip (mixPlain v63_10 v63_9 (wt 63)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 63 9 v63_10 v63_9 h63_10 h63_9) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_64_10_2094317 : Good wt ⟨64,10,2094317,205484133⟩ := cell_band h64_10 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v65_4 := clip (mixPlain v64_4 0 (wt 64)) 16831541
theorem h65_4 : CellOK wt 65 4 v65_4 := cell_cut (cell_step_plain wt 64 3 v64_4 0 h64_4 (cell_empty wt 64 3)) 16831541
def v65_5 := clip (mixPlain v64_5 v64_4 (wt 64)) 81529053
theorem h65_5 : CellOK wt 65 5 v65_5 := cell_cut (cell_step_plain wt 64 4 v64_5 v64_4 h64_5 h64_4) 81529053
def v65_6 := clip (mixPlain v64_6 v64_5 (wt 64)) 143343568
theorem h65_6 : CellOK wt 65 6 v65_6 := cell_cut (cell_step_plain wt 64 5 v64_6 v64_5 h64_6 h64_5) 143343568
def v65_7 := clip (mixPlain v64_7 v64_6 (wt 64)) 203753265
theorem h65_7 : CellOK wt 65 7 v65_7 := cell_cut (cell_step_plain wt 64 6 v64_7 v64_6 h64_7 h64_6) 203753265
def v65_8 := clip (mixPlain v64_8 v64_7 (wt 64)) 220000000
theorem h65_8 : CellOK wt 65 8 v65_8 := cell_cut (cell_step_plain wt 64 7 v64_8 v64_7 h64_8 h64_7) 220000000
def v65_9 := clip (mixPlain v64_9 v64_8 (wt 64)) 220000000
theorem h65_9 : CellOK wt 65 9 v65_9 := cell_cut (cell_step_plain wt 64 8 v64_9 v64_8 h64_9 h64_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_65_9_4125174 : Good wt ⟨65,9,4125174,179766350⟩ := cell_band h65_9 (by decide +kernel)
def v65_10 := clip (mixPlain v64_10 v64_9 (wt 64)) 220000000
theorem h65_10 : CellOK wt 65 10 v65_10 := cell_cut (cell_step_plain wt 64 9 v64_10 v64_9 h64_10 h64_9) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_65_10_2094317 : Good wt ⟨65,10,2094317,220000000⟩ := cell_band h65_10 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v66_4 : ℕ := eval% (clip (mixPlain v65_4 0 (wt 65)) 8031604)
theorem h66_4 : CellOK wt 66 4 v66_4 := by
  have checked : v66_4 = clip (mixPlain v65_4 0 (wt 65)) 8031604 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 3 v65_4 0 h65_4 (cell_empty wt 65 3)) 8031604
def v66_5 : ℕ := eval% (clip (mixPlain v65_5 v65_4 (wt 65)) 77241238)
theorem h66_5 : CellOK wt 66 5 v66_5 := by
  have checked : v66_5 = clip (mixPlain v65_5 v65_4 (wt 65)) 77241238 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 4 v65_5 v65_4 h65_5 h65_4) 77241238
def v66_6 : ℕ := eval% (clip (mixPlain v65_6 v65_5 (wt 65)) 141938750)
theorem h66_6 : CellOK wt 66 6 v66_6 := by
  have checked : v66_6 = clip (mixPlain v65_6 v65_5 (wt 65)) 141938750 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 5 v65_6 v65_5 h65_6 h65_5) 141938750
def v66_7 : ℕ := eval% (clip (mixPlain v65_7 v65_6 (wt 65)) 203753265)
theorem h66_7 : CellOK wt 66 7 v66_7 := by
  have checked : v66_7 = clip (mixPlain v65_7 v65_6 (wt 65)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 6 v65_7 v65_6 h65_7 h65_6) 203753265
def v66_8 : ℕ := eval% (clip (mixPlain v65_8 v65_7 (wt 65)) 220000000)
theorem h66_8 : CellOK wt 66 8 v66_8 := by
  have checked : v66_8 = clip (mixPlain v65_8 v65_7 (wt 65)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 7 v65_8 v65_7 h65_8 h65_7) 220000000
def v66_9 : ℕ := eval% (clip (mixPlain v65_9 v65_8 (wt 65)) 220000000)
theorem h66_9 : CellOK wt 66 9 v66_9 := by
  have checked : v66_9 = clip (mixPlain v65_9 v65_8 (wt 65)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 65 8 v65_9 v65_8 h65_9 h65_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_66_9_4125174 : Good wt ⟨66,9,4125174,197260931⟩ := cell_band h66_9 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v67_5 := clip (mixPlain v66_5 v66_4 (wt 66)) 69846119
theorem h67_5 : CellOK wt 67 5 v67_5 := cell_cut (cell_step_plain wt 66 4 v66_5 v66_4 h66_5 h66_4) 69846119
def v67_6 := clip (mixPlain v66_6 v66_5 (wt 66)) 139055753
theorem h67_6 : CellOK wt 67 6 v67_6 := cell_cut (cell_step_plain wt 66 5 v66_6 v66_5 h66_6 h66_5) 139055753
def v67_7 := clip (mixPlain v66_7 v66_6 (wt 66)) 203753265
theorem h67_7 : CellOK wt 67 7 v67_7 := cell_cut (cell_step_plain wt 66 6 v66_7 v66_6 h66_7 h66_6) 203753265
def v67_8 := clip (mixPlain v66_8 v66_7 (wt 66)) 220000000
theorem h67_8 : CellOK wt 67 8 v67_8 := cell_cut (cell_step_plain wt 66 7 v66_8 v66_7 h66_8 h66_7) 220000000
def v67_9 := clip (mixPlain v66_9 v66_8 (wt 66)) 220000000
theorem h67_9 : CellOK wt 67 9 v67_9 := cell_cut (cell_step_plain wt 66 8 v66_9 v66_8 h66_9 h66_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_67_9_4125174 : Good wt ⟨67,9,4125174,215140409⟩ := cell_band h67_9 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v68_5 : ℕ := eval% (clip (mixPlain v67_5 0 (wt 67)) 58955603)
theorem h68_5 : CellOK wt 68 5 v68_5 := by
  have checked : v68_5 = clip (mixPlain v67_5 0 (wt 67)) 58955603 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 4 v67_5 0 h67_5 (cell_empty wt 67 4)) 58955603
def v68_6 : ℕ := eval% (clip (mixPlain v67_6 v67_5 (wt 67)) 134543631)
theorem h68_6 : CellOK wt 68 6 v68_6 := by
  have checked : v68_6 = clip (mixPlain v67_6 v67_5 (wt 67)) 134543631 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 5 v67_6 v67_5 h67_6 h67_5) 134543631
def v68_7 : ℕ := eval% (clip (mixPlain v67_7 v67_6 (wt 67)) 203753265)
theorem h68_7 : CellOK wt 68 7 v68_7 := by
  have checked : v68_7 = clip (mixPlain v67_7 v67_6 (wt 67)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 6 v67_7 v67_6 h67_7 h67_6) 203753265
def v68_8 : ℕ := eval% (clip (mixPlain v67_8 v67_7 (wt 67)) 220000000)
theorem h68_8 : CellOK wt 68 8 v68_8 := by
  have checked : v68_8 = clip (mixPlain v67_8 v67_7 (wt 67)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 7 v67_8 v67_7 h67_8 h67_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_68_8_15976560 : Good wt ⟨68,8,15976560,161551146⟩ := cell_band h68_8 (by decide +kernel)
def v68_9 : ℕ := eval% (clip (mixPlain v67_9 v67_8 (wt 67)) 220000000)
theorem h68_9 : CellOK wt 68 9 v68_9 := by
  have checked : v68_9 = clip (mixPlain v67_9 v67_8 (wt 67)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 67 8 v67_9 v67_8 h67_9 h67_8) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_68_9_4125174 : Good wt ⟨68,9,4125174,220000000⟩ := cell_band h68_9 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v69_5 := clip (mixPlain v68_5 0 (wt 68)) 47511576
theorem h69_5 : CellOK wt 69 5 v69_5 := cell_cut (cell_step_plain wt 68 4 v68_5 0 h68_5 (cell_empty wt 68 4)) 47511576
def v69_6 := clip (mixPlain v68_6 v68_5 (wt 68)) 128165237
theorem h69_6 : CellOK wt 69 6 v69_6 := cell_cut (cell_step_plain wt 68 5 v68_6 v68_5 h68_6 h68_5) 128165237
def v69_7 := clip (mixPlain v68_7 v68_6 (wt 68)) 203753265
theorem h69_7 : CellOK wt 69 7 v69_7 := cell_cut (cell_step_plain wt 68 6 v68_7 v68_6 h68_7 h68_6) 203753265
def v69_8 := clip (mixPlain v68_8 v68_7 (wt 68)) 220000000
theorem h69_8 : CellOK wt 69 8 v69_8 := cell_cut (cell_step_plain wt 68 7 v68_8 v68_7 h68_8 h68_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_69_8_15976560 : Good wt ⟨69,8,15976560,178358927⟩ := cell_band h69_8 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


namespace FourthQuotientCount.DAG.Audit.Data.Central
open FourthQuotientCount.DAG.Cells
def v70_5 : ℕ := eval% (clip (mixPlain v69_5 0 (wt 69)) 37129867)
theorem h70_5 : CellOK wt 70 5 v70_5 := by
  have checked : v70_5 = clip (mixPlain v69_5 0 (wt 69)) 37129867 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 4 v69_5 0 h69_5 (cell_empty wt 69 4)) 37129867
def v70_6 : ℕ := eval% (clip (mixPlain v69_6 v69_5 (wt 69)) 123099604)
theorem h70_6 : CellOK wt 70 6 v70_6 := by
  have checked : v70_6 = clip (mixPlain v69_6 v69_5 (wt 69)) 123099604 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 5 v69_6 v69_5 h69_6 h69_5) 123099604
def v70_7 : ℕ := eval% (clip (mixPlain v69_7 v69_6 (wt 69)) 203753265)
theorem h70_7 : CellOK wt 70 7 v70_7 := by
  have checked : v70_7 = clip (mixPlain v69_7 v69_6 (wt 69)) 203753265 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 6 v69_7 v69_6 h69_7 h69_6) 203753265
def v70_8 : ℕ := eval% (clip (mixPlain v69_8 v69_7 (wt 69)) 220000000)
theorem h70_8 : CellOK wt 70 8 v70_8 := by
  have checked : v70_8 = clip (mixPlain v69_8 v69_7 (wt 69)) 220000000 := by decide +kernel
  rw [checked]
  exact cell_cut (cell_step_plain wt 69 7 v69_8 v69_7 h69_8 h69_7) 220000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_70_8_15976560 : Good wt ⟨70,8,15976560,192015007⟩ := cell_band h70_8 (by decide +kernel)

end FourthQuotientCount.DAG.Audit.Data.Central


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

def row54 (k : ℕ) := if k=2 then Central.v54_2 else if k=3 then Central.v54_3 else if k=4 then Central.v54_4 else if k=5 then Central.v54_5 else if k=6 then Central.v54_6 else if k=7 then Central.v54_7 else 0
theorem row54_good (k : ℕ) : CellOK weight 54 k (row54 k) := by
  by_cases eq2 : k=2
  · subst k; exact Central.h54_2
  by_cases eq3 : k=3
  · subst k; exact Central.h54_3
  by_cases eq4 : k=4
  · subst k; exact Central.h54_4
  by_cases eq5 : k=5
  · subst k; exact Central.h54_5
  by_cases eq6 : k=6
  · subst k; exact Central.h54_6
  by_cases eq7 : k=7
  · subst k; exact Central.h54_7
  rw [row54,if_neg eq2,if_neg eq3,if_neg eq4,if_neg eq5,if_neg eq6,if_neg eq7]
  exact cell_empty weight 54 k
def row64 (k : ℕ) := if k=4 then Central.v64_4 else if k=5 then Central.v64_5 else if k=6 then Central.v64_6 else if k=7 then Central.v64_7 else 0
theorem row64_good (k : ℕ) : CellOK weight 64 k (row64 k) := by
  by_cases eq4 : k=4
  · subst k; exact Central.h64_4
  by_cases eq5 : k=5
  · subst k; exact Central.h64_5
  by_cases eq6 : k=6
  · subst k; exact Central.h64_6
  by_cases eq7 : k=7
  · subst k; exact Central.h64_7
  rw [row64,if_neg eq4,if_neg eq5,if_neg eq6,if_neg eq7]
  exact cell_empty weight 64 k
def row70 (k : ℕ) := if k=5 then Central.v70_5 else if k=6 then Central.v70_6 else if k=7 then Central.v70_7 else 0
theorem row70_good (k : ℕ) : CellOK weight 70 k (row70 k) := by
  by_cases eq5 : k=5
  · subst k; exact Central.h70_5
  by_cases eq6 : k=6
  · subst k; exact Central.h70_6
  by_cases eq7 : k=7
  · subst k; exact Central.h70_7
  rw [row70,if_neg eq5,if_neg eq6,if_neg eq7]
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
open FourthExchange.Mixed OMA.FourthBoundary (align mask)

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
  have le : 240*q+88 ≤ FourthRep.B := by omega
  exact (FourthRep.rep_iff le).mpr
    ⟨81,by decide,7,by decide,q,by omega,by omega,(Index88.index_iff 7 q).mpr h⟩
private def input0 : ℕ := 0x2291ab10a4502b11c4cf2a12a58f2910a552a8110611a81125d22611c4d226104792251167d790116a8c0885461042930a314185209cc28d4e600b263045131862698c2934c61c8a631241318a1e98c0184a614ba530259298a2494c6114a6288a531a3d298d1c94c01848610ba43065d21842a90c4144862c9a43104d218b2290c690486387a4302651984308cc49746620ba33125919882c8cc41546630a2331651198f208cc71046600da230a6911843488c29944608ca23026511883088c31844628ba231859118c2a88c59544634a2231a4d11902288c19d42608ea13007509843884c01c4261cda13086d09823684c49a42620d2131065098f2e84c71742638b2131a59098e2a84c8944260cea03027501803a80c41c40618e2030a7101863680c49a4063cba03265901922c80c8964064caa032251018d3a7cc61d3e62ce9f31a70f98c387cc71b3e634d9f31e68f993327cc7993e64cc1f3285cf98e3a78c61d3c62ce9e31c70f18d3878c61c3c640d9e31e6cf1903478c9993c648c9e32c5cf1952e78c99c3a648e1d32270e9903874c79c3a648d9d3226ce9963474ca9a3a650d1d32668e9943274ca9b3864cd9c32a68e1943470cb1938660d1b32e64d9983268c42c40eb1032c40ab1022c406b1012c402b1002c418ad05ab414ad04ab410ad03ab40cad02ab408ad01ab404ad072a41aa9062a416a9052a412a9042a40ea9082941ea5072941aa50629416a50529412a50928422a1082841ea1072841aa1062842a9d0a274269d09274229d082741e9d0c2642e990b2642a990a26426990ca5430950ba542c950aa5434910ca4430910ba442c910da34348d0ca34308d0ea2438890da2434890ca243c850ea1438850da143e810f2043a811628550c11430350c09430150c0143064ec153b044ec0d3b024ec053b004ec2133074cc1933054cc1133034cc2d2b0a4ac252b084ac1d2b064ac35230c48c2d230a48c25230e46c351b0c46c2d1b0a46c251b1144c41130f44c39130d44c490b1142c410b0f42c55031440c4d031240c58fb153ec50fb173cc58f3153cc5ceb163ac64e31838c5ce31936c60db2b754ea5d43a77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage0 (q : ℕ) (lo : 716306294 ≤ q) (hi : q < 720500598) :
    Reach weight (range 132) 7 q :=
  certificate 716306294 4194304 293 input0 (by decide +kernel) (by decide +kernel) q lo hi

private def input1 : ℕ := 0x41848a04619489847a042944c1e40884b9c5846902a22899491f40a48082586003ab3062d518114a8c18a526185283044939831e9cc58c4e604ba63005d31832c98c0964c600b263104931872498c2924c6288263105929862a94c7104a6347a53046121842c90c41548614aa430c51218a2690c69048608d23304651980328cc3184660cc233125d19882e8cc5964662caa331455198a288cc8114660cda23026d11823488c39944614ca23046511813288c4984461cc2231c59118e2888c6144463c9a231a4d11912488c19d42610e213106d09853684c21b42624d213106909873484c5984263cba131c5909922a84c9944263ca213244d09803c80c39d40618ea03067501823a80c49c40620e2030a71018b3680c51b40624da030e6d018c3280c69840648ba03225d01902e80c79740644b203205901922880c51e3e624f1f30e78f9863c7cc69d3e630e9f31474f98f387cc71c3e634e1f31870f990367cc71b3e634d9f32068f996307cca983e654b9f31a74f18e3878c69c3c644d9e3206cf18f3678c71b3c640d1e32664f1923278ca183c644e1d3266ce9923674cb9a3a654d1d32a64e9943274cb1b38654d9c3266ce1973470cb1a38660d1b32e68d998326cc32d412b1042c40eb1032c40ab1022c406b1012c402b1002c418ad05ab414ad04ab410ad03ab40cad02ab408ad072a41aa9062a416a9052a412a9042a420a507a941ca506a9418a505a9414a504a9426a10928422a1082841ea1072841aa1062842c9d0aa74289d09a74249d08a74209d07a7430990ba642c990aa64289909a6434950ca5430950ba542c950aa5434910ca4430910ba44388d0da34348d0ca34308d0ea2438890da2434890ca243e850f2143a850e21436850fa043c810ea0458a15430450c0d430250c05430050c193b054ec113b034ec093b014ec013b084cc1d33064cc1533044cc0d330b4ac292b094ac212b074ac35230c48c2d230a48c25230f46c391b0d46c311b0b46c45131044c3d130e44c35131242c450b1042c55031440c4d03173ec58fb153ec50fb173cc58f3153cc5ceb163ac64e31838c64db2b754ea5d43a77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage1 (q : ℕ) (lo : 720500598 ≤ q) (hi : q < 724694902) :
    Reach weight (range 132) 7 q :=
  certificate 720500598 4194304 292 input1 (by decide +kernel) (by decide +kernel) q lo hi

private def input2 : ℕ := 0x21040b4409244ac450e4ca0461e3e98419f44944a9b4294489c5c450cae2041d598118a8c30a5460c4aa30c1d518510a4c20c506088a730a3d39821e9cc28e4e6206a73103139802c98c3124c6208a63124131892894c2944a6289a531c3d298d1c94c39748618b2430a5921892890c41448618a2431a452183328cc01946618c2330861198c2a8cc51546624aa331e49198d228cc31a44608d223026911873288c31944628c223126111873088c31844638b2231859118f2688c693446408a23087509843884c19c42624d213106909873484c49942634c213225d09922c84c8954263caa13265109922884c89442640a2131e5109922684c01f40608f2030e7501863a80c29d4060cea03047501893880c51b40620da031469018c3280c79840638c203265d01912e80c81740648b203225901932a80c59e3e61cf1f30c78f98e3a7cc69d3e630e9f32070f98e387cc69c3e63cd9f31c6cf98d367cc99a3e640d1f32664f996307ccb173e654b9f31a74f1903878c79c3c638e1e31a70f1923678c89b3c640d9e31e6cf1933478cb983c650c1e32870e9933874c89c3a654d9d3246ce9963474ca9a3a650d1d32e64e9953274cb9b38658d9c32a6ce1973470cc193865cc9c32e68d9875a8196a055a8116a035a8096a015a8016a0958821620758819620558811620358809620158801620c5682d5a0a568255a085681d5a06568155a105483d520e54835520c5482d520a548255211528414a0f528394a0d528314a0b528294a1350849421150841420f50839420d508593a154e8513a134e8493a114e8413a0f4e86132174c85932154c851321a4a8652a184a85d2a1a488652218488711a1b468691a19468611a1d44871121b4486912194487d0a1e428750a1c4287d021e40875022d558a19430550c11430350c09430150c0143064ec153b044ec0d3b024ec053b084cc1d33064cc1533044cc312b0b4ac292b094ac212b074ac39230d48c31230b48c29231046c3d1b0e46c351b0c46c2d1b1144c41130f44c39131242c450b1640c55031440c4d03173ec58fb153ec5cf3163cc54f3183ac5ceb1938c60e32b754ea5d43a77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage2 (q : ℕ) (lo : 724694902 ≤ q) (hi : q < 728889206) :
    Reach weight (range 132) 7 q :=
  certificate 724694902 4194304 293 input2 (by decide +kernel) (by decide +kernel) q lo hi

private def input3 : ℕ := 0x3cc20502390ae2209951020eacc28952618628306493988209cc3904e61c7273025131872498c4954a61caa53144d298d1e94c11848610ba430c5521882890c5134863892431649218f2090c09a46604ca33105d198c2a8cc51546634a233184d198f208cc21b4460cda23026d11873488c41944618ca230a65118b3088c39844634ba231859118f2888c8134463c9a232249118f2488c81144604ea13126d09883684c29b42628d2131069098a3284c8974263cba131c5d09922c84c8964263cb213245509912884c11e40620ea030875018a3880c51b40638d2031a69018e3280c71840634c203245d01922c80ca1540638e9f31874f990387cc79c3e634e1f3246cf991367cc81b3e63cd9f32268f997307cca983e630e9e32270f1903878c79c3c638e1e3246cf1903678c79b3c648d1e32a64f1933278cb983c658c1e32870e9933874c91c3a658d9d32e68e9963474ca1a3a65cc9d32e6ce1953670ca1b38660d1c33064e1865c8216a075a8196a055a8116a035a8096a015a8016a0a5882562085881d62065881562045880d6202588056200588355a0c5682d5a0a568255a085681d5a06568155a105483d520e54835520c5482d520a548454a105283d4a0e528354a0c5282d4a0a5284d42125084542105083d420e5083542174e8593a154e8513a134e8493a114e8413a184c85d32164c85532144c8692a194a8612a174a86d221a488652218488711a1b468691a1946875121c4486d121a4487d0a1e428750a1c4287d021e408b55628650c15430450c0d430250c05430050c1d3b064ec153b044ec0d3b024ec2533084cc1d33064cc1533044cc312b0b4ac292b094ac212b074ac3d230e48c35230c48c2d231046c3d1b0e46c351b0c46c45131044c3d130e44c4d0b1242c450b1640c55031440c4d03173ec58fb153ec5cf3163cc54f3193ac60eb173ac64e31838c68db2c756ea9d4ba87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage3 (q : ℕ) (lo : 728889206 ≤ q) (hi : q < 733083510) :
    Reach weight (range 132) 7 q :=
  certificate 728889206 4194304 267 input3 (by decide +kernel) (by decide +kernel) q lo hi

private def input4 : ℕ := 0xc48eae124591a71285cfa71346cf2413269691744a881845861042b3042d518214a8c388546285a83024539881a9cc38d4e604b263104d31862698c58f4c600ca53125929882a94c3954a608ca430a5d21882a90c613486348a431845218f2090c70f4860cd23302691982328cc09946614c2331a5119853688c21b44618d2230a6911853288c59844628c223126111902a88c814446409a230c7109893684c41b42624d2131a61098c3084c91742644ba13245909912c84c91542640aa13225109833e80c01f40610f203027901803c80c41c4061ce203186d018b3680c71a40638c203245d01912e80c9964064caa031678f9883c7cc69d3e630e9f32270f990387cc79c3e64cd1f32268f995327cca193e64cc9f32a60f994307cc79d3c638e9e31e70f1933678c91b3c63cd9e32868f1923478c9993c650c1e32670e9963674cc193a658d9c32a6ce1983470cb9a38660c9c33068d998326cc3ae40cb902ae408b901ae404b900ae400b904ad410b503ad40cb502ad408b501ad404b500ad400b505ac414b104ac410b103ac40cb102ac408b101ac404b100ac41cad06ab418ad05ab414ad04ab410ad03ab40cad08aa420a907aa41ca906aa418a905aa414a90929422a5082941ea5072941aa50629416a50a28426a10928422a1082841ea1072842e9d0b2742a9d0a274269d09274229d0ca6430990ba642c990aa6428990d25432950c25436910d24432910c2443a8d0e234368d0d234328d0ea2438890da243e850f2143a850fa043c81172ad558a19430550c11430350c09430150c213b074ec193b054ec113b034ec2933094cc2133074cc1933054cc352b0c4ac2d2b0a4ac252b084ac41230f48c39230d48c31230b48c451b1046c3d1b0e46c351b0c46c49131144c41130f44c39131442c4d0b1242c59031540c51031340c5cfb163ec54fb173cc58f3193ac60eb173ac64e31838c68db2c756ea9d4ba87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage4 (q : ℕ) (lo : 733083510 ≤ q) (hi : q < 737277814) :
    Reach weight (range 132) 7 q :=
  certificate 733083510 4194304 271 input4 (by decide +kernel) (by decide +kernel) q lo hi

private def input5 : ℕ := 0x81e45989026815891308d38893e8d209044b089235646d0aa23c8d310206b0c210506088283103941891aa0c40c5061c628312294184249cc4904e6306a73005d31852c98c2944c6249a63144931882498c4914c620ba530c5d29892c94c5154a618aa531c49298b2494c7114a608ca430a6121892e90c4174861cba43165521892a90c7914863c8243026d1983348cc11a46608ca33185d198c2c8cc69546630aa331a4d1991248cc79146604ea23067111813888c29b44610da23066d11873488c51944620ca231461118d2c88c695446489a23224d11902688c01e42624e213126d09873684c71842640ba131e5d09902c84c91542610fa03087901833c80c49d4061cea03147101893880c71a4063cca032461018f3080ca174064cba03245d01952c80ca1540630f1f31678f98a3c7cc49e3e640e9f31e74f98e3a7cc69d3e648e1f31e70f992367ccb193e654c9f32664f995307cca183e638e9e31a74f1923878c89c3c640e1e3266cf1923678cb983c650e1d32670e9963674ca1b3a660d1d32e68e9983274cb9b38660c9c33268d9885c81d72065c81572045c80d72025c80572005c8256a085a81d6a065a8156a045a80d6a025a8056a005a82d620a5882562085881d62065881562045880d620258805620e568355a0c5682d5a0a568255a085681d5a125484552105483d520e54835520c5482d5212528454a105283d4a0e528354a0c5285542145084d42125084542105083d42174e8593a154e8513a134e8493a114e86932194c86132174c85932154c86d2a1a4a8652a184a871221b48869221948861221d468711a1b468691a1946875121c4486d121f428790a1d4287d021e408b956aac500a583a860ca182a8608a181a8604a1842760e9d832760a9d82276149984a66109983a660c9986a56189585a56149584a56209187a461c9186a46189188a36208d87a361c8d86a36248988a26208987a26288589a1624858b2062a818a2062e7d8b1f62a7d8b9e62c798c9d630758c9c630718d1b658eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage5 (q : ℕ) (lo : 737277814 ≤ q) (hi : q < 741472118) :
    Reach weight (range 132) 7 q :=
  certificate 737277814 4194304 282 input5 (by decide +kernel) (by decide +kernel) q lo hi

private def input6 : ℕ := 0x42a6570902c8d48893a9130983c8118993a7d18903ac08a9f5a45902c23e91390006b8c0015a61052b30c1d59821ca8c013506087a8304513984229cc40f4e6286a73163139852e98c4164c61cb263124d31823294c0994a628b2531259298c2694c5934a63492531c3d298d1e94c11a4861cc2430861218a2e90c495486408a4300711981368cc29a4660cd2330e61198c2e8cc51746634aa3318551991268cc29c4460ce2230c6d11853688c21b4462cca231861118a3088c71644634b2231a5511922888c89444608f213027909803c84c39d42628e2131c65098d3084c99742648ba13225d09902e84c99642648b213225909932a84c89542648a213047d01803e80c29e40608f203147501893a80c39d40618ea031871018b3880c51c40634da031c69018d3480c81940638ca031a6501913080ca9640650aa031e70f992367ccb193e658c1f32670f1923878c81c3c64cd9e3246cf1963478ca9a3c650d1e32668f1973278cb193c654c9e32c60f1933874ca1b3a660c9d33068e1983270c4ae410b903ae40cb902ae408b901ae404b900ae400b9052d412b5042d40eb5032d40ab5022d406b5012d402b5002d418b105ac414b104ac410b103ac40cb102ac408b101ac41cad06ab418ad05ab414ad04ab410ad092a422a9082a41ea9072a41aa9062a426a50929422a5082941ea5072941aa5062942ca10aa8428a109a8424a108a8420a107a842e9d0b2742a9d0a274269d0927434990ca6430990ba642c990da5434950ca5430950e24436910d24432910c2443a8d0e234368d0d234328d0f2243a890e22436890fa143c850ea143e810f2045cab54029610a183a860ca182a8608a181a86109d83a760c9d82a76089d85a66149984a66109983a660c9986a56189585a56149584a562291882461e91872461a9188a36208d87a361c8d86a36248988a2620898a2162685892162e818b2062a818b9f62c7d8c1e62e798c9d630758c9c630718d1b658eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage6 (q : ℕ) (lo : 741472118 ≤ q) (hi : q < 745666422) :
    Reach weight (range 132) 7 q :=
  certificate 741472118 4194304 274 input6 (by decide +kernel) (by decide +kernel) q lo hi

private def input7 : ℕ := 0x1052ec847a55640c42c3061961850eacc2865661062a3122d518616a8c38b526147a83063d41891aa0c58c506089a73123d39813098c2974c61cb2630c5931862a98c6124c628ba53105d298c2494c21a4860cca43046521813290c19848630aa431c4921902290c7914863c824300711985348cc21a46618ca3310611987308cc71646630b2331855198e288cc913466409a33067511813a88c01d44614e223087111853688c59944630c223225511902a88c71544648a223225111912688c11f42604fa13007d09813c84c51c42624e213166d09883684c69a4262cd2132261098d3084c99742650b213265909932a84c31f40614fa03087d01803e80c31e4060cf203047901813c80c39d40628e2031271018d3480c89840654ba03285d01932e80ca1640638f1f31a78f98f3a7cc71d3e64ce1f32070f992367cca1a3e650c9f32074f18f3a78c99c3c648e1e32070f1933678c91b3c65cd1e32c68f1953478ca1a3c64cd1e32e64f1963278cb1c3a65cd9d32a6ce9983474cb9a3a65cd9c33268e1983470c4ae410b903ae40cb902ae408b901ae404b900ae400b905ad414b504ad410b503ad40cb502ad408b501ad404b500ad400b5062c416b1052c412b1042c40eb1032c40ab1022c420ad07ab41cad06ab418ad05ab414ad04ab424a908aa420a907aa41ca906aa418a909a9424a508a9420a507a941ca506a942ca10aa8428a109a8424a108a8420a107a842e9d0b2742a9d0a274269d0d26432990c2642e990e25436950d25432950c25438910da4434910ca443a8d0e234368d0d2343c890ea2438890da243e850f2143e810f2045cab540a9600a5842860ea1832860aa182286129d842760e9d832760a9d862661699852661299842660e99872561a9586256169585256129588a46209187a461c9186a46228d882361e8d8723626898922622898a2162685892162e818b2062a818b9f62c7d8c9e630798b9e632758c1d632718d1b658eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage7 (q : ℕ) (lo : 745666422 ≤ q) (hi : q < 749860726) :
    Reach weight (range 132) 7 q :=
  certificate 745666422 4194304 273 input7 (by decide +kernel) (by decide +kernel) q lo hi

private def input8 : ℕ := 0x5984c9c439c4a9847156843cab322285710108b4c409566106a931231498818a4c212506188a83084541851ea0c40e506246a8304553984289cc0944e61c9a730a4d39803098c2974c614b2630e6129863094c1984a628b253105929833490c09a48624ba431855218e2890c693486408a4302711983348cc41946620c2330e61198e2e8cc59746634b2331e5519833a88c29c44610da23146911883488c39a4462cca231c61118d3088c61844644b2232059118e2c88c8154463caa231e5111922688c89344610fa13067d09813e84c01f4261cea13107109873884c61b42624da131c6509923084c89842640c2132a5909942c84c31f40614fa03087d01873c80c29e40610f2031875018a3880c89a40640d2031c69018d3480c91940640ca031e6501913080c81840658ba032859018e3c7cc69e3e62cf1f32474f9913a7cc81d3e63ce9f32670f991387cc81c3e63ce1f3286cf992367cca9a3e64cd1f32e64f996327cca193e64ce1e32470f1943678c99b3c648d9e32e68f1963478ca9a3c650d1e32c64f1963874ca1c3a658d9d33068e9993470c52e412b9042e40eb9032e40ab9022e406b9012e402b9002e416b5052d412b5042d40eb5032d40ab5022d406b5012d402b506ac418b105ac414b104ac410b103ac40cb102ac420ad07ab41cad06ab418ad05ab414ad04ab426a9092a422a9082a41ea9072a41aa909a9424a508a9420a507a941ca506a942ea10b2842aa10a28426a10928422a108284309d0ba742c9d0aa74289d09a7434990ca6430990e25436950d25432950c2543a910e24436910d24432910ea34388d0da34348d0fa243c890ea2438890fa143c850fa043c81172ad504a580a9600a5842860ea1832860aa182286149d84a76109d83a760c9d862661699852661299842660e9987a561c9586a56189585a562291882461e91872461a9188a36208d87a361c8d89a26248988a262a858a2162685892162e818b2062a818c1f62e7d8c9e630798b9e632758c1d632718d1b658eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage8 (q : ℕ) (lo : 749860726 ≤ q) (hi : q < 754055030) :
    Reach weight (range 132) 7 q :=
  certificate 749860726 4194304 280 input8 (by decide +kernel) (by decide +kernel) q lo hi

private def input9 : ℕ := 0x7163ea84620469448a75440022e3020d718116b0c010546008a930c39498518a4c48a5261c8a830445418820a0c2164e60caa730a4d39891e9cc40f4e63472730a6131833098c2974c628aa631251318c2698c5924c6308a631e4131843294c0994a618c253165d298b2c94c5164a6309a531c4529853490c21a48604d2430c6521883090c3984862cba43125d218c2a90c69448644924320452188328cc59846628c2331c5d198c2e8cc8154663ca2331a51198f268cc41c44628d2230e69118c3288c59944638c2231a61118f2e88c91644644b2231e5911912a88c8154464ca223205111922688c19f42604fa13007d09853c84c51d42624ea130a75098c3884c41c42630d2132065098e3284c91842640c2131e6109932e84c39f40618fa03087d01833e80c31e40628ea03186d018f3480c91940640ca03246101913080ca1740638f1f31878f9923a7cc89d3e640e9f31e74f991387cca1b3e64cd9f3246cf997347ccb1a3e654d1f32a64f9933a78c91d3c64ce1e32470f1913878cb1a3c650d1e32e64f1963278ca993c654e1d32870e9983674cb1b3a660d1d33064e9983670cc9a38660d1c316b9052e412b9042e40eb9032e40ab9022e406b9012e402b9002e418b505ad414b504ad410b503ad40cb502ad408b501ad41cb106ac418b105ac414b104ac410b103ac40cb108ab420ad07ab41cad06ab418ad05ab414ad09aa424a908aa420a907aa41ca906aa428a509a9424a508a9420a507a941ca506a942ea10b2842aa10a28426a10928422a10c2742e9d0b2742a9d0a27436990d26432990c26438950da5434950ca543a910e24436910d24432910ea34388d0da343e890f2243a890e2243e850f2143e811728352c094b0152c014b0a50c25430850c1d430650c15430a4ec253b084ec1d3b064ec35330c4cc2d330a4cc2533084cc412b0f4ac392b0d4ac312b0b4ac45231048c3d230e48c491b1146c411b0f46c391b1444c4d131244c550b1442c4d0b1740c59031540c64fb183ec5cfb193cc60f3193ac60eb1a38c68db2d758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage9 (q : ℕ) (lo : 754055030 ≤ q) (hi : q < 758249334) :
    Reach weight (range 132) 7 q :=
  certificate 754055030 4194304 285 input9 (by decide +kernel) (by decide +kernel) q lo hi

private def input10 : ℕ := 0x39844a8481d46984d205640432e30021698216acc389566285aa3024949861ca4c20e5262452930251418722a0c111506246a8304513988269cc4114e610c263125d31892a98c6924c63092631c45318d2298c01b4a610ca530c6129892e94c6164a62cb2531a51298f2694c7134a63892530a6921823490c3194861cc2430c61218b2c90c7154862caa43224d218f2690c8114860ce2330c6d1984368cc11b46614d2331265198c308cc81546638aa331a551990288cc81346618ea230a7511833a88c09d44614e223106d11863688c29b44628ca231c61118c3088c91744648b223245111823e84c01e42628ea131871098b3884c51c42628da131c6909923084c8984264cb213107d01833e80c49e40620f2030c7901853c80c21e40628ea031c71018f3680c71b40648d203246501943080c91840658ba032a5d01942e80c99d3e648e9f32274f9903a7cc79d3e64ce1f32a6cf995347cca1a3e648e9e32a70f1923878cb1b3c64cd9e32e68f1943478cb993c658e1d33268e9983474cc193a664d9c316b9052e412b9042e40eb9032e40ab9022e406b9012e402b9062d416b5052d412b5042d40eb5032d40ab5022d41cb106ac418b105ac414b104ac410b103ac422ad082b41ead072b41aad062b416ad052b426a9092a422a9082a41ea9072a41aa90aa9428a509a9424a508a9420a507a942ea10b2842aa10a28426a10928422a10c2742e9d0b2742a9d0a27436990d26432990c2643a950e25436950d25432950ea4438910da4434910ca443a8d0e234368d0fa243c890ea243e850f2143e811728352c094b0152c014b0a50c25430850c1d430650c2d3b0a4ec253b084ec1d3b0d4cc31330b4cc2933094cc412b0f4ac392b0d4ac312b1148c41230f48c39231246c451b1046c3d1b1444c4d131244c590b1542c510b1342c5d031640c64fb183ec5cfb193cc60f3193ac60eb1a38c68db2d758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage10 (q : ℕ) (lo : 758249334 ≤ q) (hi : q < 762443638) :
    Reach weight (range 132) 7 q :=
  certificate 758249334 4194304 265 input10 (by decide +kernel) (by decide +kernel) q lo hi

private def input11 : ℕ := 0x2a59889a3a7930973479308c2ed08d1f5841432c30a3d518024a4c110526008293083d49871ca4c09450608928310454184289cc4114e6288273183539813298c2984c61cb2631255318c2898c5974a634aa53046d21873490c21a48604d2430e6521883090c39848634ba431859218e2890c69448610e23304711984368cc11b46624d2331069198a328cc41946630c233205d198e2e8cc69746638b2332451198f288cc89346618ea230a7511843a88c19d44608ea23127111883888c29c44628da231869118a3488c6994463cc2231c61118d3088c61844648ba23225d11902e88c79744648b2231e5911912a88c99444648a2230a7d09863c84c21e42628ea131275098b3884c59b42640d2131a6909913284c81842658ba13265d09952c84ca1642624fa030a7d01843e80c49e40620f2031875018c3880c81b4063cda031a6d01923480c81a4063cd203266501952c80c79e3e638f1f32674f9923a7cc89d3e650e1f32470f996367cca1b3e64cd9f32674f1923a78c89d3c654e1e32670f1973678cb1b3c654d9e3286cf1973278cc1c3a660d9d33268e9983474cc9b38660d9c33268d98c5c82d720a5c82572085c81d72065c81572045c80d72025c8316a0b5a8296a095a8216a075a8196a055a839620d58831620b588296209588216207588495a11568415a0f568395a0d568315a0b56851521354849521154841520f548395216528554a145284d4a12528454a105283d4a175085942155085142135084942194e8613a174e8593a154e8513a1c4c86d321a4c86532184c8752a1c4a86d2a1a4a8652a1d48871221b48869221e468751a1c4686d1a1f44879121d4487d0a1e428114b0352c094b0152c014b0b50c29430950c21430750c19430c4ec2d3b0a4ec253b084ec1d3b0d4cc31330b4cc2933094cc452b104ac3d2b0e4ac352b0c4ac49231148c41230f48c39231246c451b1046c51131344c49131642c550b1442c4d0b1740c5903193ec60fb193cc60f3193ac60eb1a38c68db2d758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage11 (q : ℕ) (lo : 762443638 ≤ q) (hi : q < 766637942) :
    Reach weight (range 132) 7 q :=
  certificate 762443638 4194304 278 input11 (by decide +kernel) (by decide +kernel) q lo hi

private def input12 : ℕ := 0x22c7d7095328d309342bc800a5a60462c3081d618710acc290546187aa30c35518a18a8c38c546049a930a4549891ca4c30e52600aa830851418526a0c392506248a83163941891ca0c1164e6209a731445398a1e9cc3184c624ba631c4d318e2498c6924c6388a63066d29813694c31a4a60cd2531a51298e2694c7924a610da43006d21873490c31a48614d243046921893090c4184862cba431859218e2a90c69548640a243224921833a8cc29c46620da331669198a348cc61946634c2331e5d198e2e8cc91646644aa332051198f288cc31d44614ea23067511873888c29c4462cda23126d118a3488c81844638c2231a6111912c88c99544644aa230c7d09853e84c39e42614f213087909823c84c09e42630ea131871098c3684c8194264cc2132a5d09942e84ca9642618fa030a7d018a3c80c49e40638ea031e71018d3880c81b4064cd203246901913480cb1840654c2032661018f3c7cc71e3e64ce9f32474f9913a7cca9c3e650e1f32670f996367cca9a3e660c9f32c70f1953878c99c3c65cd9e32c6cf1953678ca1b3c65cd1e32c68f1983874cc9b38660d9c33268e18c5c82d720a5c82572085c81d72065c81572045c8356a0c5a82d6a0a5a8256a085a81d6a065a8156a0f58839620d58831620b588296209588216212568455a105683d5a0e568355a0c5685552145484d52125484552105483d5216528554a145284d4a12528454a105283d4a17508594215508514213508653a184e85d3a164e8553a1c4c86d321a4c86532184c8752a1c4a86d2a1a4a8652a1d48871221b48869221f468791a1d468711a1f44879121d448810a1f428790a0552c114b0352c094b0152c014b0b50c29430950c21430750c313b0b4ec293b094ec213b074ec39330d4cc31330b4cc2933094cc452b104ac3d2b0e4ac352b1248c45231048c3d231346c491b1146c51131344c49131642c550b1442c61031740c64fb183ec64f3183cc64eb1a38c68db2d758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage12 (q : ℕ) (lo : 766637942 ≤ q) (hi : q < 770832246) :
    Reach weight (range 132) 7 q :=
  certificate 766637942 4194304 271 input12 (by decide +kernel) (by decide +kernel) q lo hi

private def input13 : ℕ := 0x29832c040943cb448924ca4461f6242d1af23089591d4aa08192546146aa30051498126a4c0125262872931235498528a0c21450600a283123d418a1aa0c3174e610b2731051398a269cc6114e62c7a731659318a2c98c4964c630aa63185131823894c21b4a60cda53046d29883294c2194a62cc2531c5d298e2a94c7924a600ea43027121843690c39a48620ca430c65218d2c90c79548638aa431e51218d2890c21d4661ce23306711989368cc59a46628d23312691988348cc59946634c233166119912e8cc71746648b2331e59198f2a8cc99446644a233205119813e88c09e44618ea230a75118a3888c39c44618e2231869118b3488c51a44630ca232061118f3088c71844634c223225d11932c88c91644648aa23067d09823e84c71c4262ce2131c6d09913484c79a42638d213246509903284c91842644c2132c5d09942e84ca1642624fa03147901883c80c39e40638ea031a75018c3a80c89b40640da031c6d01923480c89a40648ca032c6101953080ca1840658ba032278f98f3c7cc71e3e634f1f32474f9913a7cca9c3e64ce1f32c6cf994367ccc1a3e65cd1f32c68f998327cc99d3c648e9e32e70f1963878ca9c3c65cd9e32c6cf1953678ca1b3c660c9e33070e99a3670cc9b38631720b5c82972095c82172075c81972055c8396a0d5a8316a0b5a8296a095a8216a075a8196a105883d620e58835620c5882d620a588256213568495a11568415a0f568395a0d568315a165485552145484d52125484552105483d5217528594a15528514a13528494a11528414a185085d42165085542145084d421a4e8653a184e85d3a164e8553a1c4c86d321a4c865321d4a8712a1b4a8692a1d48871221b4887d1a1e468751a1c4687d121e448810a1f428154b0452c0d4b0252c054b0052c31430b50c29430950c21430750c353b0c4ec2d3b0a4ec253b084ec39330d4cc31330b4cc2933114ac412b0f4ac392b0d4ac49231148c41231346c491b1146c55131444c4d131244c5d0b1642c550b1442c65031840c5d03193ec60fb193cc60f31b38c68e32d758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage13 (q : ℕ) (lo : 770832246 ≤ q) (hi : q < 775026550) :
    Reach weight (range 132) 7 q :=
  certificate 770832246 4194304 284 input13 (by decide +kernel) (by decide +kernel) q lo hi

private def input14 : ℕ := 0x5194aa0462042a0489f449c4a9e429048926a4348b522a7979173cb88d27524084ae30c29618514b0c08a586143ac30239598320a8c28f54600a2930e3d49802ca0c09550610a283143d41891ea0c68e5063072830e5539852a9cc3944e61c9a731645398d1c9cc0194c624ba631e4d318e2698c8924c600ea53027129853694c09b4a614d253126529883294c3194a628c2531e59298e2c94c6164a63ca253244d29912694c11c48624d2430a6921873290c71748640aa431a5521902890c794486449a4310711987388cc21c46624da331669198c328cc61846640b233265519902a8cc89446608fa23027d11893a88c39d44618ea231671118a3888c41c44630da23166d11883688c61a44630ca232061118f3088c71844648b223285511932a88c21f4262cea131475098f3684c71b42634da13246909933284c91942644ca13206509933084cb1742654ba13285d09952c84c39f40628f203127901883c80c71d40640e203226d01933480c89a40650ca032e6101963080ca9840650c2031e78f98e3c7cca1d3e64ce9f32474f996387cca9c3e650e1f32e6cf996367cca1b3e660d1f32a74f1933a78cb9c3c658e1e32a70f1963678ca9b3c660d1e33268e99a3670cc9b386197a0d5c831720b5c82972095c82172075c81972055c8396a0d5a8316a0b5a8296a095a8216a075a841620f58839620d58831620b588296213568495a11568415a0f568395a0d56859521554851521354849521154841520f5485d4a16528554a145284d4a12528454a185085d4216508554214508693a194e8613a174e8593a1d4c871321b4c86932194c8752a1c4a86d2a1d48871221b4887d1a1e468751a1f448791220428194b0552c114b0352c094b0152c014b0c50c2d430a50c25430850c1d430d4ec313b0b4ec293b094ec3d330e4cc35330c4cc2d33114ac412b0f4ac392b1348c49231148c511b1346c491b1544c51131344c5d0b1642c550b1940c61031740c64fb183ec64f3183cc68eb1b38c68e32d758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage14 (q : ℕ) (lo : 775026550 ≤ q) (hi : q < 779220854) :
    Reach weight (range 132) 7 q :=
  certificate 775026550 4194304 273 input14 (by decide +kernel) (by decide +kernel) q lo hi

private def input15 : ℕ := 0x61842a846a042a4429d4ca0489d48984a186445912d2389d490014b8c00b5a60852d30825698116b0c18f5661072b30239598122a8c38d5462c62a30051498126a4c3125260492930e45498622a4c3105262c7293143949891ca4c38e52608ba830259418428a0c313506248a8306613982309cc3974e618b2730a5939892a9cc3144e62c9a73184939833498c0994c62cb2631e49318e2498c21c4a610da53046d29843494c5194a61cca531e5929902a94c8944a64492530a6d21843690c49a48620d2430c69218a3090c79748634ba432255218f2a90c8144863ca2430c7519813a8cc49c4662cd2331469198b328cc51946638c233245d19902e8cc91646644b2332059198f2c8cc91546644aa3320551993288cc8944660cfa23047d11813e88c11e44624ea230e71118b3688c71a44630d2231e65118d3288c91844644c223285d11932e88c91744650b223265911922c88c29f42610fa13127909883c84c61d4263cda131c6d098d3684c89a42640d2131e6909923284c89942640ca13286109923084cb1742650ba132a5909893e80c39f40630f2031679018a3c80c49e40620f2031a7501903880c71c40648da03226d01903680c79b40650d203266901963280ca994065cc2032c6101953080c91e3e644f1f32874f9933a7cc91d3e65cd9f33068f9963a78ca1d3c64ce9e32e70f1963878ca9c3c650e1e32e6cf1963678cc1a3c660c9e33270e9993674cc1b3a668d9c3326ce1865e839720d5c831720b5c82972095c82172075c819720e5a8356a0c5a82d6a0a5a8256a085a81d6a1158841620f58839620d58831620b588296213568495a11568415a0f568395a0d5685d52165485552145484d5212548455217528594a15528514a13528494a1152861421750859421550851421a4e8653a184e85d3a1d4c871321b4c86932194c8752a1c4a86d2a1e48875221c4886d221f468791a1d4687d121e448810a0652c154b0452c0d4b0252c054b0d50c31430b50c29430950c21430d4ec313b0b4ec293b094ec41330f4cc39330d4cc31330b4cc452b104ac3d2b0e4ac4d231248c511b1346c491b1644c55131444c4d131742c590b1542c65031840c64fb183ec64f3183cc68eb1b38c68e32d758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage15 (q : ℕ) (lo : 779220854 ≤ q) (hi : q < 783415158) :
    Reach weight (range 132) 7 q :=
  certificate 779220854 4194304 298 input15 (by decide +kernel) (by decide +kernel) q lo hi

private def input16 : ℕ := 0x54ba05425cfa14c2390a44a2248b724095412148a081895c61842e3063169811ab0c08c586048ab3083d59841cacc30f546089a930c49498524a4c40f5263072931439498a18a4c21750610b2830259418926a0c5125061cb2731051398c269cc5134e63892731a4539803898c01a4c61cca63185d318d2c98c6164c62cb2631a55318c2a98c6934c610da53026d29883294c6974a630ba531c59298d2c94c8154a6449253067121823890c29b48628d243126921883490c59948620ca430e65218d3090c6184862cc2431461218f2c90c89548640aa431e5521902890c89348618ea330a7519813a8cc49c46630d2331669198e328cc61946628ca332061198f308cc71846634c233265d19922e8cc9164664caa33245519912a8cc19f4460cf223027911803c88c51d44618ea231671118a3888c79944638ca231a6511923088c89844650ba23285911942a88c02042624fa130e7d09863e84c49e42620f2130e79098e3a84c69d4262cea13206d098e3684c79a4264cca13226509953084ca1842658ba132a5d098b3e80c49f40620fa03187901893c80c71d40648e203266d01913680c81b4063cda03286901923480ca9940650ca032e6101963080ca1840648f1f32278f9963a7cca9d3e650e9f32674f997387ccb1c3e650e1f32e6cf998347ccc193e65ce9e32c74f1943a78cb9c3c654e1e32e6cf1963678cc9a3c660d1e33064f1993874cc1c3a668d9d3326ce9993474cd1b3861d7a065e8157a045e80d7a025e8057a005e839720d5c831720b5c82972095c82172075c83d6a0e5a8356a0c5a82d6a0a5a8256a125884562105883d620e58835620c5882d62145684d5a12568455a105683d5a0e5685d52165485552145484d5212548455217528594a15528514a13528494a1950861421750859421550851421a4e8653a184e875321c4c86d321a4c865321e4a8752a1c4a86d2a1f48879221d48871221b4887d1a1e468751a1f448791220428bd402a60ca582a9608a581a9604a580a961aa18628616a18528612a1872761a9d86276169d85276129d88a66209987a661c9986a661899892562295882561e9587256289189a4624918a236268d892362c898aa26288989a262e858b2162a858ca0630818c9f6307d8c9e634758d9c63471973ad758eadd53a97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage16 (q : ℕ) (lo : 783415158 ≤ q) (hi : q < 787609462) :
    Reach weight (range 132) 7 q :=
  certificate 783415158 4194304 308 input16 (by decide +kernel) (by decide +kernel) q lo hi

private def input17 : ℕ := 0x24512e1206d02a12a81810316b8c08a5c60862d30e2569811ab0c388586088ab30a4159811eacc58c566149aa30649518920a8c60d546187a931839498030a0c29650604aa831051418428a0c194506249a830c4d418a20a0c0984e610ba7316553988289cc6114e6347a730e6531893098c4184c638b2631a59318c2c98c7144c634a263224931843894c09c4a618da530a6d29843694c19b4a628ca531661298d2e94c8964a640aa531e5529922694c8934a610ea43007521843890c19c48608e243106d21843690c51a48620d2430e69218c3290c49948640ba431a5d21912a90c8154863caa43265121922890c89448640a2431e5121813c8cc01e46620ea330675198a388cc49c46628da33126d198d348cc61a4662cd2331c65198d328cc5994663cc2331c61198d308cc99746640ba33265919912c8cca154664caa33245519853e88c21f44608fa23007d11853c88c21e44604f2230079118b3a88c41d44630e2231471118e3688c69b44640d2231e69118d3488c89944640ca231e65118d3288c8984463cc2232a5d11942e88ca164464cb223285511804084c49f42628f213127909883c84c39e42640e2131e71098e3884c81b42648d213226909943284c99942658c2132a6109943084cb1742630fa03167d018a3e80c49f40630f2031679018a3c80c89d4063cea031c7501923880c81c4063ce203266d01923680c89b40640da032e6501963080ca984064cf1f32478f9913c7ccb9d3e658e9f32a74f9943a7ccb9c3e658e1f32a70f998347ccc193e65ce9e32a74f1943a78cb1c3c654e1e3306cf1973678cd1c3a664e1d33070e9993674c42f40ebd032f40abd022f406bd012f402bd002f41cb906ae418b905ae414b904ae410b9082d41eb5072d41ab5062d416b5052d412b5092c422b1082c41eb1072c41ab1062c42aad0a2b426ad092b422ad082b41ead0baa42ca90aaa428a909aa424a908aa42ea50b2942aa50a29426a50ca8430a10ba842ca10aa84369d0d274329d0c2743a990e26436990d2643c950ea5438950da543e910f2443a910e2443e8d0f2343a8d0fa243c89102145ea05530054c214b0752c194b0552c114b0352c35430c50c2d430a50c25430e4ec353b0c4ec2d3b114cc41330f4cc39330d4cc492b114ac412b0f4ac51231348c49231446c4d1b1246c59131544c51131742c590b1542c65031840c64fb1b3ac68eb1b38c68e32e75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage17 (q : ℕ) (lo : 787609462 ≤ q) (hi : q < 791803766) :
    Reach weight (range 132) 7 q :=
  certificate 787609462 4194304 320 input17 (by decide +kernel) (by decide +kernel) q lo hi

private def input18 : ℕ := 0xd32d083085c60072d30a29618220acc38e566206ab30c35598a16acc29254600aa930651498426a4c39252600c283005d41842ca0c49450614a2831849418b24a0c1194e614c273125939872a9cc4144e63892731a4139833898c09b4c614ca630e61318c2c98c7154c638a263224d31833a94c09d4a610e253106d29863694c29b4a60cda53166929893494c39a4a62cca531465298b3094c8174a648b2532059298f2c94c9144a640a253244d29843a90c19d48608ea430e7121863890c21c48624da430c6d21853690c59a48628d2431265218d3090c61848640ba431e5d218e2e90c79548648a243225121902890c09f46600f233127519843a8cc49b46620da331669198e328cc89846634c233245d19922c8cca1546618fa230a7d11843e88c09f44614f2231475118c3888c59c44638da231a6d118b3688c79a44638d2231a6911903288c99844648c223226111903088cb1744650ba23285911824084c0a0426010213167d09893e84c59e42628f2131079098e3a84c61d42648da13226d09903684c99a42644d213266509923284cb9842654c213167d018a3e80c71e40630f2031e75018e3a80c89c40648da03286901973280ca194065cc2032c6101933c7cc91e3e644f1f32e74f9963a7cca9d3e650e9f3306cf997367ccc9a3e660d1f32c74f1953a78cc1c3c65ce1e32c70f1983678cc1a3c660e1d3346ce9895e8217a075e8197a055e8117a035e8097a015e8017a105c83d720e5c835720c5c82d720a5c82572105a83d6a0e5a8356a0c5a82d6a0a5a84d62125884562105883d620e58835620c588595a15568515a13568495a11568415a0f5685d52165485552145484d5212548614a17528594a15528514a135286942195086142175085942155086d3a1a4e8653a184e875321c4c86d321a4c87d2a1e4a8752a1c4a87d221e48875221c4887d1a1e46881121f448791220428bd402b604a980aa600a9842960ea5832960aa58229606a5872861aa18628616a18528612a1882761e9d872761a9d86276169d88a66209987a661c9986a66249588a5620958a2462691892462a8d8a236268d892362e898b2262a898a2262e858b21632818c20634798d9d634758d9c6347197bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage18 (q : ℕ) (lo : 791803766 ≤ q) (hi : q < 795998070) :
    Reach weight (range 132) 7 q :=
  certificate 791803766 4194304 302 input18 (by decide +kernel) (by decide +kernel) q lo hi

private def input19 : ℕ := 0x34750a513a78fa31285d990e46c08e27524084ae30a2d698612b4c1115661872b30a4d518b1ea8c40f546209293124149822ea0c41650620aa830855418e20a0c09a4e600d27302653985309cc4974e61cba73145939872a9cc4944e6389273027131853698c4994c640aa631a55318f2898c6944c6489a63087529853894c49b4a61cda531469298c3294c5994a628ca53245929902a94c7954a64ca2530c7521803a90c39c48620da431669218a3490c59948628ca431a61218c3090c8164863cb243205521843c8cc19e46608f23302791989388cc41c4661ce233146d198f328cc81846650ba33265d19912e8cca1646648b233285519932a8cc99446614fa230e7911853c88c19e44630ea23147511893a88c69c44630e2231c6d11903488c8194463cca23226111962e88c120426010213167d098c3c84c59e42624f2131a75098c3a84c89b42650d213266509973084cb1842654c2132861098e3e80c69f40630fa03167d018d3c80c61e40648ea03267101913880c99b40648da03226d01973480ca9a4065cca032a6501973080c99e3e648f1f32c74f9943a7ccc1c3e664d1f33068f9963a78cc1c3c65ce1e3326cf1983678cc9a3c664e1d3346ce9895e8217a075e8197a055e8117a035e8097a015e8017a105c83d720e5c835720c5c82d720a5c82572115a8416a0f5a8396a0d5a8316a0b5a84d62125884562105883d620e588356216568555a145684d5a12568455a105683d5a185485d52165485552145484d52185285d4a16528554a1452869421950861421750859421c4e86d3a1a4e8653a184e875321c4c86d321f4a8792a1d4a8712a1f48879221d4887d1a1e46881121f448791220428bd40ab600ad81aa604a980aa600a9842960ea5832960aa5822961ea1872861aa18628616a1882761e9d872761a9d862762299882661e998726626958925622958a2462691892462a8d8a236268d8ba262c898aa262e858b21632818c206347d8d1e636758d1d6367197bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage19 (q : ℕ) (lo : 795998070 ≤ q) (hi : q < 800192374) :
    Reach weight (range 132) 7 q :=
  certificate 795998070 4194304 273 input19 (by decide +kernel) (by decide +kernel) q lo hi

private def input20 : ℕ := 0x7974ea4461f6246902e2327d71174ea8808b5c60882c30e2d618320acc2125462082a30e41518c1aa8c58d5462892931049498624a4c59152624aa831645418c20a0c2194e608c273165d39892e9cc3974e620b2731655398c289cc5144e63c82730271318a3298c6184c640b2631e59318e2c98c8944c6409a630c7529843a94c19d4a610e253106d29922e94c9964a648b253265529912a94c8154a648a253225129853a90c19d48604ea430a7121883690c39b48634c243205d218f2e90c99548644aa43067d19833c8cc41d46618ea3312711988388cc81946648c233226119942e8cca9646650b233265919942a8cc99546618fa23067d11863c88c21e44630ea231871118b3888c71b44634da231e69118e3488c8194464cc223088109804084c61f4262cfa13127d098c3c84c49e4263cea131c7509913884c99b42648da13206d09943484c91a42654ca132a61098e3e80c69e40648ea03247101933680cb9a40658d203286901973280cb1940648f1f32e74f9963a7ccc9a3e660d1f33070f1993678cc1b3c664d1e33470e9993874cd1b3a6297a095e8217a075e8197a055e8117a035e8097a015e8017a115c841720f5c839720d5c831720b5c82972125a8456a105a83d6a0e5a8356a0c5a82d6a1358849621158841620f58839620d5885d5a16568555a145684d5a12568455a10568615217548595215548515213548614a17528594a15528514a1a5086542185085d421c4e86d3a1a4e8653a184e875321c4c86d321f4a8792a1d4a87d221e48875221f468791a204487d1220428bd412b602ad802b606a9812a602a9802a610a583a960ca582a9608a5882861ea1872861aa18628616a188a76209d87a761c9d86a76189d88a66209987a661c9989a56249588a562a918a24626918b2362a8d8a236268d8ba262c898aa2630858ba1632818c206347d8d1e636758d1d6367197bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage20 (q : ℕ) (lo : 800192374 ≤ q) (hi : q < 804386678) :
    Reach weight (range 132) 7 q :=
  certificate 800192374 4194304 263 input20 (by decide +kernel) (by decide +kernel) q lo hi

private def input21 : ℕ := 0x18c4eb443a04aa04a9e48984d9f5c40c72d30a2d698120b0c18e5861462c30055598122acc38f566107ab3123559832ea8c3145462c8aa3065d49852aa4c215526308293183949872ea0c2175060cba83105941882aa0c6925060cca7302653988309cc3984e60cc2731455398c289cc5944e6389a731c4939833a98c11d4c604ea63067131843698c39a4c61cca631e5d318e2c98c7154c618ea530a7529813a94c31c4a620da530c6d29893494c7194a630ca531e5d29932c94c8164a608f2430c75218a3890c49b48620da431669218d3290c81848640ba43245921932890c19f46600fa33087919803c8cc59d46628e2331c6d198c368cc81a4663cd2332065198d328cc8984663cc2332a5919942c8cc99646620fa230c7d11833e88c41e4461cf2230879118c3a88c71c44634e2231c6d118d3688c81a4463cd2232265118f3288c91844650ba230a8109844084c1a04260902130081098c3e84c51e42648e213266d09963484ca9a42650d2132e6509963284cb9842658c2131c7d018f3c80c71e40634f203227501973480cb1a40654d2032e6501953280c99e3e648f1f32e74f9963a7cca9d3e660e1f3326cf998367ccb9d3c660e1e3326cf1983678cd9c3a668e1d33270e98b5e8297a095e8217a075e8197a055e8117a035e8097a015e84572105c83d720e5c835720c5c82d72125a8456a105a83d6a0e5a8356a0c5a851621358849621158841620f58839620d5885d5a16568555a145684d5a12568455a185485d5216548555214548654a185285d4a16528554a1452869421950861421c4e86d3a1a4e8653a1e4c875321c4c86d321f4a8792a1d4a87d221e48875221f468791a20448810a2f506ad812b602ad802b608a981aa604a980aa600a98529612a5842960ea5832960aa5882861ea1872861aa186286229d882761e9d872761a9d892662299882661e9987266289589a5624958aa46289189a462c8d8aa36288d89a362e898b2262a898ca1630858ba1632818c206347d8d1e636758d1d6367197bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage21 (q : ℕ) (lo : 804386678 ≤ q) (hi : q < 808580982) :
    Reach weight (range 132) 7 q :=
  certificate 804386678 4194304 278 input21 (by decide +kernel) (by decide +kernel) q lo hi

private def input22 : ℕ := 0x40e1f5622c8a854210da65423cea35224d0a34a2392302061979801cb8c20c5a60862d3024561851eb0c411566088ab30a4159842ca8c5925462c7aa3143d51891ea8c215526209a930e49498922a4c60f5263072930a6141862ea0c2965060cd27312613988309cc4974e62caa731a51398f249cc01c4c628ca631c5931912898c09e4a60cea530a7129883694c8974a640ba53225929833c90c59c4862cda431669218d3290c79848638c2431a6121922e90c89748640ba43285921942a90c29f4660cfa330c7919813c8cc51d46628e2331c6d1990348cc79a46638d2331a691990328cc79946644c233285d19932e8cca9646650b233285519804088c31f44614fa23127911853c88c69d44628ea231a71118e3688c69b44648d2231e6911933288c91944644ca232c6111953088c9984461902130a8109824084c0a0426010213167909913a84c71d4264ce213207109933684c89b42658d213286909973084cb1842640f2031e79018e3c80c69e40644ea03267101963680cb9a40658d203306501973280cb1e3e654f1f32678f9983a7ccc9b3e664d1f33074f1973a78cd1b3c664d9e33470e98b5e8297a095e8217a075e8197a055e8117a025e8057a125c84572105c83d720e5c835720c5c82d72135a8496a115a8416a0f5a8396a0d5a8316a145884d62125884562105883d6217568595a15568515a13568495a11568615217548595215548515219528614a17528594a155286d421a508654218508753a1c4e86d3a1a4e8653a1f4c879321d4c871321b4c87d2a1e4a8752a1f48879221f468791a21448811220428bd402c606ad812b602ad802b60aa9822a606a9812a602a9802a614a584a9610a583a960ca588a8620a187a861ca186a8618a188a76209d87a761c9d86a76249988a66209987a66289589a5624958b2462a918a24626918b2362a8d8a2362e898b2262a898ca1630858ba1632818d1f636798d1e636758d1d6367197bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage22 (q : ℕ) (lo : 808580982 ≤ q) (hi : q < 812775286) :
    Reach weight (range 132) 7 q :=
  certificate 808580982 4194304 269 input22 (by decide +kernel) (by decide +kernel) q lo hi

private def input23 : ℕ := 0x20ca05c260da052258eb12004171811cb8c18d5c6086ae3102d71861cb4c20e5a62072c31241598720acc30f56620aa931449498924a4c591526307a93145941892aa0c4945063492831c454182349cc6954e63c9a731e4539863698c5194c638c263186131902e98c9164c644b263245131833c94c11e4a620ea530c71298b3694c49b4a620da531c6529932e94c9964a648aa53067d21813c90c41d4862cda431a69218c3490c69948638c243225d21932a90c99448614fa33067d19873c8cc31e46610f2332069198f348cc69a46648ca3320651991308ccb1746650ba330e7d11863e88c51e44624f2231c75118c3a88c79c44640da231e6d118e3688c81a4463cd223266511953088cb174461d02130c8109844084c1204260502131c7d098d3e84c59f42628fa131c79098d3c84c61e42648ea13227509933884c81c42650da13266d09943484cb994265cc2131c7d01903c80c89d4065cda032c6d01973480cb1a4065cca032c78f9943c7ccc1d3e65ce9f33270f998387ccd1b3e664d1f33470f1993878cd1b3c664d9e33670e99a3874c62f416bd052f412bd042f40ebd032f40abd022f406bd092e422b9082e41eb9072e41ab9062e426b5092d422b5082d41eb5072d41ab50aac428b109ac424b108ac420b107ac42ead0b2b42aad0a2b426ad092b432a90c2a42ea90b2a42aa90a2a434a50ca9430a50ba942ca50aa9436a10d28432a10c2843a9d0e274369d0d274329d0fa643c990ea6438990fa543c950fa443c91102343e8d0f234428910224408500ac600b1822b606ad812b602ad802b60aa9822a606a9812a602a9802a616a58529612a5842960ea58329622a1882861ea1872861aa188a76209d87a761c9d892662299882661e998a2562695892562c918aa46289189a462e8d8b2362a8d8a2362e898b22632858c216367d8d1f636798d1e6367597bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage23 (q : ℕ) (lo : 812775286 ≤ q) (hi : q < 816969590) :
    Reach weight (range 132) 7 q :=
  certificate 812775286 4194304 259 input23 (by decide +kernel) (by decide +kernel) q lo hi

private def input24 : ℕ := 0x8512b20225798122b4c20e5a61862d30a4161811eb0c31056618aaa31449518d1ea8c58f5461cba93085d49872ca4c39750628b2831055418d26a0c71250618d2730269398b2a9cc8934e60cea63047531833898c49b4c624d263245931902898c09f4a624ea531671298a3894c61b4a624da531c65298c3294c8984a64caa53007d218a3a90c49d48630e243147121893890c41c48624da432261218f3090c99748648ba43285921932c90ca154861cfa330c7d19853e8cc41e46630ea331675198a3a8cc69b46644d23320691992328cc8994664cc233226119952e8cc49f44618fa231679118a3c88c69d44630ea231e71118d3888c81b4463cda23246911913488c99944658c2232a6111943088cb174461d02130c8109854084c2204260902131c7d098c3e84c91d42644ea13247109913884ca9b4265cd2132a6909943484cb9942658ca132e6109903c80c79e40638f2031a7901923a80c89d40658e2032a7101943880c99c4065cda032c6d01973480cb1a40654f1f32878f999387ccc1c3e668d9f33074f1993878cc9b3c66ce1d318bd05af414bd04af410bd03af40cbd02af408bd09ae424b908ae420b907ae41cb906ae418b909ad424b508ad420b507ad41cb506ad42cb10aac428b109ac424b108ac420b107ac42ead0b2b42aad0a2b426ad0caa430a90baa42ca90aaa434a50ca9430a50ba942ca50e28436a10d28432a10c2843a9d0e274369d0d274329d0fa643c990ea6438990fa543c950fa443c91102343e8d10a2440891021404b180ac600b182ab608ad81ab604ad80ab600ad832a60aa9822a606a9812a602a9802a618a585a9614a584a9610a583a9622a1882861ea1872861aa188a76209d87a761c9d8926622998a2562695892562c918aa4628918ba362c8d8aa362e898b22632858c21634818d9f6347d8d9e634798e1d6367597bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage24 (q : ℕ) (lo : 816969590 ≤ q) (hi : q < 821163894) :
    Reach weight (range 132) 7 q :=
  certificate 816969590 4194304 258 input24 (by decide +kernel) (by decide +kernel) q lo hi

private def input25 : ℕ := 0x6104eb04c9e469449137042d1b123269891d3cb880095e61042f3081d798320b8c0115a60482d30449618024b0c0945661c92b30a51518a26a8c5125462c7aa30c5d49852ea4c71152620c283165d41892ca0c4165062ca2831e494180369cc11a4e620ca731261398a2e9cc6964e634aa7318553990289cc7944e61cda631469318c3298c9164c644b2631e5931902a98c19f4a60cf2530279298b3894c51c4a624e253186d298b3694c49b4a634d253206529942c94c29f48608fa43007d218a3a90c39d4862cda431e6521903090ca1748650aa430a7d19893c8cc31e46610f2331675198a3a8cc71c46640da331c6d1991348cc79a46640ca331e651993308cca964660d0223167d11873e88c59e44638ea23187511913888c79c44648da23226d118f3688ca1a44644d2232e6111953088c420426190213088109834084c71f42630fa131c79098d3c84c91d4263cea132c6d09933684cb1a42658ca13207d018f3e80c91e4063cf203287501953680ca1b40660d2032e6901963c7cca1e3e660e9f33270f998387ccc9d3c660e9e33270f19a3678c330418bd05af414bd04af410bd03af40cbd02af426b9092e422b9082e41eb9072e41ab90a2d426b5092d422b5082d41eb5072d42eb10b2c42ab10a2c426b1092c422b1082c41eb10c2b42ead0b2b42aad0a2b426ad0d2a432a90c2a42ea90b2a434a50ca9430a50ba9438a10da8434a10ca8430a10ea74389d0da74349d0fa643c990ea643e950f2543e910f244408d10a244089012c602b1802c60aad822b606ad812b602ad802b60ca982aa608a981aa604a980aa600a98629616a58529612a5842960ea588a8620a187a861ca189276229d882761e9d8727626998926622998aa56289589a5624958ba462c918aa4628918ba362c8d8aa3630898ba2632858c21634818d9f6347d8d9e634798e1d6367597bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage25 (q : ℕ) (lo : 821163894 ≤ q) (hi : q < 825358198) :
    Reach weight (range 132) 7 q :=
  certificate 821163894 4194304 258 input25 (by decide +kernel) (by decide +kernel) q lo hi

private def input26 : ℕ := 0x14b986423482758214f2256250ea352264fa348268db123885711550ac9027524083af3081979811cb8c18d5c60082d3023d698024b0c09756604a2b3084d598924acc49156620aaa31849518b24a8c2175260cba931455498d24a4c6125263882931a41498e1ea4c29950620c283165d418c2ca0c5965062caa831c4d4185349cc3994e618ca731661398e2e9cc5974e638ca631e61318e3098c9174c640ba631e5d31932c98c9144c604fa53067929813c94c01e4a628ea531671298a3694c7194a648c253285d29932c94c31f48608fa43027d21803e90c59c4863cd2431a6921913290c8194863cca43246121913090ca9748650ba43285921942a90c41f46614fa33147919893c8cc41e46618f2331675198a3a8cc71c46634e233206d198f348cc99946654c233286119804288c1a0446090223167d118c3c88c59e44628f2232075118f3a88c69d44644e223207111923688c79b44650d223266911943288cb1844650c223108109874084c32042638fa132079098d3c84c91d42658da13266d09963284c81f40638fa03247901913c80c81e40658ea032c7101953880cb9b40658da032a6d01983480cc194065cf1f32a78f9983a7ccc9c3e664d9f3346cf18760819820560811820360809820160801820e5e8357a0c5e82d7a0a5e8257a085e81d7a065e84d72125c84572105c83d720e5c83572155a8516a135a8496a115a8416a0f5a85d62165885562145884d62125884562185685d5a16568555a14568695219548615217548694a19528614a1c5086d421a50865421d4e8713a1b4e8693a1f4c879321d4c87d2a1e4a87d221e488851a20468851220448c141ac604b180ac600b1832b60aad822b606ad812b602ad802b60ca982aa608a981aa604a980aa618a585a9614a584a9610a583a9622a1882861ea187286249d88a76209d87a762699892662a958a25626958ba462c918aa462e8d8b2362a8d8ca2630898ba2632858c21634818d9f6347d8d9e634798e1d6367597bae75aeb1d5baa7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage26 (q : ℕ) (lo : 825358198 ≤ q) (hi : q < 829552502) :
    Reach weight (range 132) 7 q :=
  certificate 825358198 4194304 273 input26 (by decide +kernel) (by decide +kernel) q lo hi

private def input27 : ℕ := 0x18829582288b92229d71060ebcc58e5862482b3066151882ea8c39654614b2a31a41518130a4c49752628b2930e59498c26a4c5135263892931849498c22a4c68f52608ca831261418830a0c61750620ba831659418d28a0c8135063c92831e454183369cc41a4e614d2731e59398e2c9cc7954e644a2732051398f289cc8134e63c9a73007d31833c98c09e4c638ca631665318e3098c8174c644b263285531932a98c29f4a624ea531871298a3894c69b4a630da53166d29903494c71a4a640ca531e65298d3294ca974a650ba53265d29942c94c39e48610f243067921823c90c59d48628ea431075218a3890c81a4863cd2431a6921903290c99848644c2432c5d21942e90c99748654b243008119873e8cc31f46624f233107919873c8cc31e46634ea331875198b3a8cc79c46638e233206d198e368cc89a46640d23324651991328cc99846654ba33008511844088c02044630fa23167d11883e88c59e44640ea231e75118e3a88c91c44640e2231e7111923688ca1a44658ca232e6111963088c4a04262102130e81098f3e84c71f4263cf2131c79098d3c84c91d42658e2132e6d09953684ca1b4265cd2132e6509923e80c89f4063cfa03267901923c80cb1d40654ea032e7101963880cb9b40660d2032e78f9963c7ccc9d3e660e9f33270f999367ccd1d3c664e9e33074f1993878cd1b3c66ce1d30cc5043040ec1033040ac10230406c10130402c1003041cbd06af418bd05af414bd04af410bd03af428b909ae424b908ae420b907ae41cb906ae42cb50aad428b509ad424b508ad420b507ad42eb10b2c42ab10a2c426b1092c422b10c2b42ead0b2b42aad0a2b434a90caa430a90baa436a50d29432a50c2943aa10e28436a10d28432a10ea74389d0da743e990f2643a990fa543c95102443e910f244428d1023442891022460a11630358c09630158c01630656c155b0456c0d5b0256c055b0056c1d530654c15530454c0d530254c354b0c52c2d4b0a52c254b1250c45431050c3d430e50c493b114ec413b144cc4d33124cc592b154ac512b134ac5d231648c55231746c591b1546c65131844c5d131942c610b1a40c6cfb1a3ec6cf31a3cc70eb2f75ceb5d63ab7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage27 (q : ℕ) (lo : 829552502 ≤ q) (hi : q < 833746806) :
    Reach weight (range 132) 7 q :=
  certificate 829552502 4194304 297 input27 (by decide +kernel) (by decide +kernel) q lo hi

private def input28 : ℕ := 0x184ceb110a614aa1244d3aa12c5d32912e652291228522812469a91436d0899e6440462f30a21798210bcc20d5c60492d30059618a1ab0c58c5860ca2b31045598c20acc09854610baa3144d518d22a8c611546347aa3046149852ea4c6935263092931c45498e1ea4c01b50600d2830865418930a0c29850628ba831655418e26a0c69350608ea7302753981389cc31b4e610da73046d3988329cc3994e618ca731661398a309cc7974e638ba731a5d398f2a9cc7154e640a273067931893a98c31d4c630da631c65318d3298c9974c64cb263245531853c94c19e4a604f2531471298e3694c69b4a630da53166d298f3494c8194a63cca532c5d29952c94ca164a650aa53067d21843c90c61d48624ea431c71218b3890c71b48634da43226921903490c79a48634d243226521923090ca9748650ba4302811980408cc51f46624fa33107d198b3c8cc51e46624f2331079198e3a8cc69d46640e2331e71198e388cc89b46640da331e6d1993348cc91a46644d23320691992328cca98466090a23008511854088c1a0446050223187d118b3e88c51f44634f223147911903a88c79d44638ea231a75118f3888c91b44650d2232e6511963288ca994465cc2232c6111953088c5204262102130e8109864084c81f42638fa132279098e3c84c69e42648ea132c7109953884ca1c4265cda13286d09983484cb9a42648fa03227d01933c80c89e4065cea032c7501943a80cb1c40654e203306d01973680cc1a40660ca032e78f9963c7ccd1d3e664e9f33074f99a387ccc9c3e66ce1e33270f187628198a05628118a03628098a01628018a0960821820760819820560811820360809820160801820e5e8357a0c5e82d7a0a5e8257a085e81d7a155c85172135c84972115c841720f5c8596a155a8516a135a8496a115a8416a0f5a85d62165885562145884d6212588655a185685d5a16568555a1456869521954861521b528694a19528614a1d50871421b508694219508753a1c4e86d3a1f4c87932204a87d2a1e4a881221f488851a20468851220448c55828558c11630358c09630158c01630656c155b0456c0d5b0256c055b0854c1d530654c15530454c0d530d52c314b0b52c294b0952c49431150c41430f50c493b114ec5133134cc4933164ac552b144ac4d2b1748c59231548c5d1b1646c65131844c650b1842c6d031a40c6cfb1a3ec70f31b3cc70eb2f75ceb5d63ab7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage28 (q : ℕ) (lo : 833746806 ≤ q) (hi : q < 837941110) :
    Reach weight (range 132) 7 q :=
  certificate 833746806 4194304 321 input28 (by decide +kernel) (by decide +kernel) q lo hi

private def input29 : ℕ := 0x38751a511845c9050ebcc10f5c6245ae30a4569891cb4c114586189ac3044d618c1cb0c58d58610aab30655598230a8c31654620aaa30e55518d22a8c2185262cb2930e59498c2aa4c6925263c82931c3d498038a0c11b50614d2830469419126a0c6935063c8a83067539823a9cc19c4e608e273046d398a349cc49a4e630c2731661398d2e9cc7964e63caa73027931873a98c31d4c628e2631271318c3698c59b4c628da631c69318d3298c6194c644c263206131942e98c9174c648b2630e7d29833e94c41e4a614f253087929833c94c61d4a62cea531475298e3894c69c4a62ce2531471298e3694c69b4a630da531c69298d3494c8194a63cca53226129952c94ca164a620fa430e7d21833e90c49e4861cf2430c7921853c90c21e48630ea431675218a3a90c71c48630e2431e6d218d3690c91a48644d243206921913290c8194863cca43286121933090ca9748650ba432a59218b3e8cc49e46620f2331c75198d3a8cc81c46638e2331a711993348cc89a46650ca3326651995308cc1a1446190223068111824088c61f4462cfa23147d118e3c88c69e44630f223167911923a88c89d44640ea23267111943688c99b44648da23226d11973488cb1a44654d223286911973288cb1944654ca23286511973088c5a0426290213128109884084c3a04263cfa131c7d098d3e84c91e42644f2132079098f3c84c91d42654e2132e6d09953684ca1b42660d2132e6909983284c91f40640fa031e7d01913c80cb9d40658ea03287501973880cb1c40660da032e6d01993480cc1a40660f1f32e78f99a3a7ccc9d3e660e9f33670f99a387ccc9d3c66ce1e310c503b140cc502b1408c501b1404c500b1400c504b0410c103b040cc102b0408c101b0404c100b0400c107af41cbd06af418bd05af414bd04af410bd0b2e42ab90a2e426b9092e422b9082e41eb90bad42cb50aad428b509ad424b508ad420b50bac42cb10aac428b109ac424b10cab430ad0bab42cad0aab436a90d2a432a90c2a438a50da9434a50ca9430a50ea8438a10da8434a10ca843c9d0ea74389d0da743e990f26440950fa543c95102443e9110a34408d10a24408918ab0500b582ac608b181ac604b180ac600b183ab60cad82ab608ad81ab604ad842a60ea9832a60aa9822a61aa58629616a58529612a58928622a188286269d89276229d8a2662699892662c958aa5628958ba462c918aa462e8d8b23632898c22632858c21636818d206367d8e1e636798e1d65eeb9d6bac7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage29 (q : ℕ) (lo : 837941110 ≤ q) (hi : q < 842135414) :
    Reach weight (range 132) 7 q :=
  certificate 837941110 4194304 332 input29 (by decide +kernel) (by decide +kernel) q lo hi

private def input30 : ℕ := 0x69546b848953eb8438954ac46984ea843224ea0499e48a04c9f449846976e43142f22c8d791748b88082626187ae3063d718a18b8c0135a60892d30645698720b4c2905a61872d31635698328b0c113586049ac30c4961842cacc4155663092b30069518332a8c594546349aa3184d518b26a8c79054604ca93145d498a2ca4c51552624aa93184d498d24a4c21b5060cda830c69418434a0c09a50618ca831661418930a0c59750628ba831e51419026a0c7935063c928302753982389cc01c4e620da730a6d3988329cc6984e62cc273146139902e9cc7174e644b273205939922a9cc8154e63caa7322513990289cc8934e610fa63067d31853c98c49d4c618ea631471318e3498c7994c648c2631e6131942e98c9974c648ba632a5931833e94c09f4a624f2531079298b3a94c71c4a630e2531e6d298e3694c69b4a630da531e6929913294c9984a658ba532a5d29942e94ca164a624fa43107d21873e90c49e48618f2430a79218c3a90c59d48640da431a6d21913490c79a4864cca432a6121943090c99848658ba432a5d21942e90ca964860902330081198b3e8cc49f46620fa331879198a3c8cc49e46634ea3320711991368cc81b4663cda3328691995328cca194664cca332a611994308cc2214460d0a230e8111864088c2a04461102230681118e3e88c69f44630fa231c79118d3c88c91d44644ea232075118f3a88c99c44648e223227111943688c99b44648da232e6911953488cb9944654ca232e61118b4084c520426250213108109874084c91f42644fa131e7d09923c84c89e42640f2132c7509943a84c99d4265ce2132c7109953884cb9b42654da13306909923e80c89f4064cf203247901913c80cb9d40658ea032e7101963880cc1b40664d2033078f9973c7ccc9d3e66ce1f33470f99b3a78cd1d3c664e9e33670f19a3878c4b1410c503b140cc502b1408c501b1404c500b1400c50530412c1043040ec1033040ac10230406c10130402c10030420bd07af41cbd06af418bd05af414bd04af42cb90aae428b909ae424b908ae420b907ae42eb50b2d42ab50a2d426b5092d422b50c2c42eb10b2c42ab10a2c426b10d2b432ad0c2b42ead0b2b42aad0daa434a90caa430a90e29436a50d29432a50c2943aa10e28436a10d2843e9d0f2743a9d0e274369d0fa643c99102543e9510244428d1023442891022462ac140ad600b582ac608b181ac604b180ac600b1842b60ead832b60aad822b606ad842a60ea9832a60aa9822a61ca586a9618a585a9614a589a8624a188a86289d89a76249d8a2662699892662e958b2562a958a2562e918b246308d8ba3632898c22632858da0634818e1f6367d8e1e636798e1d65eeb9d6bac7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage30 (q : ℕ) (lo : 842135414 ≤ q) (hi : q < 846329718) :
    Reach weight (range 132) 7 q :=
  certificate 842135414 4194304 355 input30 (by decide +kernel) (by decide +kernel) q lo hi

private def input31 : ℕ := 0x1444fb2134791a71187da91b40c085a95c48d3a820e21798026b8c2135a61c8ad30645698820b4c58d5a62c62d30455618028b0c3925862082c3046159882cacc2155661ca2b31a41598e1eacc21954608caa31459518b2aa8c6935462c9aa30669498532a4c21952618c293145949892ca4c5155262ca2931e4d498d26a4c613526349293046d418136a0c41a50634ba831c59418d2ca0c81550630aa831e51418e28a0c813506409283047539813a9cc31c4e614da7314693988349cc39a4e62cca731a61398b309cc9164e640aa731e553991289cc7944e610fa630a7931833c98c51d4c618ea631871318b3898c51c4c624e2631a6d318a3698c8194c63cca63246131903098c7984c654ba632a5931942c98c39f4a618fa53127929863c94c29e4a62cea531c71298d3894c61c4a634da53246529923094ca974a60102430e7d218a3c90c41e48614f2431c71218d3890c81b4863cda431a6d21933490c89a48640d243246521913290cb1848654c243286121933090c0214660d023302811980408cc59f46628fa331879198a3c8cc49e4663cea331a751991388cc81c4663ce233206d1994348cc99a46658ca332a651994328cc99946654c233286119844288c1a1446050a23008511884088c3204461502230681118e3e88c69f44630fa231a79118c3c88c99d44648ea23227511903a88c79d4464ce223227111953688c99b44648da232e6911953488ca1a4465cca232c65118c4084c520426250213247d09913e84c99e42644f213207909963a84ca1d4264cea132c7109953884ca1c4265cda132c6d09983484c91f40644fa03287901973a80cb1d40654ea03306d01993480cd9d3e668e9f33274f99b387ccd1c3e66ce9e33274f19b3878c332412c5043140ec5033140ac50231406c50131402c50031416c10530412c1043040ec1033040ac10230406c10130402c10030420bd07af41cbd06af418bd05af414bd0bae42cb90aae428b909ae424b908ae420b90bad42cb50aad428b509ad424b508ad430b10bac42cb10aac428b109ac434ad0cab430ad0bab42cad0e2a436a90d2a432a90c2a438a50da9434a50ca943aa10e28436a10d2843e9d0f2743a9d0e2743e990f264409510a44409110a34408d10a24408918ab0504b580ad600b5832c60ab1822c606b1812c602b1802c610ad83ab60cad82ab608ad852a612a9842a60ea9832a60aa987a961ca586a9618a585a9626a18928622a18a276269d892762a998a26626998ba562c958aa562e918b246328d8c2362e8d8ca2630898da0634818e1f6367d8e1e636798e1d65eeb9d6bac7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage31 (q : ℕ) (lo : 846329718 ≤ q) (hi : q < 850524022) :
    Reach weight (range 132) 7 q :=
  certificate 846329718 4194304 344 input31 (by decide +kernel) (by decide +kernel) q lo hi

private def input32 : ℕ := 0xa173cb443984eb0451b4aac441d4ea8489f4ca44a9d6842d33122e7d891948b88008606042b03042d79851eb8c50e5c608a2d31045698c1cb4c3165661ca2b3104d598c24acc51256608d2a30265518530a8c616546349aa30c65498c2ea4c6945264492931c49498f20a4c01d50610e283086d418336a0c11b50614d2830869418832a0c31950614ca832055418e2aa0c894506409a8302753988389cc39c4e618e2730871398a349cc49a4e620d2731a61398f2e9cc7964e648aa732255398f2a9cc9144e644a273067d31803e98c29e4c610f263067931813c98c49d4c638da631a6d318c3698c59b4c63cd2631c6931913298c7994c638ca63226131942e98ca164c6010253147929893c94c39e4a614f2531c75298c3a94c59d4a63ce2531c71298c3894c79b4a638da531a6d29913494c79a4a64cca53246529943094c9984a658ba53008121863e90c59e48628f243127921883c90c71d48634ea43187521903890c79c48644da43206d218f3690c99a48644d243206921943290c91948644ca432a6121943090c9984861502330881198c3e8cc59f46628fa33127d198c3c8cc51e46644ea331e751992388cc89c46640e2331e711993368cc81b46654d23328691993348ccb9946654ca3328651995308cc2214460d0a23028511804288c3a04461902230881118e3e88c69f44630fa231c79118d3c88c99d44648ea23227511903a88c79d44650e223267111953688ca1b44654d2232869118c4084c5a0426290213128109923e84c89f4264cf213247909913c84c81e4265cea132c7509953a84cb9c42660da132e6d09993484cc1a42650fa032a7901943c80cb9d40658ea032a7501993680cc1b40664d2033278f99b3a7ccd1d3e664e9f33874f19b3a78cd9c3c61d92066481592046480d9202648059200648298a09628218a07628198a05628118a03628098a01628018a0b608298209608218207608198205608118203608098201608457a105e83d7a0e5e8357a0c5e82d7a0a5e85d72165c85572145c84d72125c84572175a8596a155a8516a135a8496a185885d6216588556214588695a19568615a1756871521b54869521954861521d528714a1b528694a1952875421c5086d421f4e8793a1d4e8713a1f4c87932214a8812a21488812221468811a21448c958ab0506b5812d602b5802d60cb182ac608b181ac604b180ac610ad83ab60cad82ab608ad852a612a9842a60ea9832a620a587a961ca586a9618a585a9628a189a8624a18a276269d892762a998a26626998ba562c958aa5630918ba46328d8c2362e8d8ca2630898d21636818d206387d8d9f638798e1d65eeb9d6bac7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage32 (q : ℕ) (lo : 850524022 ≤ q) (hi : q < 854718326) :
    Reach weight (range 132) 7 q :=
  certificate 850524022 4194304 351 input32 (by decide +kernel) (by decide +kernel) q lo hi

private def input33 : ℕ := 0x30a1e6220cfa05e230e9e5c234e22582111a65224cab821c91911d48b48082626004303001981820ac0c1935c61492e30651698128b4c1935a6089ad31241698720b4c21758614b2c3065561812ab0c3945861c92c3183d618d1cb0c60d58610c2b3065d59862aacc51456620a2b3184d598b26acc69156610caa3125d518c2ca8c5965463c9aa31a49518f20a8c11b52614d2930869498632a4c21952604ca930c61498e2aa4c7145263c92930871418636a0c29b50608da830c69418534a0c4985063cba831c5d418d2ea0c81650638b2832055419028a0c8135064492830c7539813a9cc39c4e628da730c6d3985369cc51a4e62cca73146539922e9cc8164e640aa7326513991289cc31f4c60cfa630a7931813c98c61d4c62cea63107531873a98c51c4c638da631a6d318b3698c9194c640ca631e6531933098ca174c650b263008129893e94c51e4a620f2530e79298d3a94c61d4a62cea532071298e3894c69c4a644da53206d298f3694c71b4a634da532c6129952e94c0a04862cfa43147d21893e90c39f4862cf243127921873c90c61d48640e2431e71218d3890c91b4864cd243226921943290c9994865cc2432c612181428cc0214661902330a811982408cc0a0466010233187d198a3e8cc71e46630f233167919913a8cc81d4663cea3326711992388cc89c4663ce233266d1995348cca1a4665cca332c651995328cca1946658c2330c8511844288c1a1446090a23028511894088c320446110223187d11903c88c79e44638f223267511923a88c89d44654e223267111923888cb9b44658da232a6d11933688ca9a4465cca231881098b4084c52042648fa13207d09933c84c91e42644f2132e7509963a84ca1d4265ce2132c7109983684cb9b42660d213287d01933e80c91f40658f2032a7901943c80c99e40660ea032e7501963a80cc9c40660e203326d01983680cc9a40660f1f33674f99a3a7ccd9c3e66ce9e33474f19b3878c43240ec9033240ac90232406c90132402c90032416c50531412c5043140ec5033140ac50231406c50131402c50031418c105b0414c104b0410c103b040cc102b0408c101b0424bd08af420bd07af41cbd06af418bd05af42eb90b2e42ab90a2e426b9092e422b90bad42cb50aad428b509ad430b10bac42cb10aac428b10d2b432ad0c2b438a90daa434a90caa43aa50e29436a50d29432a50ea8438a10da843e9d0f2743a9d102643e990f264429510254429110244448d10a34408d10a2464ac541ad604b580ad600b583ac60cb182ac608b181ac604b1852b612ad842b60ead832b60aad85aa614a984aa610a983aa60ca988a9620a587a961ca586a9618a58a28626a189286289d89a76249d8b2662a998a26626998ba562c958aa5632918c2462e918ca36308d8ca2630898d21636818d206387d8e9e638798e1d660ebdd73ad7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage33 (q : ℕ) (lo : 854718326 ≤ q) (hi : q < 858912630) :
    Reach weight (range 132) 7 q :=
  certificate 854718326 4194304 374 input33 (by decide +kernel) (by decide +kernel) q lo hi

private def input34 : ℕ := 0x24c9d62208fa15e24cd3622675a91236d48c1c6645d2af214a969244ea48004646003313082181831abcc38b5e61c4af30c49718726b4c4905a61c82d3143d69802eb0c31658614aac3124d618c22b0c60f58608c2b3125959882cacc3965663c82b31a41598632a8c09954624c2a30a61518c2ca8c59554628aaa31a51519026a8c81154604da93006d498732a4c19952618c293165d498e2ca4c59652638a293204d499124a4c81252604e2830a6d418236a0c49a5062cc2831c5d41912aa0c71550634aa830e7539853a9cc21d4e604ea7310713985389cc59b4e624da731469398f309cc8974e640ba731e5d39863e98c09f4c60cf263147531893a98c71c4c634e2631a6d31903498c7994c648c263285d318a3e94c41f4a62cf2531279298e3a94c69d4a640e2531a7129903694c79b4a648d253286529933294ca984a60902430081218a3e90c49f4861cfa431279218e3a90c69d48644e2432071218f3890c71c48648da43206d218f3690ca1a4864cd243246921913490ca9948650ca43266521973090cb1848654c24328612182428cc0a1466010a330e811986408cc2204660d023304811981408cc69f4662cfa33147d198e3c8cc61e4662cf233247519913a8cc81d4663cea3326711991388cc81c46650da33266d1995348ccb1946654ca33286519874288c1a14462902230e81118f3e88c71f44634fa231e79118e3c88c99d44644ea232c7111953888ca1c4465cda232a6d11943688cc1a4465cd2232c6911983288cb994463902131a81098c4084c5a042648fa13267909913c84cb9d42658ea132a7509973884cc9a42660d2132c7d01953e80c99f4065cf2032c7901953c80ca1e40660ea032e7501993880cc1c40668da03326d01983680cc9a40670e9e33674f19b3878c4b2410c903b240cc902b2408c901b2404c900b2400c905b1414c504b1410c503b140cc502b1408c501b1404c500b1418c105b0414c104b0410c103b040cc102b0408c1092f422bd082f41ebd072f41abd062f42eb90b2e42ab90a2e426b9092e430b50bad42cb50aad428b509ad432b10c2c42eb10b2c42ab10a2c436ad0d2b432ad0c2b43aa90e2a436a90d2a432a90ea9438a50da9434a50ca943ca10ea8438a10da843e9d0f2743a9d102643e9910a54409510a44409111234428d102344289192b1508b581ad604b580ad600b5842c60eb1832c60ab1822c606b1852b612ad842b60ead832b616a9852a612a9842a60ea988a9620a587a961ca586a9628a189a8624a18aa76289d89a76249d8b2662a998a26626998ba562c958aa5632918c2462e918ca36308d8ca2630898d21638818da063a7d8e1f63a798e1e660ebdd73ad7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage34 (q : ℕ) (lo : 858912630 ≤ q) (hi : q < 863106934) :
    Reach weight (range 132) 7 q :=
  certificate 858912630 4194304 355 input34 (by decide +kernel) (by decide +kernel) q lo hi

private def input35 : ℕ := 0x21638755818387560913c8958993885509b387950963a99408a20e886a06a4351b32041d898206c4c1076061c62f30255718126b8c60d5c600bad30855698528b4c50f5a6306ad30e55618928b0c612586307ac31a39618230acc01856624b2b31451598b26acc7125663482b3026d518634a8c29954604caa30c61518530a8c59754628b2a3204d518f22a8c19b52604da93006d498932a4c41952618ca931661498c2ca4c913526449a931c4d498836a0c21b50624d2831069418a32a0c41950630c283205d418f2ea0c69750644aa832055419128a0c794506489a83007939883a9cc39d4e618e2730a713987369cc69a4e62cd2731665398d309cc9974e650aa73265539883e98c39f4c614fa63087d31873c98c61d4c62cea631e6d318e3698c69b4c63cd263266531923298c9184c658ba63285d31834094c59f4a628fa53127d29873e94c61e4a62cf253127929883c94c69d4a630ea531c71298d3894c89b4a644d253286529933294cb984a650c253008521844090c0a0486010243147d21893e90c41f4862cf243147921893c90c81d48638ea431a7521903890c79c4863cda43246921953290c9994865cc2432c6121953090ca18486110a3300851988408cc2a04660d02331a7d198b3e8cc71e46648ea332275198f3a8cc99c46648e23322711995368cc99b4665cd2332c691995348cca1a4665cca332c651995328ccb984661d0a230c8511854288c1a1446250223108111864088c81f44638fa231a7d118f3c88c71e44650ea23267511923a88ca1c4465cda232c6d11943688cc1a4465cd2231c81098d4084c62042650fa13247d09913e84ca1e4264cf213247909973a84cb1d42654ea13307109973884cc9b42660da13326909963e80ca9f40650fa03267d01973c80cb1e40654f203287901983a80cd1b40664da033278f9983c7cce1d3e66ce9f33674f18964821920764819920564811920364809920164801920c6282d8a0a628258a086281d8a06628158a046280d8a0262831820b6082982096082182076081982056084d7a125e8457a105e83d7a0e5e8357a0c5e85d72165c85572145c84d72185a85d6a165a8556a145a86562185885d621658855621b568695a19568615a1d54871521b548695219548754a1c5286d4a1a5287d421e50875421c5087d3a1e4e8753a204c87d32214a8812a21488812222468851a20468851232500b982ad608b581ad604b580ad600b5842c60eb1832c60ab1822c616ad852b612ad842b60ead832b618a985aa614a984aa610a983aa622a5882961ea5872961aa58a28626a1892862a9d8a276269d8b2662a998a2662e958b25632918c246328d8c23632898d21638818da063a7d8e1f63a798e1e660ebdd73ad7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage35 (q : ℕ) (lo : 863106934 ≤ q) (hi : q < 867301238) :
    Reach weight (range 132) 7 q :=
  certificate 863106934 4194304 357 input35 (by decide +kernel) (by decide +kernel) q lo hi

private def input36 : ℕ := 0x20c1a68200d2658254b235823cf2454250ea354244fb522295891252b88ea35c40433030c2d79832cb8c0155c62c6ae3065569802ab4c5915a6306ad3065961872ab0c612586307ac30a61598130acc39756628aab31c49599022acc11b54608d2a30269518832a8c39954624c2a3165d518d2aa8c89354608e2930271498536a4c6165263caa931c51498738a0c21b5062cd2830e69418932a0c71750634ba831e5541823e9cc09f4e608f2730c7539843a9cc51c4e61ce273126d398c349cc59a4e640c2731e61398e309cca154e64caa73265139893e98c21f4c624f263107931853c98c69d4c630ea631675318d3898c79b4c638da631a6d318f3498c9194c648c2632c5d31952e98c2204a60d02530481298b3e94c51f4a624fa53147929893c94c79d4a638ea53207129923694ca1a4a648d2532c6529933294cb184a650c2530a8121844090c0204862cfa431679218a3c90c81c4863ce243266d21923690c89b48640da432a6921943490c99a4865cca432a6521943290c99948654c2430a851984428cc121466050a3300851989408cc4204661902330881198e3e8cc69f46630fa331e79198e3c8cc69e46630f233267519913a8cc79d46650e23326711992388ccb1b46654da33286d1997348ccb1a46654d2332e651996328cca99466250a230c85118b4088c4a04461d0223227d11903e88c79f44638fa231a7d11923c88c81e44654ea23287511933a88c91d44650e2232e6d11963688ca9b44660d2233065118e4084c62042650fa13267d09923e84ca9e42650f213267909973a84cb1d42660e213326d09983684cb1f40654fa032c7901943c80cc1d40668e203327101983880cd1b40664da033478f9993c7ccd9d3e670e9e33674f18a6482592086481d92066481592046480d9202648059200648318a0b628298a09628218a07628198a05628118a0d60831820b6082982096082182076081982056084d7a125e8457a105e83d7a0e5e8357a185c85d72165c85572145c84d72185a85d6a165a8556a145a869621958861621758859621c5686d5a1a568655a1856875521c5486d521a54865521d528714a1b528694a1f50879421d50871421f4e8793a204c8852a204a8852220488891a21468c9402e60ab5822d606b5812d602b5802d610b183ac60cb182ac608b185ab614ad84ab610ad83ab618a985aa614a984aa610a983aa622a5882961ea5872962aa18a28626a1892862c9d8aa76289d89a762e998b2662a998a2662e958b25632918c246328d8c23636858d21638818da063a7d8e1f63a798e1e660ebdd73ad7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage36 (q : ℕ) (lo : 867301238 ≤ q) (hi : q < 871495542) :
    Reach weight (range 132) 7 q :=
  certificate 867301238 4194304 340 input36 (by decide +kernel) (by decide +kernel) q lo hi

private def input37 : ℕ := 0xcc2958244ca458260d22562410a650240d3822861c1123cd4800c606045b03002181840cc0c08f5e61c62f30451718924b8c58e5c618a2d31445698130b0c315586308ac30669598234acc01a5660ccab30e61598330acc4965662caab31c4d599024acc712566408ab30671518436a8c09b54600daa30669518a30a8c71654640a2a30075498338a4c11c52604e293066d498136a4c79652640aa93204d49843aa0c41c50614e283106d418736a0c29b50620d283126541922ca0c8165063cb2832255419328a0c09f4e608f27312753988389cc39c4e630da73146d3989369cc69a4e634ca7322613990309cc9174e644ba73285539804098c49f4c620fa630e7d31853e98c49e4c638ea631c7131903698c79b4c634da63266931913498c9994c644ca632c6131943098cb174c6010253187d298a3e94c49f4a630f2531679298a3c94c79d4a638ea531a7529923894c81c4a63ce253266d29943494cb194a654ca53266529824290c0a1486010a43088121824090c02048630fa43167d218e3c90c59e48628f2432275218f3a90c91c48644e243207121923690ca9a48650d243266921973290ca9948650ca432e612186428cc121466010a3310811987408cc2a046630fa332079198f3c8cc71e4664cea33247519903a8cca9c46650e23324711996368cc99b4665cd2332a691998328ccb99466190a23168111913e88c81f4463cfa23247911913c88c79e44658ea232a7511943a88c99d4465ce2232c7111953888ca1c4465cda232c6d11983288c720426310213267d09923e84cb1e42654f213287909983a84cb1d42660e213326d09993484cb9f40658fa032e7901963c80ca9e40664ea033075019a3880cc9c40668da03326d019c3a7ccd9d3e670e9e316c90532412c9043240ec9033240ac90232406c90132402c90032418c505b1414c504b1410c503b140cc502b141cc106b0418c105b0414c104b0410c103b040cc109af424bd08af420bd07af41cbd06af430b90bae42cb90aae428b90cad430b50bad42cb50aad428b50d2c432b10c2c42eb10e2b436ad0d2b432ad0c2b43aa90e2a436a90d2a43aa50e29436a50fa843ca10ea8438a10fa743c9d10a64409910a54409511244429110244448d10a3464a0973015cc0173065ac156b045ac0d6b025ac056b005ac25630858c1d630658c15630c56c2d5b0a56c255b0856c1d5b0d54c31530b54c29530954c454b1052c3d4b0e52c55431450c4d43164ec553b144ec4d3b174cc5933154cc612b174ac65231848c651b1846c69131b42c690b1c40c6d031d3ec70fb1d3cc70f331760ebdd73ad7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage37 (q : ℕ) (lo : 871495542 ≤ q) (hi : q < 875689846) :
    Reach weight (range 132) 7 q :=
  certificate 871495542 4194304 344 input37 (by decide +kernel) (by decide +kernel) q lo hi

private def input38 : ℕ := 0x3cd1f5c2050a6562551a44e2308ba22685a11c4eb081866460c82f3063d798914bcc1175c614b2e3025971802ab8c60f5c600bad30a55698328b4c5925a6347ad30461618a26b0c29956620c2b30e61598330acc49756624b2b31455598f20acc29b54600daa31069518334a8c29954638baa31a59518f26a8c01d52610e2930671498138a4c31b52604da93006d498734a4c49952620ca931861499228a4c91352618ea830875418838a0c49b50618da831669418934a0c59950638c283245d41912ea0c81650640aa83087939823c9cc09e4e618ea73166d3990329cca174e648ba73285539932a9cc51f4c624fa630c7d318b3c98c51e4c61cf2631c75318d3a98c61d4c62cea632071318d3898c71b4c64cca632c6131834094c69e4a630f2531679298a3c94c89d4a640ea531c7529933894c99b4a648da532c6929943494cb994a658ca532a6529973094c121486010a43088121834090c61f48628fa431c79218d3c90c61e4862cf243247521913a90c99c48650da432c6921943490cb9948654ca4328652187428cc3214662102330c81198f3e8cc71f46634fa332079198e3c8cc89d46654e23328711993388ccb9b46658da332a6d1995348ccb99466250a23108511864288c91f44644fa23207d118f3e88c99e44648f223227911963a88ca1d44654e223306d11973688cb1b44660ca232081098e4084c6a042658fa13287d09933e84cb1e42650f2132e7509993884cc1c42668da13326d09983684cc9a4265cfa032c7d01953e80cb9e40658f2032a7901983a80cc9c40668da03326d019b3c7ccd1e3e664f1f33874f99c3a78c333416c90532412c9043240ec9033240ac90232406c90132402c906b1418c505b1414c504b1410c503b140cc502b141cc106b0418c105b0414c104b0410c103b0428bd09af424bd08af420bd07af41cbd06af430b90bae42cb90aae428b90cad430b50bad42cb50aad434b10cac430b10bac438ad0dab434ad0cab43aa90e2a436a90ea9438a50da943ea10f2843aa10fa743c9d10a64409910a54409511244429110244448d10a3464a017b025cc0573005cc196b055ac116b035ac096b015ac29630958c21630758c19630c56c2d5b0a56c255b0856c1d5b0d54c31530b54c29530954c454b1052c3d4b0e52c59431550c51431350c593b154ec513b174cc5933154cc652b184ac5d2b1948c61231946c611b1a44c6d0b1a42c71031e3ec74fb1c3ec74f331760ebdd73ad7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage38 (q : ℕ) (lo : 875689846 ≤ q) (hi : q < 879884150) :
    Reach weight (range 132) 7 q :=
  certificate 875689846 4194304 326 input38 (by decide +kernel) (by decide +kernel) q lo hi

private def input39 : ℕ := 0x81b4aac499f46a8459174454bb722491911950b08186646002b230049798420bcc38e5e61c6af3122979832eb8c3135c6288ae3085969882ab4c2155a63092d3184169872eb0c3945863892c31c45618632acc318566389ab31e45598536a8c01b54614caa31a5d51902ca8c79654638b2a31e55519028a8c694546449aa31e4d518138a4c21b52624d293146549902ea4c79652638b2931c55498d2aa4c91352600fa830675418938a0c41c50614e283146d418936a0c59a50634ca831665418a32a0c7975064caa832455419328a0c29f4e60cfa73047d39803e9cc21e4e60cf2730479398b3a9cc51d4e620ea7316713990349cc79a4e638d2731a693991329cc6994e644c2731e6139952e9cc9974e648ba73048131814098c59f4c628fa63107d318b3c98c51e4c630ea632071318d3898c81b4c648d2632c6131834294c0a14a6010a530c81298b3e94c69e4a630f2531679298a3c94c79d4a64ce253247129913894c81c4a650da53246d29963494ca9a4a650d2532e6529963294c221486010a430a8121844090c1a048630fa43167d218e3c90c69e48648ea43207521923890cb9a48654d2432a652181448cc421466110a3314811989408cc4204661902332279198f3c8cc71e46650ea3326751996388cca1c4664ce2332e6d1996368cca9b46650da3330691997348ccc194662d0a23148511894288c620446250223267d11923e88c89f44648f223227911903c88cb9d44658ea23287511953888cc1b44664d223306911983288c7a04263902131a8109963e84ca1f42658f2132a7909943c84cc1d42664e213307109973e80cb1f4065cf2032c79019a3a80cc9d40660ea033471019a3680cd9e3e670e9f33874f187668199a05668119a03668099a01668019a0b64829920964821920764819920564811920364809920e628358a0c6282d8a0a628258a086281d8a0662839820d60831820b6082982096082182145e84d7a125e8457a105e83d7a0e5e86572185c85d72165c85572145c8696a195a8616a175a8596a155a86d621a588656218588755a1c5686d5a1a568655a1d54871521b548794a1d528714a1b5287d421e50875421f4e8793a214c88132224a8852a204a8892221488812222468851a33564a057b005ec0d73025cc0573005cc196b055ac116b035ac096b015ac29630958c21630758c19630d56c315b0b56c295b0956c215b0d54c31530b54c29530954c494b1152c414b0f52c59431550c51431350c5d3b164ec553b144ec5d33164cc5533194ac612b174ac65231848c651b1846c69131b42c690b1d40c71031e3ec74fb1c3ec74f331760ebdd73ad7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage39 (q : ℕ) (lo : 879884150 ≤ q) (hi : q < 884078454) :
    Reach weight (range 132) 7 q :=
  certificate 879884150 4194304 351 input39 (by decide +kernel) (by decide +kernel) q lo hi

private def input40 : ℕ := 0x105d2af13268dae11a7912d11e713aa11879c10c4ec48009626083b130445798816bcc1975c614b2e30259718a26b8c3135c60cbad30859698a26b4c2985861caac31051618c26b0c5135863092c31845618f20b0c29a56600d2b31c55598f26acc7135661cdaa30a6d518436a8c41a5462ccaa31465518c30a8c79754634b2a3225151833aa4c11d52618da93066d498e30a4c69852630c2932259498f2ca4c89452604fa83047941803ca0c39d50610ea83126d418836a0c69a50638ca832061418e30a0c69850640ba83265941853e9cc01f4e614f2730879398a3a9cc61c4e628e2731a6d398b369cc79a4e644ca731e653993309cc8984e640c2731e6139952e9cca174e650aa73068131814098c59f4c62cf2631279318e3a98c89c4c640e2631e71318e3898c89b4c63cda63286931933498c9994c65cc2632c6131824294c0214a61d02530a8129844094c1204a634fa53167d298a3e94c69e4a62cf2532075298f3a94c99c4a648e253266d29923694cb9a4a654d253286929963294ca994a6150a43088521824290c0a1486010a43108121874090c3204861502431a7d218c3e90c71e48634f2432075218f3a90c99c48644e2432c6d21953690ca1b4865cd2432a6921943490ca994860d123304891980448cc4a1466210a330c851985428cc2214662d023314811988408cc81f4663cfa331c7d198d3e8cc91e46640f233287519933a8ccb9c46658e2332a711994388cca9b46660d2332e691998328cc4a14461d0a231881118b4088c99f44648fa23227d11933c88cb9d44658ea232a7511943a88cb1c44660da23326911983488c8a04263d02131c81098d4084cb9f42658fa132e7909963c84ca1e42660ea13347109993884cc1c4265cfa032c7d01983c80cc9d4066ce2033678f99a3c7cce1d3e6219a07668199a05668119a03668099a01668019a0c6482d920a6482592086481d9206648159204648398a0d628318a0b628298a09628218a0762841820f60839820d60831820b608298209608557a145e84d7a125e8457a105e83d7a195c86172175c85972155c8696a195a8616a175a8596a1b58869621958861621d568715a1b568695a1956879521d54871521b5487d4a1e528754a1c5286d4a1f50879421d5087d3a1e4e88532204c8892a214a8812a22488852222468cd412f602bd802f606b9812e602b9802e60eb5832d60ab5822d606b5812d616b1852c612b1842c60eb186ab618ad85ab614ad84ab61ca986aa618a985aa614a984aa624a588a9620a587a962ca18aa8628a18ba762c9d8aa762e998b26632958c25632918c246328d8da2634898da1634858ea0638818f1f63a7d8e9e662ec1d7bae7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage40 (q : ℕ) (lo : 884078454 ≤ q) (hi : q < 888272758) :
    Reach weight (range 132) 7 q :=
  certificate 884078454 4194304 353 input40 (by decide +kernel) (by decide +kernel) q lo hi

private def input41 : ℕ := 0x30a54b4422050a84b9d46a8489b6e454e3622489a11348c88a2a5845d4ac2449559000ec8c0066461443130851718926b8c1185a618b2d3105569862ab4c5915a610cac30265618330b0c4965863c8ac3006d598730acc79356604eaa30671518038a8c29b54618d2a31065518f2ca8c71654644aaa32051519226a8c09d52600ea930c71498438a4c39b52618da931a6149912ca4c9135260cf283047941843aa0c51c50620e283166d418936a0c41b50634d2832261418d30a0c99750648ba83225d41833e9cc09f4e610f273147539893a9cc59c4e628e2732069398f349cc9984e658ba73285d39804298c2204c60d02630481318c3e98c51f4c624fa631879318b3c98c51e4c638ea63247131913898c81b4c63cda63286931963298cb984c658c263088529814294c3204a634fa53187d298e3c94c69e4a630f253267529923a94c79d4a648e2532a6d29943694cb9a4a658ca532a6529854290c221486090a43128121884090c3a04861902430a81218e3e90c69f4863cf2431c7921933a90c81d48654e243287121943690c99b4865cd2432c692182448cc0a2466250a330e851986428cc2a1466110a3314811988408cc89f46640fa331e7d198e3e8cc91e46644f2332079198f3c8cca9d46650ea3326751997388ccb1c46654e23328711997368ccb1b46654da3330691998328cc6214462d0a231085118e4088c5a04464cfa23247d11913e88c99e44648f223227911973a88cb1d44654ea23287511983688cc9a44660d223228109904084c7a04263902132e7d09963e84ca1f42658f2132a7909993a84cc1d42664e213346d09993684cc1f4065cfa033079019b3880cd1c4066cf1f33478f989668219a07668199a05668119a03668099a01668019a0c6482d920a6482592086481d920664815920e628358a0c6282d8a0a628258a0862841820f60839820d60831820b6082982165e8557a145e84d7a125e8457a105e83d7a1a5c86572185c85d72165c855721a5a8656a185a85d6a1c5886d621a588656218588755a1c5686d5a1a568655a1e54875521c5486d521f528794a1d528714a1f5087942204e87d3a1e4e88532204c8892a214a8812a22488852222468cd41af604bd80af600bd822e606b9812e602b9802e610b583ad60cb582ad608b581ad618b185ac614b184ac610b183ac61aad862b616ad852b612ad87aa61ca986aa618a985aa624a588a9620a58ba862ca18aa8628a18ba762c9d8aa762e998b26632958c25632918da2634898da1634858ea0638818f1f63a7d8e9e662ec1d7bae7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage41 (q : ℕ) (lo : 888272758 ≤ q) (hi : q < 892467062) :
    Reach weight (range 132) 7 q :=
  certificate 888272758 4194304 339 input41 (by decide +kernel) (by decide +kernel) q lo hi

private def input42 : ℕ := 0x58c1c60220a285a234ca45a244f215a21cf28542411a65022c7bc22651c91732d88e1d664143b23021991820ac8c2105e60882f3143179842eb8c1965c63482e30e55698728b4c6925a63092d31845698234b0c49758630a2c31651619022b0c69158600e2b30e65598730acc71756630bab31a55599126acc8125660ceaa30275518538a8c19b54630caa31665518e2ea8c79654644aaa3205551843aa4c49b52618da931269498a32a4c71852644ba932459498f2ca4c89452608f2831671418838a0c39c50624da832261418f30a0c91750654b283285941932aa0c39f4e61cf2730879398c3a9cc59d4e624ea731a6d3990349cc8994e640ca731e6539962e9cca974e650ba73008531814098c0204c630fa63127d318a3c98c79d4c638ea63247131933698c91b4c644da632c6131824294c0a14a6010a53108129844094c71f4a634fa532079298f3c94c71e4a634f253227529943894c99c4a648e2532a6d29943694c99b4a65cd2532a6929943494cb994a658ca53008921864290c2a1486110a43128121884090c3a0486150243207d218f3e90c69f4863cf2431c79218d3c90c99d48648ea43287121933890cb9b4865cd2432a6921983290c1a246605123312851988428cc3a1466190a330a85198c408cc520466250233108119913e8cc81f4663cfa33207919963a8cca9d4664cea332e711996388cca9c4665cda332c6d1999348ccc1a46660ca331885118b4288c521446250a23188111933e88c89f44650f223267911923c88cb1d44654ea23307111973888cc9b44660da23326911924084c8a04264102131e8109973e84cb9e42658f2132a79099a3884cc9c42668da132e7d019a3a80cc9d40670f1f33678f989668219a07668199a05668119a03668099a01668019a0d64831920b648299209648219207648199205648418a0f628398a0d628318a0b628298a096284582106083d820e60835820c6082d820a6085d7a165e8557a145e84d7a125e8457a105e83d7a1a5c86572185c85d72165c8696a195a8616a1c5886d621a588656218588755a1c5686d5a1a5687d521e54875521c5487d4a1e528754a1c5287d421e508813a1f4e88532204c8892a214a88d2222488852222468cd41af604bd80af600bd82ae608b981ae604b980ae600b9842d60eb5832d60ab5822d618b185ac614b184ac610b183ac61cad86ab618ad85ab614ad84ab620a987aa61ca986aa618a985aa626a58929622a58ba862ca18aa862e9d8b2762a9d8c2662e998ca5630958ca46348d8da2634898e21636858ea0638818f1f63a7d8e9e662ec1d7bae7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage42 (q : ℕ) (lo : 892467062 ≤ q) (hi : q < 896661366) :
    Reach weight (range 132) 7 q :=
  certificate 892467062 4194304 343 input42 (by decide +kernel) (by decide +kernel) q lo hi

private def input43 : ℕ := 0x19550bc42a246b0479f44b04c1e42ac42264ea048224ea04a9d6c4392b323875990b52c488a76246932e224a9691950b4808a646004b230619918610c4c28c606009af30049798522bcc1915e6206af3184d718a26b8c5925c610bad3125969862cb4c19a58604cac31651618c26b0c71258638aab32051598d28acc913566409ab30275518638a8c29c54618daa30a6d518734a8c7185463cbaa32459518f2aa8c81454618ea93087549813aa4c49c52620e293146d498836a4c39b52630d2931665498e30a4c61852644ba93205d49922ca4c89652640b293245149823ea0c11e50620ea831471418938a0c51b50638d2831a69419032a0c9185064cba832a5941863e9cc19f4e624f2731875398f369cc71b4e640d27324653994309cca974e650ba73048531804298c0a04c630fa631879318b3c98c51e4c644ea632075318f3a98c71d4c64ce263247131913898c79c4c64cda63246d31913698ca1a4c65cca632c6531973098ca984c6150a53088529834294c0214a61d02531c7d29903c94c79e4a638f253267529953894c99c4a658da532a6d29973494cb1a4a60112430e8521854290c1a1486050a43128121874090c32048640fa431e7d218d3e90c79e48650ea432c7121953890ca1c4864ce2432e6d21963690ca1b4865cd2430a891983448cc1224660512330089198a428cc4a1466210a331881198b408cc52046648fa33227d198f3e8cc99e46640f2332e7519943a8ccb9c46658e2332a711997368ccc9a466310a231685118e4088c6204464cfa23247d11963c88cb9d44658ea23307111983688cc9a4464d0213248109914084c8204263d02132e7d09963e84ca9f4265cf2132c7909983a84cd9c42664e213346d09983e80cc1e40668ea033671019c3c7ccd9e3e6299a09668219a07668199a05668119a03668099a01668019a0e64835920c6482d920a6482592086481d9206648418a0f628398a0d628318a0b628298a096284582106083d820e60835820c6082d82175e8597a155e8517a135e8497a115e86972195c86172175c86d6a1a5a8656a185a871621b58869621958861621d568715a1b568695a1f54879521d54871521f528794a1d5287d421e508813a224c88532204c88d2a224a8852a23488892221488891a33508bd81af604bd80af600bd82ae608b981ae604b980ae600b9842d60eb5832d60ab5822d61ab1862c616b1852c612b1842c61ead872b61aad862b616ad882a61ea9872a61aa9862a626a5892962ea18b2862aa18ba762c9d8aa7632998c2662e998ca5630958d246348d8da2634898e21636858f2063a818e2063c7d8e9f662ec1d7bae7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage43 (q : ℕ) (lo : 896661366 ≤ q) (hi : q < 900855670) :
    Reach weight (range 132) 7 q :=
  certificate 896661366 4194304 347 input43 (by decide +kernel) (by decide +kernel) q lo hi

private def input44 : ℕ := 0xb188d3270166922e120713ab124852aa126792aa1144dd90d34e487a56647922f2021999810accc38b606109af30049798820bcc28f5e6286af30a5d71832eb8c5155c620a2e31649718e22b8c3975a624b2d31655698e26b4c6915a63c82d30065618730b0c31858630aac31651618d26b0c21c56618d2b31861598c2eacc71656640aab32251598d28acc81356604eaa30a71518834a8c9165463caaa30875498738a4c31b52644ba93245949912ca4c89552610f2830c75418a38a0c69b5062cda83146d418e34a0c69a50640ca831a65419130a0ca9650650b283285541853e9cc49e4e61cf27316753990369cc69b4e644d2732069398f349cc9994e64cc2732a5d39864098c2204c62cfa631c79318d3c98c59e4c640ea63266d31923698cb9a4c658ca632a6531973098c0224a61d0a530c8529834294c1214a62102530c8129854094c79f4a640f2531e79298e3c94c69e4a658e253267129973694cb1b4a654da53286d29884290c221486190243207d218f3e90c81e4863cf2432a7521943a90c91d48658e2432a7121943890cb9b48650da43306921973490c32246615123308891981448cc3a1466290233247d19903e8cc99e46648f233227919963a8cca9d46658e233306d1997368ccc9a46660d2331885118e4088c62044658fa232a7d11943e88c99f4464cf223307511993888cc1c44664da23326911934084c920426450213208109973e84cb1f42660f2132e79099b3884cc9e40660f2033875019b3a80cd1d4066ce2033878f9866882d9a0a668259a086681d9a06668159a046680d9a02668059a0e64835920c6482d920a6482592086481d9211628418a0f628398a0d628318a0b628298a126084582106083d820e60835820c6085d7a165e8557a145e84d7a125e8457a1a5c86572185c86d6a1a5a8656a185a871621b588696219588755a1c5686d5a1f54879521d5487d4a1e528754a1f5087942214e8813a224c88532204c88d2a224a8852a23488892222468cd42af608bd81af604bd80af600bd832e60ab9822e606b9812e602b9802e614b584ad610b583ad60cb582ad61ab1862c616b1852c612b1882b61ead872b61aad862b616ad88aa620a987aa61ca986aa618a98a29626a5892962ea18b2862aa18ba762c9d8ca6630998ba6632958c25634918d23636898d22638858da163e818f2063a818f1f662ec1d7bae7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage44 (q : ℕ) (lo : 900855670 ≤ q) (hi : q < 905049974) :
    Reach weight (range 132) 7 q :=
  certificate 900855670 4194304 317 input44 (by decide +kernel) (by decide +kernel) q lo hi

private def input45 : ℕ := 0x81e46b047127643d43122ea5711e48b881066660c2b330231918716c0c0165e608a2f30c49798820bcc48f5e624bae31649718e1eb8c1185a6348ad30665618232b0c418586389ac31c49619022b0c79158608eab3006d598632acc8165663ca2b30c7551833aa8c51b5462cd2a31865518b32a8c79854644b2a3225551883aa4c31d52628e293166d498936a4c79852648ba93225d49932ca4c91652618fa83067d41813ea0c21e50608f283027941873aa0c69b50640d2832065419330a0cb1750654ba83285d41942ca0c0204e624f2731c75398f349cc9194e644ca732a613994309ccb174e6050a630e8131844098c1204c638fa631a7d318c3e98c71e4c634f263247531923898ca1b4c64cda632e6931963498cb994c654ca63008929884294c1a14a6290253128129884094c3204a640fa531c7d29913c94c79e4a638f253287529923a94cb1c4a64ce2532e6d29963694cb9a4a6111243068921814490c4a1486210a430a8521844290c520486250243207921953a90c99d48654e243287121973690ca9b48660d24330652187448cc3224660912330289198c428cc521466250a33188119923e8cc89f46650f233267919953a8cca1d46664d2333069198e4288c6a14464102231c8111963e88ca9f44650fa23267d11973c88ca1e44660ea23327111983888cc9b4464d0213248109914084cc1f4265cfa13307909973c84cd1d4266ce213347109983e80cc9e40660f2033875019b3a80ce1e3e619a20568811a20168801a20b668299a09668219a07668199a05668119a03668099a0166839920d64831920b648299209648219207648458a106283d8a0e628358a0c6282d8a126084582106083d820e60835820c6085d7a165e8557a145e84d7a125e86d721a5c86572185c8716a1b5a8696a195a8616a1d58871621b588696219588755a1c5686d5a1f54879521d5487d4a1e528754a1f5087942214e8813a224c88532204c88d2a224a8852a23488892222468d159a855ec117b035ec097b015ec017b065cc1573045cc0d73025cc05730a5ac256b085ac1d6b065ac35630c58c2d630a58c25631056c3d5b0e56c355b0c56c45531054c3d530e54c35531452c4d4b1252c5d431650c5543174ec593b194cc6133174cc652b184ac69231a46c6d131a44c710b1f40c79031d40c78fb32762ec1d7bae7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage45 (q : ℕ) (lo : 905049974 ≤ q) (hi : q < 909244278) :
    Reach weight (range 132) 7 q :=
  certificate 905049974 4194304 315 input45 (by decide +kernel) (by decide +kernel) q lo hi

private def input46 : ℕ := 0x5d0a65223493b21471c91850bc8108666045b230c2191811cc4c1155e6189af30849798b1cbcc60d5e62c62f30665718f22b8c70f5c61cbad31651698e26b4c7165862cb2c31c51618c28b0c6935860ceab30475598436acc31a5662cc2b31c5d59912aacc71556644a2b3007d51863aa8c29d54610eaa30675518638a8c29c5462cdaa3126d518d32a8c6195462ccaa31c6151932ca8c91654644aaa3265151833ea4c19e52600f2930875498c34a4c71852650aa930a7d41843ea0c39e50610f2831a71418e36a0c79950648c2832c5d41942ea0c9975062cf273127939873c9cc81c4e63cda731c6d3993349cc89a4e650ca7322653994309cc9984e60d0a63048531814298c0214c62102630e8131854098c2204c638fa631a7d318c3e98c79e4c638f2631a79318c3c98c91d4c644ea63267131933698ca1a4c6091253028929804494c5a04a62102530e81298e3e94c69f4a648f2532079298f3c94ca9d4a650ea53247529973894cb1c4a65cda532c6d29953694cc1a4a60d1243048921814490c022486290a430e8521864290c2a1486290243247d21913e90c79f48640f2432c7521933a90ca9c4865cda432c6d21993490cc1a48660ca430e891986448cc621466350233188119943e8cc99f46648fa33227d19943c8cc99e46648f2332a751997388ccc9b466350a23188511914088c8204463902232e7d11963e88ca9f44658f2233075119a3888cc1c446510213268109924084c8a04265cfa133675099a3a84cd1f40664f2033079019c3a80cd9d40674f1f33878f9866a821a20768819a20568811a20368809a20168801a20c6682d9a0a668259a086681d9a06668159a046680d9a0f64839920d64831920b648299209648498a11628418a0f628398a0d628318a0b6284d82126084582106083d820e60835820c6085d7a165e8557a145e84d7a125e86d721a5c86572185c8716a1b5a8696a195a8616a1d58871621b588696219588795a1d568715a1b5687d521e54875521f528794a205087d421e508853a204e88932214c88d2a224a88d2222488d1432f60abd822f606bd812f602bd802f60cb982ae608b981ae604b985ad614b584ad610b583ad60cb5872c61ab1862c616b1852c612b188ab620ad87ab61cad86ab618ad88aa620a987aa61ca986aa628a589a9624a58ba862ca18c2762e9d8ca6630998ca5630958d246368d8d23636898d2263a858e2163e818f2063a818f1f664ec5d83af7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage46 (q : ℕ) (lo : 909244278 ≤ q) (hi : q < 913438582) :
    Reach weight (range 132) 7 q :=
  certificate 909244278 4194304 328 input46 (by decide +kernel) (by decide +kernel) q lo hi

private def input47 : ℕ := 0x7532e1186542c11a41e10c44dc90236040c23330031918316c8c28a626008303063d818716c0c40a60604aaf30851798226bcc3125e62c72f31435798332b8c4175c624aae31c4d718e24b8c2195a628a2d32049699022b4c09c58600e2c3046d618634b0c39958628c2c31c59619028b0c7945864092c30475598932acc69856638bab31e5159883aa8c69954634c2a3265951942aa8c41c52630da93166d498a36a4c71a5263cca931a65498c32a4c8985263cc293285949932ca4ca155264ca293107d41843ca0c19e5062cea831c71418e36a0c91950644ca832065418f32a0ca9750650ba8328594182409cc51f4e624fa73107d39873e9cc59e4e638ea7320713992369cc81b4e644d27328653992329ccb984e650c2730c8531854298c1214c6250263108131874098c2204c638fa63187d31903c98c71e4c634f263267531923a98ca9b4c650da632e6931963498ca9a4c65cca632c6531804694c1a24a6091253008929894294c3a14a6190a531881298a4094c4a04a648fa53227d29903e94c89e4a640f2531e7929963a94ca9d4a650ea532e7129973694cb1b4a654da53306529854490c1a2486051243008921884290c321486310243168121894090c91f48644fa43207d21933c90c89e48640f2431e7921973a90ca9d48650ea432e7121953890cc1b4865cda4330692189448cc4224661d12330a89198c428cc99f46660e233326d1999348cc721446310a23228111904088c7a04463902231a8111973c88cb1e44664ea233075119a3888cc9c44668da23326d11944084c92042660fa13327909983c84cd1d4266ce213327d019a3c80ce9e3e619aa086881da20668815a2046880da20268805a200688319a0b668299a09668219a07668199a05668119a106483d920e64835920c6482d920a648259212628458a106283d8a0e628358a0c6284d82126084582106083d820e6083582185e85d7a165e8557a145e84d7a1c5c86d721a5c86572185c8716a1b5a8696a195a875621c5886d621a5887d5a1e568755a1c5686d5a1f54879521f528794a205087d42214e8813a234c88932214c8912a234a8892a2348889223450cbd82af608bd81af604bd80af610b983ae60cb982ae608b981ae616b5852d612b5842d60eb5872c61ab1862c616b1852c622ad882b61ead872b61aad88aa620a987aa61ca98a29626a5892962ea18b286329d8c2762e9d8ca6630998ca5636918d246368d8d23638898da263a858e2163e818f2063a818f1f664ec5d83af7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage47 (q : ℕ) (lo : 913438582 ≤ q) (hi : q < 917632886) :
    Reach weight (range 132) 7 q :=
  certificate 913438582 4194304 333 input47 (by decide +kernel) (by decide +kernel) q lo hi

private def input48 : ℕ := 0xd28792a9008813ad110912ab1268542912045d11340dc8f265c40433330235918118c8c388646206313163d798a1ebcc6155c628aae31a49718036b4c7125a60cdac30669618632b0c39858630b2c31e51618f26b0c89258614eab30675598638acc11c5662cd2b3166159902cacc89456608faa3027d51883aa8c31d54628e2a3146d518e34a8c89854638c2a32659519328a8c01f52604f293147549893aa4c31d52630da93126d499032a4c99652650aa93127941883ca0c31e50638e283206d419234a0c81a5063cd2832465419330a0ca97506010273167d39883e9cc39f4e628f2731a753990389cc79c4e648da73206d3994349cc99a4e648d2732a653994329ccb184e654c273286139804498c2a14c6110a63048531814298c4204c61902630a8131903e98c79f4c640f2631e79318d3c98c91d4c644ea632c7131953898c99c4c658da63286d31973498cb994c6151253088929834494c1224a6011253128529884294c3214a62d0253148129894094c89f4a640fa53247929913c94c81e4a63cf2532e7129953894cb9b4a664d253306929983294c1a3486091a43028d21844490c1a2486250a43108521874290c620486290243267d21923e90c89f48640fa43247921913c90cb9d48654ea43287521973890cc1b48660d24310891986448cc621466290a331c8119943e8cc99f46654f233267919983a8ccd1b46664da33306d1999348cc9204464502231e8111973e88ca9f4465cf2232a7911983a88cd1c44664e223326d11954084ca204264d0213307d09993c84cd1d4266ce2133279019d3c7cc3b540cd502b5408d501b5404d500b5400d504b4410d103b440cd102b4408d101b4404d100b4400d10633416cd0533412cd043340ecd033340acd083241ec9073241ac90632416c90532426c50931422c5083141ec5073141ac50631426c10930422c1083041ec1073041ac10c2f42ebd0b2f42abd0a2f426bd0e2e436b90d2e432b90c2e43ab50e2d436b50d2d432b50eac438b10dac434b10fab43cad0eab438ad0faa43ca90fa943ca510284429d102744699112644299122544695112544691112446aad1432f60abd822f606bd812f602bd842e60eb9832e60ab9822e606b9862d616b5852d612b5842d60eb5882c61eb1872c61ab1862c616b188ab620ad87ab61cad86ab622a9882a61ea9872a62aa58a29626a58c2862ea18ca76309d8ba7632998c26636918d246368d8d23638898da263a858e2163e818f20664ec5d83af7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage48 (q : ℕ) (lo : 917632886 ≤ q) (hi : q < 921827190) :
    Reach weight (range 132) 7 q :=
  certificate 917632886 4194304 332 input48 (by decide +kernel) (by decide +kernel) q lo hi

private def input49 : ℕ := 0x245932f1167922d11e753ac1306d3aa12e75b1104ccc810a6660c8313142d898120c0c40c60608baf30855798426bcc4115e60cd2e30865718730b8c5975c620bae31a51718c26b8c7925c604dad30a69698730b4c2985a638aad31a51698e26b4c6935a63c92d30671618436b0c51858634bac31c59618f2ab0c69558640a2c31a51619124b0c31b56620d2b31865598b32acc81756640b2b3225559803ca8c31d5462ce2a31471518838a8c59b54624daa32065518d32a8c81854648baa32a5951922ca8c9955460cfa93087949823ca4c09e5262cea931475498e36a4c69b52638d2931869498e32a4ca165264cb2930a7d418a3ca0c39e50634e283206d418f36a0c71b50634da832469419232a0ca1850650ba830085398b3c9cc51e4e640ea731c75398d3a9cc89c4e63ce273266d3992369cca9a4e64cd2732a653993329cca184e60112630e8531854298c2214c62902630e81318f3e98c71f4c634fa631a7931943a98c91d4c658e263287131963698ca9b4c650da63306931983298c1234a6051a53008d29854494c1224a60112531685298a4294c4a14a61d0a530c8529933e94c91f4a644fa531e7d29933c94c91e4a644f2532e7529973894cb1c4a654e253306929983294c2234860d1a43048d21814690c3a2486191243088921834490c122486290a431085218e4090c6a04862d0243148121923e90ca1e48648f2432e7521963a90ca9d48650ea43307121993490cc1a4862512331089198e428cc6214662d0a332081198e408cca9f46650fa332c7919953c8ccc1d46664e23330711999368cc8214463d0a231c85118d4288c9204463d02232e7d11963e88cb1e44654f223347511993a88cc1d44668e2233271119a3688cb20426550213288109934084cc9f42668f2133279099b3a84cd9c42668fa03327d019b3c80cd1e40664f2033875019b3a80ce9e3e621aa076a819aa056a811aa036a809aa016a801aa0968821a20768819a20568811a20368809a20168801a20e668359a0c6682d9a0a668259a086681d9a06668159a1164841920f64839920d64831920b648299213628498a11628418a0f628398a0d62851821360849821160841820f6083982185e85d7a165e8557a145e871721b5c86972195c8756a1c5a86d6a1a5a8656a1d58871621b5887d5a1e568755a1c5687d521e5487d4a1e528854220508853a204e88d32224c88532244a88d2a224a88d2222488d55a2875ec197b055ec117b035ec097b085cc1d73065cc1573045cc316b0b5ac296b095ac216b075ac41630f58c39630d58c31630b58c455b1056c3d5b0e56c49531154c41530f54c39531552c514b1352c65431850c5d43194ec613b194cc61331a4ac6d231a48c6d1b1a46c71131b44c750b1c42c7d031e40cc9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage49 (q : ℕ) (lo : 921827190 ≤ q) (hi : q < 926021494) :
    Reach weight (range 132) 7 q :=
  certificate 921827190 4194304 365 input49 (by decide +kernel) (by decide +kernel) q lo hi

private def input50 : ℕ := 0xa40a158943edc8c1b6e45913520221998618c4c1175e614aaf30251798824bcc5175c630b2e31855718038b4c01b5a61ccad30865698332b4c6165a62cb2d31851699022b4c09c58600e2c30c6d618436b0c31a5861ccac31461618e2eb0c79558618eab30475598938acc41c5661ce2b3106d598b34acc79856644bab32459599328acc91456644a2b3067d51823ea8c09f5460cf2a30479518a3aa8c31d54628e2a3186d518b36a8c79954644c2a3285d51803ea4c31e52610f293147549893aa4c39d5262ce2931471498e36a4c69b5264cc293226149952ca4c49f50620f2830e79418d3aa0c71c50640da832269419132a0ca985064cc2832a5d4183409cc1204e60102731879398b3c9cc89c4e640e273266d3996349cca9a4e64cd2732a653994329ccb184e60d1263008931884298c1a14c62d0263148131894098c3a04c63cfa631c7d318d3e98c91e4c644f2632079318e3c98c91d4c658e2632e6d31963698ca9b4c65cd263306531824694c0a34a61912530889298b4294c5214a6250a530e85298b4094c5204a64cfa53207d29933c94c91e4a644f2532e7529963a94ca1d4a65ce2532c7129983694cc9a4a660d253088d21824690c0a34862112430e8921854490c1a24862d0a431485218c4090c5a048648fa43227d21943c90c99e48648f2432e7521953a90cc1c48660da433269218b448cc5224662112330e89198e428cc62146658fa332a7d19943e8cc99f4665cf2332a7919943c8ccc1d46668e2333271199a368ccc9b466390a23268111924088c8a04465cfa232c7d11973c88cd1d4466ce223347111993888cba04265902132a8109944084c9a042668fa13327d09983e84cd1e42664f2133079099b3e80cc9f4066cf203347901896a821aa076a819aa056a811aa036a809aa016a801aa0a68825a2086881da20668815a2046880da20268805a200688399a0d668319a0b668299a09668219a07668199a126484592106483d920e64835920c6482d9213628498a11628418a0f628398a0d6285582146084d82126084582106083d82185e85d7a165e8557a145e875721c5c86d721a5c865721d5a8716a1b5a8696a195a875621c5886d621f568795a1d5687d521e5487d4a1e528854220508853a204e88d32224c8912a234a8892a23488892235568a217b075ec197b055ec117b035ec2573085cc1d73065cc1573045cc356b0c5ac2d6b0a5ac256b1158c41630f58c39630d58c31631156c415b0f56c395b1254c45531054c3d531652c554b1452c4d4b1950c61431750c653b184ec6533184cc692b1b48c69231b46c691b1c44c750b1c42c7d031e40cc9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage50 (q : ℕ) (lo : 926021494 ≤ q) (hi : q < 930215798) :
    Reach weight (range 132) 7 q :=
  certificate 926021494 4194304 350 input50 (by decide +kernel) (by decide +kernel) q lo hi

private def input51 : ℕ := 0x1a3ad841173cd446153ed0429c52b04c206a43943220211a18216ccc108666103b330e31918514c8c38e6260c6b130a31898520c0c48c60608baf3025d798826bcc6115e6307af30869718132b8c6965c634aae31c51718f24b8c11c5a600dad30469698c2ab4c8145a64492d30275618138b0c29b58604dac30a69618b32b0c51858638b2c3225161823aacc61a56628cab3225d59932cacc89556604faa30a7951823ca8c59d54628eaa31871518b38a8c61b5462cdaa31a65519130a8c79854650baa32a5951942aa8c31f52610fa930c7949823ca4c51d52624ea931c71498e36a4c79a52648ca932265499032a4c91852644c2932c5d49942ea4ca16526010283167941893ca0c39e50640e2831e71418d38a0c81b5063cda831c6d419432a0cb9850658c2832a61419430a0cb17506050a7300853984409cc1204e6010273187d398a3e9cc71e4e63cea731c753991389cc81c4e63ce273246d3991369cca1a4e64cd2732e653995329cc1a24c6091263028931804498c4214c61d0a630c8531854298c5a04c62102630e8131923e98c89f4c640fa631e7d31923c98c81e4c63cf2632c7531943a98cb1c4c654e2632c6d31953698cc1a4c660ca63009129844694c1a34a6051a53008d29864494c2a24a6111253068929814494c6214a6290a53128529884294c7204a6350253267d29923e94ca1e4a64cf253247929973a94cb1d4a660e2532e7129983694cc9a4a6151a43088d21834690c1234861d12430a8921844490c621486250a431c81218d4090c99f48648fa432a7921953a90cc1c48660da433269218b448cc4a24662112330e89198c428cc8a04664102331e81198e408cc6a04665cfa332e7919963c8cca9e46650f2333275199a388ccc1c46668da33326d19914288c7a14464d0223248111914088c8204465cfa232c7d11983c88cb9e44668ea23327511974084cb20426550213288109983e84cd1e42664f2133875099b3a84cd9f40668f203387501896a821aa076a819aa056a811aa036a809aa016a801aa0b68829a20968821a20768819a20568811a20368809a201688399a0d668319a0b668299a09668219a0766849921164841920f64839920d6483192146284d8a12628458a106283d8a0e62859821560851821360849821160841820f608657a185e85d7a165e8557a145e875721c5c86d721a5c865721d5a8716a1b5a8696a1e58875621c5886d621f568795a1d5687d521e548814a1f528794a215088142224e8853a204e88d32224c8912a234a8892a23488d55a2885ec1d7b065ec157b045ec2973095cc2173075cc1973055cc356b0c5ac2d6b0a5ac256b1158c41630f58c39630d58c495b1156c415b0f56c395b1254c45531054c594b1552c514b1352c65431850c653b184ec6533184cc692b1b48c69231b46c691b1d44c71131e42c750b1c42c7d031e40cc9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage51 (q : ℕ) (lo : 930215798 ≤ q) (hi : q < 934410102) :
    Reach weight (range 132) 7 q :=
  certificate 930215798 4194304 376 input51 (by decide +kernel) (by decide +kernel) q lo hi

private def input52 : ℕ := 0xc9a86224cfb820009a9830cd0c18a666104b33023d91851cc4c1116062473030c3981871ac0c2175e614b2f30e51798528bcc4935e63482f31441798336b8c2995c62cbae31c55718d2ab8c7135c64092e3086d698334b4c4995a61ccad30e61698e2ab4c8125a60ceac30075618538b0c31a5861ccac31a61618b30b0c79758648a2c32051619126b0c01e56620eab30a75598b32acc6985664cbab3245d59863ea8c29f54608faa3027d51863ca8c11e54620eaa31671518a38a8c71b54634daa32069518e34a8c89954644c2a3206151962ea8ca1554614fa93087d49833ea4c11f5261cf2931875498e38a4c71b52634da93186d499130a4ca9752650ba930081418b3ea0c51f5062cf283147941893ca0c71d50634ea832071418e38a0c91b50640da832269419432a0c9195065cc28308853980429cc3a04e60d0273167d398e3c9cc81c4e65cd2732a693994349ccb994e654ca7328653997309cc0234c60d1263008931884298c3a14c6190a631681318a4098c4a04c6210263247d31913e98c91e4c644f2632079318f3c98cb1d4c650ea63267531973898cb1c4c654e2632e6d31963698cc9a4c660d2630a8d29844694c0a34a61912530a8929844494c6214a6290a531c81298c4094c5a04a648fa53227d29943c94c91e4a654ea532e7129864690c2a34860d1a43048d21814690c4224861d12430c8921854490c6214863d02431c81218d4090c62048654fa43287d21933e90c91f48658f2432e7521983890cc9b48664d2431689198a448cc422466410a331e85198e428cc9204664502331e8119973e8ccb1f46650fa332e7919963c8cca9e46664ea333075199a388ccc9c46668da33326d19924288c8214463d0a23248111914088cc1f44668ea233275119b3888cd1c4465d02132c8109954084ca2042668fa13327d099a3c84cc9e42670ea13387d019b3e80cd1f40670f2033679018a6a825aa086a81daa066a815aa046a80daa026a805aa006a82da20a68825a2086881da20668815a2046880da20268805a20e668359a0c6682d9a0a668259a086684d92126484592106483d920e64835920c648558a146284d8a12628458a106283d8a166085582146084d82126084582106083d82195e8617a175e8597a155e875721c5c86d721a5c865721d5a8716a1b5a8696a1f58879621d58871621b5887d5a1e568755a205487d521e548814a1f528854220508893a214e8813a244c88d32224c8912a234a88d2235568a0183085ec1d7b065ec157b045ec2973095cc2173075cc19730d5ac316b0b5ac296b095ac45631058c3d630e58c35631256c455b1056c3d5b1354c49531154c594b1552c514b1950c6143194ec613b194cc692b1b48c69231c46c6d1b1d44c71131f42c790b1d42c7d031e40cc9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage52 (q : ℕ) (lo : 934410102 ≤ q) (hi : q < 938604406) :
    Reach weight (range 132) 7 q :=
  certificate 934410102 4194304 366 input52 (by decide +kernel) (by decide +kernel) q lo hi

private def input53 : ℕ := 0x20ba86023cf235a2092255820423430c21998120c8c2126060c9303064581812ebcc2165e62c9af31c41798c20bcc21a5c618cae30865719124b8c09c5a620d2d31065698b30b4c8165a63cb2d32251699226b4c8935a604eac30671618238b0c09c58624dac3086d618336b0c59958628cac31265618d30b0c618586489ac3007d59863aacc29d56630dab3166d598a36acc41b56638d2b31669599130acc81856650aab30e7d51863ea8c29f5460cfaa30679518c3aa8c69c54630e2a31671518a38a8c71b54640d2a32465519330a8c91854658baa3285d51883ea4c31f52614fa93127949883ca4c31e52614f2931675498d38a4c71b52634da932665499430a4c91852654b2930881418240a0c0a0506010283147d41893ea0c61e50628f283127941883ca0c71d50640e283246d419036a0c79b5064cd2832269419332a0cb1850650c28308853983429cc1214e61d02730c81398e3e9cc69f4e62cfa731a7939923a9cc81d4e644e273286d3997349cca1a4e65cca732c653995329cc0234c6151263088931834498c1224c6051263008931884298c3a14c6190a631881318b4098c5204c6250263227d318f3e98c99e4c648f2632079318f3c98cb9d4c658ea63287531973698cb1b4c664d263029129804894c2a34a6091a53028d29894494c4224a61d12530c8929854494c2224a62d0a531485298d4094c6204a650fa53247d29963c94ca9e4a650f253267929973a94cb1d4a660e253326d29983694c323486151a43088d21834690c123486251243108921864490c2a2486350a43148521904090c72048658fa432a7d21943e90c99f4865cf2432a7921943c90c99e48660ea43306d21993490c6224662d123314891990428cc7a1466390a331a851990408cc7a04665cfa332c7d19973c8cca9e46668ea33327519983a8ccd1c46664e233346d19924288c8a1446410a23288111934088c920446450223327911983c88cd9d44668ea233275119b3888cba04265902132a81099a3e84cd9e42668f2133279099c3a84ce1f4066cfa033879019b3c80c5b5414d504b5410d503b540cd502b5408d501b5404d500b5400d50634416d10534412d1043440ed1033440ad10234406d1083341ecd073341acd0633416cd0533412cd09b2424c908b2420c907b241cc906b242cc50ab1428c509b1424c508b1420c507b142ec10b3042ac10a30426c10930422c10830434bd0caf430bd0baf42cbd0eae438b90dae434b90ead438b50dad43eb10f2c43ab10e2c43ead0f2b440a90faa43ca91029442a110284449d10a74409d12a64489911a64449912254469511a446aa05830060c297b095ec217b075ec197b055ec2d730a5cc2573085cc1d73065cc396b0d5ac316b0b5ac296b1158c41630f58c39631256c455b1056c4d531254c45531752c594b1552c514b1950c6143194ec613b1b4ac692b1b48c711b1b46c75131c44c7d0b1e42c750b1f40cc9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage53 (q : ℕ) (lo : 938604406 ≤ q) (hi : q < 942798710) :
    Reach weight (range 132) 7 q :=
  certificate 938604406 4194304 381 input53 (by decide +kernel) (by decide +kernel) q lo hi

private def input54 : ℕ := 0x4cda26024cb2a562450a75423c83d2145de11a3cd88d26624103b430035998114ccc388666008b23044589821ec4c50d6262c63130645818222c0c290606147b030c5d798a24bcc5915e614dae30869718632b8c6965c638aae31c5171823ab4c7165a63caad30a75618738b0c29c58610e2c30c6d618d30b0c91658608fab3107559853aacc59c56628e2b31271598d34acc61a5663ccab31c65599130acca9656614faa3067d51823ea8c09f54614f2a30879518b3aa8c51d54638e2a31871518f36a8c61b54644d2a32069519330a8c91854654baa3285d51873ea4c31f52624f2930c79498d3aa4c59d52638e2931e6d498e36a4c91a5264cca932465499032a4c9985261102830081418b3ea0c49f50630f2831279418f3aa0c71d50640e283266d419236a0c89b50640da831e6d419434a0c91a50658ca832a65419432a0c9995065cc2830a853984429cc1214e61d02730881398d3e9cc61f4e63cf2731c7939923a9cc89d4e640ea731e753994389cc91c4e650da732a693994349ccb994e654ca73028d31854498c2224c60d1263048931804498c5a14c6290a63108531874298c6204c62d0263267d31923e98c89f4c640fa631e7d31933c98c89e4c658ea632a7531963898ca9c4c660da63326931814894c0244a6191a53088d29834694c1234a6011a53108929864494c2a24a6350a531e81298c4094cb1f4a654fa532c7929953c94c99e4a660ea532e7529993894cc9b4a6211a430e8d21864690c2a3486111a43068d21824690c4224861d12430c89218e4290c5a14864102431e81218e4090c6a048658fa432a7d21943e90c99f4865cf2432c7921953c90ca1e48660ea43347121993890cc1c48668da43326d218c448cc5a2466410a331c85198d428cc9204664502332081198f408ccb9f46654fa332e7919963c8ccd1d46664ea333075199b388ccd1c46664e233346d19934288c921446450a232085118f4288ca204464d0223248111983e88cc1e4466cea233475119b3888cba04265902132a81099b3e84cd1f4266cf2133479099c3e80cd9f40674f2033879019b3c80c5b5414d504b5410d503b540cd502b5408d501b5404d500b5418d105b4414d104b4410d103b440cd102b4408d1083341ecd073341acd0633416cd0533426c90932422c9083241ec9073241ac90b3142ac50a31426c50931422c5083141ec50bb042cc10ab0428c109b0424c108b0434bd0caf430bd0baf43ab90e2e436b90d2e43ab50e2d436b50fac43cb10eac438b10fab43cad102a43ea910a9440a510a8440a111274429d12a64489911a64449912254469511a446aa09830160c01830a5ec257b085ec1d7b065ec31730b5cc2973095cc2173075cc3d6b0e5ac356b0c5ac2d6b1158c41630f58c39631356c495b1156c51531354c49531752c594b1552c65431850c653b184ec69331b4ac692b1c48c6d231c46c6d1b1d44c71131f42c790b1d42cc9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage54 (q : ℕ) (lo : 942798710 ≤ q) (hi : q < 946993014) :
    Reach weight (range 132) 7 q :=
  certificate 942798710 4194304 379 input54 (by decide +kernel) (by decide +kernel) q lo hi

private def input55 : ℕ := 0xba34ca4489674434f3922491b10d52cc8ca564435531220ad81204cc0800b686083b430435998118ccc388666144333083d918816c8c2926262873131035898026c0c392606049303124181891cc0c0195e600c2f30859798928bcc4145e618a2f30671718138b8c21b5c60cdae3026d718934b8c7965c63ca2e3204d71823ab4c01d5a610dad30e65698a30b4c7175a644aad32055699128b4c9135a600f2c30c7561853ab0c19d58608eac30275618b34b0c9175864ca2c3067d59823eacc21e56608f2b3127559873aacc29d56628e2b3166d598a36acc61a56638cab32061598f30acc99756648bab3285559873ea8c31f54624f2a30a79518c3aa8c51d54638e2a31a71518f36a8c69b54640d2a31e69519332a8ca1854650baa3008149873ea4c29f52628f2930e79498e3aa4c69d5262cea931e71498e38a4c81b5263cda931c6d499134a4c91952658c293266149962ea4c0215061502830881418040a0c59f50628fa831a79418b3ca0c51e50640ea832471419038a0c91b50644da83206d419534a0c99a5065cca832c65419532a0ca195065cc2832c61419530a0c3214e60d0a7302853989409cc4204e61d02730a813984409cc79f4e634fa73187d398d3c9cc89d4e650e27326713996369cca9b4e650da732e693995349ccc194e65cca73068d31804698c3a24c61112630689318b4298c4a14c6210a630e85318d4098c5a04c6290263267d31923e98c89f4c64cf263247931913c98cb9d4c658ea63307131983498c2244a60d2253049129814894c0244a6191a53048d298a4494c4a24a61912531c85298c4294c5a14a64102531e8129963e94ca9f4a650fa53267d29973c94cb1e4a654f253307529973a94cc9c4a660da53108d21874690c323486151a43088d218b4490c522486251243108921874490c721486350a432281218e4090c6a04865cfa432c7d21943e90cb9e48658f2432a7921943c90cc9d48660ea43347121993890cd1b4863512331889198b448cc522466450a332085198f428cc7214664d023324811991408cc82046660fa332e7d19983c8ccb9e46668ea333275199b388ccd1c466490a23228511964088caa0446510223327d11983e88cc9e44670ea233675119a3a88cd9c4466102132e8109964084cd9f42670f2133679099a3c84ce9f40670fa03367d019d3c80ce1e4066cf20318d505b5414d504b5410d503b540cd502b5408d501b5418d105b4414d104b4410d103b440cd102b4422cd083341ecd073341acd0633416cd0533428c909b2424c908b2420c907b241cc906b242ec50b3142ac50a31426c50931422c5083142ec10b3042ac10a30426c10930422c10d2f432bd0c2f42ebd0eae438b90dae43cb50ead438b50dad43eb10f2c43ab10fab43cad102a442a51029442a110284469d11274429d12a64489911a64449912254469501b0604c180b0600c185af614bd84af610bd83af60cbd862e616b9852e612b9842e60eb9882d61eb5872d61ab5862d616b5892c622b1882c61eb1872c626ad892b622ad8a2a626a9892a62ea58b2962aa58ca8630a18ca76309d8d26636958d25638918da46388d8ea2638898fa163c858ea1666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage55 (q : ℕ) (lo : 946993014 ≤ q) (hi : q < 951187318) :
    Reach weight (range 132) 7 q :=
  certificate 946993014 4194304 409 input55 (by decide +kernel) (by decide +kernel) q lo hi

private def input56 : ℕ := 0x5209d988c408588993c95508d2ef08c9d704411b722ea971010cd0c18b666047b230c35918c1cc0c50d60608c2f3105d79882cbcc3945e6388af31a45798e1ebcc09c5c618dae30a6d718336b8c11b5c634b2e3244d71823ab4c21c5a618dad3086d698336b4c39a5a628cad31a61698c30b4c8955a644a2d31e5169803cb0c11d58618e2c3126d618c32b0c59958640c2c31c6161922eb0c91658648aac3225561863aacc61c56634dab31e65599130acc81856654bab3285d59932eacca1656614faa31479518d3aa8c51d5463ce2a31a71518c38a8c79b54648d2a32665519232a8c81954654c2a32c5d518140a4c02052624fa931679498a3ca4c39e52638ea932071498f38a4c71b52644d2932069499432a4c99952658c2932861499330a4c121506050a830085418440a0c120506010283147d418e3ca0c69e5062cf2832275418e3aa0c99c50648e2832071419634a0ca9a50650d2832e65419632a0ca995065cc2832c614180449cc3214e6150a7308853982429cc4a04e62102730e813985409cc81f4e63cfa731c7d398d3e9cc79e4e634f273267539923a9ccb1c4e654e27328713996369ccb9a4e654d27330653997329cc1a34c6091a63028d31804698c3224c61512630689318c4298c5a14c6250a631c81318c4098c91f4c64cf263247931973a98cb1d4c65ce263089129824894c0a44a60122530a8d298b4494c5224a62512530e89298d4294c6214a62d0a53228129904094c7a04a63902532e7d29963e94cb9e4a654f253287929983a94cd1c4a664e253326d29894690c4234861d1a430c8d21854690c2234862d1243148921894490c7a1486390a431a85218c4290c9204864502432c7d21953e90ca1f4865cf2432c7921953c90ca1e48664ea433075219a3890cc9c48668da43326d218e448cc6a246631123316891992428cc8a1466410a331e851992408ccc1f4665cfa33307919973c8ccd1d46664ea333671199a388cc9a1446490a23228511964088ca204464d0223327d119a3c88cc9e44670ea233675119b3888cc204265d0213387d099b3e84cd1f42670f2133679099d3e80ce1f4066cfa033a79019c3c80c635416d50535412d5043540ed5033540ad5023541cd106b4418d105b4414d104b4410d103b440cd10933422cd083341ecd073341acd0633416cd0a32426c90932422c9083241ec90bb142cc50ab1428c509b1424c508b142ec10b3042ac10a30426c10930434bd0caf430bd0eae438b90dae43eb50f2d43ab50e2d436b50fac43cb10eac43ead0f2b442a9102a442a51029444a110a8440a111a74449d10a744a9912264469911264489501b0604c180b0600c185af614bd84af610bd83af61ab9862e616b9852e612b9842e60eb9882d61eb5872d61ab5862d624b188ac620b187ac628ad89ab624ad8a2a626a9892a62ea58b2962aa58ca8630a18ca7634998da5634958e24636918ea36388d8f2263a898e2263e858f21666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage56 (q : ℕ) (lo : 951187318 ≤ q) (hi : q < 955381622) :
    Reach weight (range 132) 7 q :=
  certificate 951187318 4194304 381 input56 (by decide +kernel) (by decide +kernel) q lo hi

private def input57 : ℕ := 0xf369d708142a9588e44a150a0448d408e50d0892b5e42d6ae20821a98212d0c0876861463330451898028c4c2126260c8b13044589802ec0c096606109b030e3d81891cc0c50d60604caf30065798430bcc1985e628aaf31051798d26bcc7115e614e2e30671718636b8c29b5c614d2e31465718f2ab8c7155c6489ae30875698438b4c11c5a618dad31069698734b4c9165a648aad3244d69873ab0c29d5860ceac3166d618a36b0c6195862ccac31c6161912eb0c8175864cb2c3245961942ab0c89558614fab3067d59823eacc41d5662ce2b31c6d598f34acc69a56644cab31c65599330acc89856654bab3265d59942aacc02054628faa30e7d51863ea8c49e54638eaa31675519038a8c79c54638e2a31a6d519334a8c91a54640d2a32665519530a8cb175460902930281498b3ea4c51f5261cfa930c7d498a3ca4c49e52620f2930e79498e3aa4c61d52644e2932071498f38a4c71c52648da93206d499234a4cb9852658c2932861498442a0c0215061d02830c81418440a0c71f50638f283187941923aa0c89d50640ea832671419038a0cb9a50658d2832869419732a0cb1950654ca832e614182449cc0a24e61d0a7304853987409cc3204e640fa731e7d398d3e9cc81e4e63cf273287539933a9cc91d4e644ea732c713994389ccb1b4e650da732e693998329cc0244c6151a63068d31814698c0234c61912631885318b4298c5214c6250a631c81318c4098ca9e4c650f263267931973a98cb1d4c660e2630a9129844894c1a44a6092253009129894694c4234a6191a530a8d298b4494c4a24a62112530e89298e4294c6214a64502532081298f4094c7204a658fa532e7929953c94ca1e4a664ea53347129993894cd1b4a664da53128d21884690c3a3486191a430a8d218c4490c5a24862912431e8521924090c8204863d02432e7d21963e90ca1f4865cf2432c7921953c90cd1d48664ea433075219a3890cc9c48668da431c89198d448cc622466490a332085198f428cca204664d0233228119983e8ccc1e4666cea33347519993a8ccd9c466510a23268511924288cba04465902232a8111944088cd1f44664fa23307d119a3c88cc9e44670ea233081099b3e84ce1e4266cf2133a7d019c3e80ce9e40670f20318d505b5414d504b5410d503b540cd502b541cd106b4418d105b4414d104b4410d103b440cd10933422cd083341ecd073341acd063342cc90ab2428c909b2424c908b2420c907b242ec50b3142ac50a31426c50931422c50bb042cc10ab0428c109b0436bd0d2f432bd0c2f43cb90eae438b90dae43eb50f2d43ab50e2d43eb10f2c43ab10fab43cad10aa440a910a9440a51128442a110284469d11274429d12a64489911a6448950031608c181b0604c180b0600c1862f616bd852f612bd842f60ebd86ae618b985ae614b984ae622b5882d61eb5872d61ab5892c622b1882c61eb18a2b626ad892b628a989aa624a98ba962ca58aa9632a18c28634998da5634958e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage57 (q : ℕ) (lo : 955381622 ≤ q) (hi : q < 959575926) :
    Reach weight (range 132) 7 q :=
  certificate 955381622 4194304 391 input57 (by decide +kernel) (by decide +kernel) q lo hi

private def input58 : ℕ := 0x2cc9d6c210ca368244b1e68234d295c26cfa8522792254c224abd2248db91c52c0800a686105b330a4191811ec8c50d646285b23045589802ac4c014626009b130e45898920c4c1195e608c2f31e4179843ab8c19c5c604e2e30c6d718536b8c8145c608ead31071698736b4c41a5a624cad31a6169912cb4c8165a64caad31e5569873ab0c31d58620e2c3166d618a36b0c71a58628d2c31a6161922cb0c89658650aac30c7d59853eacc31e56628e2b31c6d599232acc8195664cc2b3226159952eacca1756650b2b32855598240a8c0a05461cfaa30c7d518b3ca8c39e54634eaa31875518f38a8c69c54644daa3206d518f36a8c89a54650caa32a61518240a4c59f52620fa930e7d498c3ca4c59e52628f2931e75498d3aa4c61d52644e2932071498e38a4c91b52644da93206d498f36a4c89a5264cca932e61499430a4c221506090a830285418042a0c4205061d02830c81418540a0c2205060d02831c7d418c3ea0c61e5063cea832671419436a0c91b5065cd2832a69419434a0cb995060d127302893980449cc4a14e6210a730885398b409cc5204e62502732079398f3c9cca1d4e64cea7324753997389cca9c4e650e2732e6d3996369ccc1a4e65cd273306539804a98c1244c60522630a8d31844698c0a34c6011a63128931884498c3a24c61912631885318b4298ca1f4c64cfa63247d31963c98ca9e4c64cf263307531973a98cc1c4c668da63326d31983698cc9a4c6152253089129834894c1244a6251a53108d29874694c2a34a63112531689298a4494c4224a63d0a531c85298d4294c9204a64502532081298f4094cb9f4a658fa532a7d29973c94cb1e4a654f2533275299a3894cc9c4a668da53326d298b4690c523486211a430e8d21864690c6224862d12431489218e4290c6a1486490243228121904090cb9f48658fa432a7d21973c90cb1e48668ea433075219b3890cd1c48664e243346d218e448cc6a246631123326851992428cc8a1466410a331e851994408cc9a0466490233307d19993c8ccc1e4666cea33347519993a8ccd9c466550a23268511924288cba04465902232a81119a3e88cc9f44660fa233479119c3a88cd9d446610213387d099b3e84ce9e42670f2133679099d3e80ce1f40674f2031cd506b5418d505b5414d504b5410d503b540cd502b541cd106b4418d105b4414d104b4410d10933422cd083341ecd073341acd063342cc90ab2428c909b2424c908b2420c907b242ec50b3142ac50a31426c50931430c10bb042cc10ab0428c109b0436bd0d2f432bd0c2f43eb90f2e43ab90e2e436b90fad43cb50ead438b50fac43cb1102b43ead0f2b442a9102a442a51029444a110a8440a111a74449d12a64489911a64489500b1600c582b0608c181b0604c180b0600c1862f616bd852f612bd842f60ebd86ae618b985ae614b984ae622b5882d61eb5872d61ab5892c622b18a2b626ad892b62aa98a2a626a9892a62ea58b29632a18d27636998d26636958d2563a918e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage58 (q : ℕ) (lo : 959575926 ≤ q) (hi : q < 963770230) :
    Reach weight (range 132) 7 q :=
  certificate 959575926 4194304 393 input58 (by decide +kernel) (by decide +kernel) q lo hi

private def input59 : ℕ := 0x1c4de90c5ab8800b6a6104b530425a98018d0c30d666185333123591861ac8c116626248b13183989822ac0c09560618a3030251818526c0c49160608caf3105d79862ebcc5955e614eae30c71718538b8c21c5c624dae30a6d718b32b8c7975c638bae32459718f2cb8c9155c64ca2e3245171853ab4c19d5a600ead30e71698438b4c59a5a62ccad31a6169902eb4c9155a640aad3127561883ab0c59c58628e2c30e71618d34b0c79958638cac3245961942ab0c99558620fab30e7d59833eacc41e5661cf2b30c79598c3aacc61c56630dab32065599130acca975662cfaa3147d51883ea8c71d54634eaa31875519138a8c79c54634e2a3246d519036a8c99a5464ccaa32c61518440a4c1a0526090293187d498b3ea4c49f5262cf2931479498f3aa4c71d52634ea932471499336a4c91b52644da93206d499534a4c999526150a830885418242a0c4205061d02830a81418440a0c69f50630fa832475419338a0c91c50644e2832a6d419436a0cb9a50658d2832869419732a0ca9950611127306893981449cc0224e6250a7310853987429cc3214e6150a731681398a409cc4a04e6210273227d39903e9cc79f4e638fa732279398f3c9cca9d4e650ea732e713994389ccb9b4e660d273306539824a98c1a44c60122630e8d31864698c1a34c6091a63028d318a4498c4a24c61d12630c8931854498c7214c6310a631685318a4298c8204c6350263287d31933e98cb9e4c658f263307531993898cd1b4c664da63306d31864894c2a44a6112253049129814894c5234a6211a530e8d29864694c2a34a63112531689298a4494c4a24a6410a531e85298e4294c6a14a64902532281298f4094cb9f4a658fa532a7d29973c94cb1e4a668ea53327529993894c5a3486291a43128d21884690c3a34863512431889218b4490c8a1486410a431e85218e4290c6a14864d0243248121914090cb1f4865cf2433475219b3890cd1c48664e2432089198f448cc72246635123326851992428cc8a1466410a332c811995408cca204664d0233327d19983e8ccc1e46670ea333675199a3a8ccd9c466590a232a8511944288cba0446590223347d11993e88cd9e44668f2233875119b3a88cca04266102133a7d099c3e84cd9f42674f2133879099b3c84ce9f40674f2031cd506b5418d505b5414d504b5410d503b540cd507b441cd106b4418d105b4414d104b4410d109b3424cd08b3420cd07b341ccd06b342ec90b3242ac90a32426c90932422c9083242ec50b3142ac50a31426c50c3042ec10b3042ac10a30438bd0daf434bd0caf430bd0fae43cb90eae438b90fad43cb50ead43eb10f2c440ad0fab442a9102a442a51029444a110a84469d112744a991226446991225404c580b1600c582b0608c181b0604c180b0600c186af618bd85af614bd84af61cb986ae618b985ae614b984ae622b5882d61eb5872d61ab589ac624b188ac628ad89ab624ad8aaa628a989aa630a58ba962ca58d27636998d26638958da563a918e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage59 (q : ℕ) (lo : 963770230 ≤ q) (hi : q < 967964534) :
    Reach weight (range 132) 7 q :=
  certificate 963770230 4194304 394 input59 (by decide +kernel) (by decide +kernel) q lo hi

private def input60 : ℕ := 0x71156bc442348bc472a6443d63024695791f50b482086a6045343142d998614ccc311646108b23005989842ac4c11562608a3130c49898922c4c41062608ab030055818628c0c29460608a303124d818724c0c5116061c8b030269798432bcc1995e608caf3145d79892cbcc5955e63c8af30a75718638b8c49b5c618dae3166571922eb8c8975c63caae3027969803cb4c31d5a610ead31271698b36b4c59a5a638cad3225d69922cb4c9155a64ca2d3047d61813eb0c01f58614f2c3027961893ab0c31d5862ce2c31471618838b0c61b58624dac32065618d32b0c91858620f2b30e7959843cacc61d56640dab31c6d599034acc79a56640cab32861599230acca97566010aa30681518040a8c59f54628faa31679518f38a8c71c54648daa3206d519434a8c91a54650caa32665519530a8c2a05261102930681498240a4c0a0526010293167d49893ea4c61e5262cf2932275498e3aa4c91c52644e293266d499236a4c89b5264cd2932c65499630a4c022506190a830885418342a0c121506010a831281418840a0c3a05061502830881418e3ea0c81e50638f2832675419438a0c99c50648e2832e6d419536a0ca1b5065cd2832c69419732a0c0234e601127312853987429cc2a14e631027316813989409cc91f4e644fa73267939923c9cc89e4e63cf2732c7539943a9cca9c4e650e2732e6d3998349ccc194e60d2a63049531814a98c0254c6112263049131814898c4234c6191a630a8d31844698c1a34c6051a631689318a4498c4224c61912631c85318d4298c8204c63d02631c8131963e98ca1f4c65cf2632c7931953c98cc1d4c668e263327131983898cd1b4c664da630e9129864894c2a44a6112253069129824894c5a34a6291a53128d29874694c3234a63112531689298a4494c8a14a6410a531e85298e4294c6a14a64d0253248129914094c8204a63d02532e7d29963e94cb9e4a658f253347529993a94cc1d4a66ce253347129993894cd1b4a62d1a43148d21894690c4234861d1a431c89218d4490c6224862d1243148921914290c8214864d0243248121914090cc1f4865cfa43307921973c90cd1d4866ce24334712190448cc7a246635123326851992428cc8a146655023328811993408ccc9f46660fa33347919993c8cce1d4666cea332c8511944288c9a14465d02232c8111954088cd9f44668fa23327d119b3c88cd1e44664f2233875119a4084cca04266102133a7d099c3e84cd9f42670f2133a7d019d3c80c73541ad50635416d50535412d5043540ed5083441ed1073441ad10634416d10534412d109b3424cd08b3420cd07b341ccd06b342ec90b3242ac90a32426c90932422c90c3142ec50b3142ac50a31426c50c3042ec10b3042ac10a30438bd0daf434bd0caf430bd0fae43cb90eae438b90fad43cb50ead43eb10f2c440ad10aa440a910a9440a511a8444a110a84489d11a74449d12a64489911a64489501b1604c580b1600c5833060ac18230606c18130602c1803061abd862f616bd852f612bd872e61ab9862e616b9852e622b5882d61eb5872d626b1892c62aad8a2b626ad892b62ca98aaa628a989aa630a58ba9634a18d27636998d26638958da563a918e2463a8d8e2363e898f2263a89902163e858f21666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage60 (q : ℕ) (lo : 967964534 ≤ q) (hi : q < 972158838) :
    Reach weight (range 132) 7 q :=
  certificate 967964534 4194304 417 input60 (by decide +kernel) (by decide +kernel) q lo hi

private def input61 : ℕ := 0xa3c89908612b578902cad608f42a558934aa1488214d0c20e666087333023999811accc40b6662483231239918b1ac8c50c64604b313005989842ac4c60e62604b303005981842ac0c49260620c2f3145d798a2cbcc5955e63c92f31c4979843ab8c29c5c624dae3106d718536b8c61a5c628cae3265971912cb8c01f5a618ead30a7569833ab4c41c5a618e2d30e6d698d34b4c8185a648b2d3067d61823eb0c09f58618f2c30a7961833cb0c31d5862ce2c31471618f34b0c79958634cac3206161942eb0ca9658614fab30c79598c3aacc59d56638e2b31a71599036acc79b56644d2b32069599132acca9856654bab30085518440a8c61f5462cfaa3127d518b3ca8c51e54640eaa31e75518d3aa8c81c54648daa3226d519036a8ca1a54648d2a32c65519530a8c1a1526050a930c81498540a4c1a0526010293187d498b3ea4c69e52628f2932275498f3aa4c71d5264ce2932471499138a4c91b52658d2932a69499434a4c99a5265cca932865499730a4c0225061d0a830285418940a0c3a05061502831c7d418d3ea0c81e5063cf2831c7941913aa0ca9c5064ce2832e6d419536a0ca1b5065cd2832c69419534a0cb995060512730089398b429cc4a14e61d0a730c85398a409cc4a04e648fa73227d39903e9cc79f4e648f2732e7539943a9ccb9c4e654e2732e6d3998349ccc194e60d2a63049531814a98c2244c60d2263049131804898c4234c6191a631689318a4498c3a24c6390a63188531914098c7a04c63902631a8131973e98cb1f4c654fa63287d31973c98cb1e4c650f263327531983a98cd1c4c664e2633071319a3698c4a44a61d22530a9129844894c5234a6251a53108d29874694c7224a63512531689298a4494c8a14a6410a531e8529934094c9204a6450253208129983e94cb9f4a660f2532e79299a3a94cc9d4a66ce2533471298c4690c5a3486291a43128d21884690c722486351243188921924290c8214863d0a43248121914090cc1f4865cfa433079219b3a90cd1d48664ea433671219a3890c7a246639123328851993428cc921466450a332e811996408ccaa0466510233347d19993e8ccc1f46668f2333279199c3a8ccba1446590a23288511974088cb20446550223367d119a3e88cc9f44670f2233679119a3c88cd204266502133081099c3e84ce9e42670f2133c7d019d3e80c33641cd506b5418d505b5414d504b5410d5083441ed1073441ad10634416d10534426cd0933422cd083341ecd073341acd0bb242cc90ab2428c909b2424c908b2430c50bb142cc50ab1428c50cb0430c10bb042cc10ab0428c10e2f436bd0d2f432bd0fae43cb90eae43eb50f2d43ab50fac43cb110ab440ad10aa440a91129442a51029446a11128442a112a74489d11a74449d12a64489901b1604c580b1600c5833060ac18230606c18130602c1803061abd862f616bd852f612bd87ae61cb986ae618b985ae622b5882d61eb5872d628b189ac624b18aab628ad89ab62ca98aaa628a989aa632a58c2962ea58d286349d8da6634998e25636958ea4638918f2363a8d8e2363e898f22640858fa1666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage61 (q : ℕ) (lo : 972158838 ≤ q) (hi : q < 976353142) :
    Reach weight (range 132) 7 q :=
  certificate 972158838 4194304 399 input61 (by decide +kernel) (by decide +kernel) q lo hi

private def input62 : ℕ := 0x64d1e6220072c6023cc2a582591a65426d22550281132222b5710f5ab8818c6a61043530a1da98318d0c308686008b330c35998718ccc40b6661c93231041918720c8c48d64600ab130a51898624c4c01860604b3030e5581822ac0c4126062ca2f3204d798f26bcc09d5c62cdae3146d718636b8c7195c634cae31c61718d30b8c9965c60cfad3047d69823cb4c29d5a628e2d31071698836b4c61a5a640c2d31e61698e30b4c6985a648b2d3225969922ab4c19f5860cf2c30279618b3ab0c51d58630e2c31e69618f32b0c69958640c2c32a5d61952cb0ca1658650aac30e7d59883cacc71d56630eab31675598f38acc79b56640d2b31e69599332acc89956658c2b32a61599330acc02054630faa3167d518b3ca8c51e54644eaa32075518d3aa8c99c54648e2a32271519336a8cb1a5464cd2a32a65519432a8c1215261902930a81498140a4c61f52638f2931a79498c3ca4c91d52640ea932471499138a4c81c52650da93266d499236a4cb9a52654d2932865498144a0c022506210a830e85418242a0c4a05061d02830c81418f3ea0c89e50640f2831e79418e3ca0c69e50650ea83267541913aa0cb1c50654e2832671419736a0ca9b5065cd283068d3982469cc0a34e6011a730c893985449cc2224e62d0a7312853988429cc3a14e63102731681398a409cc99f4e640fa73247939913c9ccb1d4e654ea7328753996389cca9c4e65cda7332693998349cc1a54c6092a63029531804a98c2a44c60d2263029131804898c4a34c6211a630e8d31864698c6224c62d1263188531924098c7a04c65cfa632c7d31973c98cb1e4c654f263287931993a98cc1d4c664e263346d31894894c3a44a6152253188d298a4694c4a34a6211a531c89298d4494c9214a6450a53248129914094cc1f4a65cfa533079299a3a94cc9d4a66ce2533471298c4690c5a3486291a431c89218d4490c6224864d0a43248521914290c8214863d0a43288121934090c92048660fa433079219b3a90cd1d48664ea4336712191448cc8224663d12332a851994428cc9a14665d02332c811995408ccd1f46664fa33347919993c8cce1d4666cea332c8511984088cba0446590223387d119b3e88cd1f44670f2233679119a4084cca042674fa13387d099d3c84cf1f4061db2066c815b2046c80db2026c805b2006c841aa0f6a839aa0d6a831aa0b6a829aa096a845a2106883da20e68835a20c6882da20a688519a13668499a11668419a0f668399a176485992156485192136484992186285d8a16628558a146286582186085d821660855821d5e8717a1b5e8697a195e87d721e5c875721f5a8796a1f588796221568815a21548815222528854a205288d42225088542254e8913a234e8893a254c8913236508c581b1604c580b1600c5833060ac18230606c18130602c1872f61abd862f616bd852f620b987ae61cb986ae618b985ae624b588ad620b587ad61cb58a2c626b1892c62cad8aab628ad89ab62ca98aaa628a98ca9630a58ba9634a18da76349d8da6634998e2563c918ea4638918fa363c8d8ea3640898fa263c899021666ec9d8bb07
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage62 (q : ℕ) (lo : 976353142 ≤ q) (hi : q < 980547446) :
    Reach weight (range 132) 7 q :=
  certificate 976353142 4194304 401 input62 (by decide +kernel) (by decide +kernel) q lo hi

private def input63 : ℕ := 0xe78fb41224d52f12465d91934e48ca1704893af2040db18118d4c4096a6104b530239a18118d0c00c686085b430641998b18ccc50c66600ab230a4d918922c8c2916461c83230c41918c1cc8c2176260cbb13085989812cc4c0986061cab030e51818924c0c29a5e608d2f30865798232bcc4985e61cc2f3204579833cb8c09e5c600f2e30e75718a38b8c51b5c634c2e3205d71932cb8c9955c648aae3027d69833cb4c41d5a62ce2d30e71698c36b4c49b5a654b2d3285969922cb4ca155a64ca2d30c7d61853eb0c11f58614f2c30279618b3ab0c51d58638dac3166d618d34b0c8995864cc2c32461619130b0cb1758650bac32855618140acc02056624fab3107d59873eacc49e56638eab31a75598c3aacc79c56650cab32265599730acca9856650c2b32661598242a8c2a054630faa3167d518a3ea8c71e54634f2a32275518f3aa8c99c54648e2a32271519038a8ca1a54658caa32865519730a8c1a1526010a930a81498440a4c1a05260902931c7d498c3ea4c59f52634f293187949923aa4c89d5264ce2932471499138a4ca1b5264cda93246d499734a4ca1a5265cca932c65498344a0c1225060512830089418942a0c4215061d0a830c85418442a0c5a05062902831281418840a0c3a050640fa831e7d41923ca0c81e5063cf2832a7541943aa0c99d5065ce2832c71419538a0ca1c5065cda832c6d419536a0ca1b50660d283068d3982469cc0a34e6011a730e893986449cc2a24e60d127304893981449cc5a14e6290a731285398e409cc6a04e6310273148139933e9cca1e4e658ea732a753998389ccb9c4e660da7332693998349cc2a54c6112a63069531824a98c0a54c6112263049131894698c4234c6191a631889318b4498c5224c62512632085318e4298c6a14c6490263228131904098c7a04c65cfa632c7d31953e98ca1f4c65cf2632c7931953c98cc9d4c660ea63347131993898cd1b4c664da63129129884894c6234a6291a53128d298e4494c6a24a6311253248529904294c7a14a6510253268129924094c8a04a660fa533079299b3a94cc9d4a66ce2531a8d218c4690c5a3486291a431e89218e4490c6224864d0a43228521954090ca2048664fa43307d21993c90ce1d4866cea433475219b3890c9224664512332089198f448ccb21466550a3328851993428ccba04665902332a81199a3e8ccc9f4666cf233347919993c8cce1d4666cea332e8511964288caa1446510a23308111974088ce1f4466cfa23347d119c3c88cd9e4466902133281099d3e84ce9e42678fa0310d903b640cd902b6408d901b6404d900b6400d9083541ed5073541ad50635416d50535424d108b4420d107b441cd106b4418d105b442acd0a33426cd0933422cd083341ecd0bb242cc90ab2428c909b2432c50c3142ec50b3142ac50a31434c10cb0430c10bb042cc10ab043abd0e2f436bd0d2f432bd0fae43cb90eae43eb50f2d440b10fac43cb110ab440ad112a442a9102a444a510a9440a511a8444a112a74489d11a74449d12a6448991b28562c118b0362c098b0162c018b0760c19830560c11830360c09830f5ec397b0d5ec317b0b5ec4573105cc3d730e5cc35730c5cc496b115ac416b0f5ac51631358c49631656c555b1456c4d5b1754c59531554c51531952c614b1a50c6d3b1a4ec6d331a4cc752b1c4ac79231d48c71231f46c791b1d46c81131f44c79132042ccdd93b17
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage63 (q : ℕ) (lo : 980547446 ≤ q) (hi : q < 984741750) :
    Reach weight (range 132) 7 q :=
  certificate 980547446 4194304 436 input63 (by decide +kernel) (by decide +kernel) q lo hi

private def input64 : ℕ := 0xa1e46b8449956b44aa152a84e9f4ca84da44aa046117e454fb924085a9184ed08f27624852b120635a98320ccc1106660483330e3d998a18ccc40c66600b3230c4d918922c8c3906462c7b23005d89842ac4c294626248b131a3d898b1ec4c31760620b3030c5981852cc0c21560620a303164d818c22c0c610606347b03046d798734bcc21a5e608d2f30269798832bcc2995e630baf3185579813eb8c01f5c60cf2e30479718a38b8c51b5c620dae31c69718e30b8c9975c648bae3285971922cb8c9955c610fad3107569873ab4c31d5a62ce2d31271699032b4ca965a64cb2d3285569932ab4c39f58618fac30a7d61833eb0c11f58604fac30879618c3ab0c71b58640d2c31e69619132b0c8195863ccac32661619130b0ca965860502b30c7d598b3cacc61d56644d2b32a65599432acc9995665cc2b30885518242a8c0a1546010aa30e81518640a8c1a05460902a3167d518e3ca8c69e54630f2a32475518f3aa8c99c54648e2a3286d519336a8cb9a54654d2a32869519432a8c2a1526110a930685498242a4c0a1526010a931281498740a4c320526110293187d498f3ca4c71e52634f293267549923aa4c89d52648e2932c6d499436a4cb1a5265cca932c65498444a0c1a25060912830289418942a0c3a1506190a830a85418442a0c5a05062902831281418840a0c91e50644f2832079418f3ca0cb1c50654e2832e6d419636a0ca9b50660d28330654180489cc1a34e6091a73028d3988449cc2a24e61112730689398c429cc5a14e6250a731c81398c409cc5a04e650fa73267d39923e9cc99e4e648f2732e7539953a9ccc1c4e664da73326939864a98c2a54c60d2a63049531814a98c3a44c61922630a9131844898c0a44c62d1a63148d31884698c3a34c6191a631889318b4498c5224c6390a631a8531934098c8a04c63d02632e7d31963e98ca9f4c660f2632e7931963c98cd1d4c664ea633075319b3898cc9c4c6252253109129874894c6234a62d1a531e89298e4494c6a24a6311253268529914294c7a14a6550253288129934094c9204a660fa53327929983c94cd9d4a66ce2531a8d218c4690c5a34864112431e89218e4490c6a24864d0a43248521964090caa0486510243327d21983e90cd1e48664f2433875219a3a90cd9c48649123322891990448cc7a2466590a3328851993428ccba0466510233347d19993e8ccd9e46668f2333279199c3a8ccba1446590a232a8511984088ce1f4466cfa233a79119c3c88cd9e4466902133281099d3e84ce9e42678fa0312d9043640ed9033640ad90236406d90136402d90036422d5083541ed5073541ad50635416d50535424d108b4420d107b441cd106b4418d10b3342acd0a33426cd0933422cd083341ecd0c3242ec90b3242ac90a32426c90cb1430c50bb142cc50ab1434c10cb0430c10bb043abd0e2f436bd0d2f43eb90f2e43eb50f2d440b10fac43cb110ab440ad112a442a9102a444a510a9446a1112844a9d12274469d112744a99122646ca01930562c118b0362c098b0162c018b0860c1d830660c15830460c0d83105ec3d7b0e5ec357b0c5ec2d7b115cc41730f5cc39730d5cc496b115ac416b1558c51631358c49631656c555b1456c5d531654c55531952c614b1b50c69431b4ec693b1b4cc752b1c4ac7d231e48c75231f46c791b1d46c81131f44c79132042ccdd93b17
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage64 (q : ℕ) (lo : 984741750 ≤ q) (hi : q < 988936054) :
    Reach weight (range 132) 7 q :=
  certificate 984741750 4194304 429 input64 (by decide +kernel) (by decide +kernel) q lo hi

private def input65 : ℕ := 0x4b2c5c240ca95c21cf285c2451285625d0a55622d2a85425943323a91991b54bc838a6a6086b43004d998220ccc40e6662863330c4d918526c8c1936460cb3130e55898728c4c6126262493131245898a20c4c39660624ab030c55818728c0c61360600e2f3086d798734bcc4995e620caf30c65798b2ebcc5175e6449af3204d799124bcc8125e604fae3087971823cb8c09e5c630dae3166d718d32b8c9975c64caae3087d69833eb4c11f5a618f2d30679698d36b4c61b5a628dad31a65699130b4c7985a654bad32a5969883eb0c31f58614fac31279618c3ab0c69c58638dac32069619032b0c79958650c2c30881598040acc51f56620fab30e7d598c3cacc89c56640e2b3246d599036acc91a56654cab32e61599530acca185660d0aa30e81518440a8c69f54630faa3167d518e3ca8c99c54644e2a32a6d519236a8cb9a54654d2a32e65519632a8c022526190a930885498342a4c121526050a930085498840a4c3a052638fa931a7d498c3ea4c79e52638f2931a7949933aa4c91d52644ea932c6d499536a4cb9952658ca93008d418044a0c4a1506210a830e85418642a0c2a15063102831681418a40a0c4a0506210283247d41923ca0c89e50640f283287541933aa0cb9c50658e2832a71419736a0ca9b50660d28300913985469cc2234e60d1a73048d3981469cc4224e61d12730c893985449cc6214e6390273188139933e9cc91f4e654f2732e753998389ccc9a4e61d2a630c9531854a98c2254c6052a630c9131854898c2244c6291a63108d318c4498c5224c6450a632085318f4298c7214c6350a63268131924098c8a04c64102632c7d31983c98cb9e4c668ea633671318b4894c4a44a62122530e91298a4694c7a24a63912531a8929934294c9214a6450a532c8129954094ca204a64d0253327d29983e94cc9e4a660f2533875299b3a94cd1d4a66ce2531c8d218d4690c6234862d1a432089218f4490c722486351243288521934290c921486450a432e8121964090caa04865102432681219a3e90cc9f48660fa43347921993c90cc1e48670ea4336752193448cc8a24664112331e891997428ccb21466550a3328851997408ccb20466550233367d199a3e8ccc9f46670f2333679199a3c8ccba1446590a232a8511984088ce9f44670fa23367d119d3c88ce1e4466cf2233681099a4084cca042678fa133a7d099e3e80c337412d9043640ed9033640ad90236406d90136402d90036422d5083541ed5073541ad50635416d509b4424d108b4420d107b441cd106b4418d10bb342ccd0ab3428cd09b3424cd08b3420cd07b3430c90bb242cc90ab2428c909b2434c50cb1430c50bb142cc50ab1434c10cb0430c10bb043abd0e2f436bd0d2f43eb90f2e43eb50f2d440b10fac442ad102b444a910aa440a911a9444a510a9448a111a8444a112a74489d11a744a991b28164c01930662c158b0462c0d8b0262c058b0062c21830760c19830560c1183105ec3d7b0e5ec357b0c5ec4573105cc3d730e5cc3573135ac496b115ac55631458c4d631756c595b1556c515b1754c59531554c654b1852c6d431a50c6d3b1a4ec71331b4cc752b1c4ac7d231e48c75231f46c791b1d46c81131f44c79132042ccdd93b17
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage65 (q : ℕ) (lo : 988936054 ≤ q) (hi : q < 993130358) :
    Reach weight (range 132) 7 q :=
  certificate 988936054 4194304 414 input65 (by decide +kernel) (by decide +kernel) q lo hi

private def input66 : ℕ := 0x4d0a45c2390a9582410295824d225582611a65426113823689b11f4ec4820d6a60c6b530435a9821ed0c38c6860c63431025a18712d0c1136662c63330a55918526c8c612626348b131645898d20c4c68e62600cb03046181852cc0c39560628a3031849818f20c0c68f60610e2f30471798834bcc31a5e60cd2f31265798832bcc5185e638aaf3204d79843eb8c19f5c600fae3067971813cb8c29d5c630e2e3146d718e34b8c6995c648c2e31e6171942eb8ca165c650aae30a7d69833eb4c11f5a618f2d31675698a38b4c61b5a63cd2d31e65699330b4c8985a640c2d31e6169952eb4ca155a620fac30c7d61853eb0c29e58628eac31a71618f36b0c91a58644d2c32069619530b0cb1758650bac30481598140acc02056630fab3167d59903aacc79d56634eab32071599236acc81b56650d2b32669599632acca9956654c2b32861598442a8c1a1546050aa31081518740a8c32054638faa31a7d518c3ea8c79e54638f2a32675518f3aa8ca1c5464ce2a32471519536a8c99b54654d2a32869519732a8cb195460112930e85498642a4c1a1526090a931081498740a4c32052634fa932079498f3ca4c71e52634f293267549923aa4c89d52658e2932a71499338a4cb9b52650da932c69499832a4c0a35061512830889418344a0c1225060512830089418b42a0c4a15061d0a831881418a40a0c4a050644fa83267941923ca0c81e5063cf2832c7541953aa0ca1d5065ce2832a71419836a0cb9b50664d2833069419832a0c0254e609227302913986469cc2a34e6111a73068d3982469cc0a34e625127310893987449cc3224e61512731a85398c429cc5a14e6290a731a8139953e9cca1f4e64cfa732c7939953c9cca1e4e64cf2732e753999389ccc1c4e668da73326d3998369ccc9a4e6212a630e9531864a98c2a54c6112a63069531894898c4244c61d22630c91318b4698c5234c6251a631c89318d4498c6224c62d1263248531914298c8214c63d0a631c8531934098c9204c6450263307d31983c98cb9e4c668ea633275319b3898cd1c4c62d2253129129884894c7234a6351a53188d298b4694c7a24a63912531a8929934294c9214a6450a532c8129954094ca204a64d0253347d29993e94cd1e4a664f2533079299c3a94cd9d4a66ce2531c8d218d4690c6234864512432089218f4490c722486510a43268521924290cba04865902432881219a3e90cc9f48660fa43347921993c90ce1d4866cea4326891992448cc8a24665d0a332c851995428cca214666102332e81199b3e8ccd1f46670f233347919984288cba14466502233081119d3e88ce1f4466cfa233a79119c3c88cd9e4467102133681099a4084cf1f42678fa030cdd0536412d9043640ed9033640ad90236406d90136402d90036424d508b5420d507b541cd506b5418d509b4424d108b4420d107b441cd106b442ecd0b3342acd0a33426cd0933422cd0833430c90bb242cc90ab2428c90d31432c50c3142ec50b31434c10cb0430c10eaf438bd0daf43eb90f2e43eb50f2d440b110ab440ad112a442a911a9444a510a944aa11228446a1112844c9d12a74489d11a744a991b28264c05930064c198b0562c118b0362c098b0162c21830760c19830560c1183115ec417b0f5ec397b0d5ec4573105cc3d730e5cc4d6b125ac59631558c51631358c5d5b1656c555b1754c59531554c654b1852c6d431a50c6d3b1a4ec71331b4cc752b1c4ac7d231e48c75231f46c791b2044c7d132042ccdd93b17
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage66 (q : ℕ) (lo : 993130358 ≤ q) (hi : q < 997324662) :
    Reach weight (range 132) 7 q :=
  certificate 993130358 4194304 442 input66 (by decide +kernel) (by decide +kernel) q lo hi

private def input67 : ℕ := 0x59d46cc4a154ac8442148c44d1e48b450a34aa048927e45903922c99b11e4ac88da9624993ad20215b18108d8c0106a62053530e25a9811ed0c00f6861473430e35a18818d0c50b6861c5b431029a18026ccc2106662c7333025d91842cc8c01664614a3230e45918c1ac8c098626249b131a3d898530c0c19860608c303105d81862ec0c4966062c9b031849818438bcc11c5e614d2f3126179902cbcc8155e644a2f32051798f28bcc7935e610fae30c7971853cb8c19e5c604f2e31471718938b8c59b5c644cae3226171952eb8c9975c654b2e30a7d69843eb4c11f5a630ead31671698d36b4c61b5a644d2d32069699232b4c8995a64cc2d32c5d69952eb4ca165a61cfac30c7d61853eb0c51e58624f2c30c79618e3ab0c59d58628eac31e71618e38b0c61c58638dac32269619034b0c79a58658c2c32a61619330b0c0215661102b30681598240acc0a05660102b3167d598c3cacc81d5663ceab31c75598f38acc99b56654d2b32869599334accb9956650cab32a61598642a8c2215460d0aa30285518840a8c32054638faa31a7d51903ca8c79e54638f2a31a7951933aa8c89d54654e2a32871519536a8c99b54658d2a33065519732a8c1225260112930e85498642a4c221526090a931481498940a4c4205261d02930c8149903ea4c79f52638fa931a7d49913ca4c81e5263cf2931c79498d3ca4c99d52648ea932275499638a4ca9c5264ce2932e6d499636a4ca9b52660d2932e69499634a4c1a3506051a83008d418644a0c2225060912831285418842a0c3a15063502831881418a40a0c99f50648fa83247941913ca0cb9d50658ea832a7541943aa0cc1b5065cda83049539814a9cc2244e60d227304913981489cc0244e61d1a730c8d3985469cc2234e60d1a73048d3981469cc5224e625127310893987449cc3224e61512731c85398d429cc5a14e64102731c81398d409ccb1f4e654fa73287d39933e9ccb9e4e658f273287939933c9ccc1d4e65cea7332713998389ccd1b4e664da73326939894a98c4254c6192a630a9531844a98c4a44c62122630e9131854898c6234c62d1a63148d31894698c7224c6351263188931924298c8a14c6410a631e8531944098c9a04c6490263228131983e98cc1e4c66cea63347531993a98cd9c4c668e2631891298b4894c4a44a6391a531a8d29914494c8224a63d12531c89298d4494ca214a64d0a53248529974094caa04a6510253347d29993e94cc1f4a668f2533279299c3a94cd9d4a6351a43188d21924490c8a24864112431e8921934290c9214865d02432c8121954090ca2048668fa43327d219a3c90cc9e48670ea4336752193448cc8a24665d0a332c851995428cca214666102332e81199c3e8ccd9f46668fa333879199b3c8ccc214465d0a23348111994088cc2044674fa23387d119b3e88ce9e44670f2233881099b4084cd2042678fa133c7d01876e819ba056e811ba036e809ba016e801ba0b6c829b2096c821b2076c819b2056c811b2036c809b2016c801b2126a845aa106a83daa0e6a835aa0c6a84da21268845a2106883da20e68835a217668599a15668519a13668499a1166861921764859921564851921a628658a186285d8a1b60869821960861821d5e8717a1b5e87d721e5c8816a1f5a8796a21588816221568815a235488952215488d4a22528854a255089142235088942264e8953a244e88d3a3756ca09930164c01930662c158b0462c0d8b0262c058b0a60c25830860c1d830660c1583115ec417b0f5ec397b0d5ec4573105cc3d730e5cc516b135ac496b1658c55631458c4d631756c595b1556c5d531654c55531952c614b1b50c69431b4ec693b1c4cc6d331d4ac712b1f48c79231d48c811b1f46c791b2044ccdd93b17
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage67 (q : ℕ) (lo : 997324662 ≤ q) (hi : q < 1001518966) :
    Reach weight (range 132) 7 q :=
  certificate 997324662 4194304 475 input67 (by decide +kernel) (by decide +kernel) q lo hi

private def input68 : ℕ := 0x61ead908c24a9888d38a1789c469d489f4a99388c3eec8b19744692b5242a9690008dcc1066c60823630045a98222d0c10f686047b430c39a18128ccc3126661093330845998520ccc30f6662c73331635998a1accc58c66600c323104d918626c8c2936462493231845918b22c8c491646306b230c5d89862cc4c3156263893131849898d1ec4c1186061cb3030e55818b28c0c713606309b030275798138bcc5995e628caf31265798a30bcc8955e63caaf31a55799228bcc8945e640a2f3204d79823cb8c59d5c628eae31275718c38b8c69b5c62cdae32069718f32b8c9985c640c2e32a5d71942eb8ca965c618fad3067d69823eb4c41e5a610f2d31875698b3ab4c71c5a634e2d3186d699134b4c79a5a634d2d32661699130b4cb175a654bad32a59698040b0c51f58624fac3107d61873eb0c31f5862cf2c30e79618c3ab0c59d5863ce2c32669619034b0c99958644cac32c61619430b0cb17586090ab30285598042acc3205660902b30281598040acc61f5662cfab31879598a3cacc89d56640eab32671599238acc81c56648dab32c69599732accb1956654cab32865599630acc0225461d0aa30a85518442a8c1a154638faa31a7d51913ca8c71e54634f2a3267551923aa8c89d54658e2a32a71519438a8c99c5465cdaa32c6d519734a8cb1a5460d12930489498144a4c022526210a930e85498642a4c2a1526110a931681498740a4c89f5263cfa931c7d49923ca4c89e52640f2931e7949953aa4ca1d5264cea932475499738a4cb1c52654e2932e6d499636a4ca9b52650da933069498446a0c1a3506091a83008d418744a0c3225061112831685418942a0c4215061d0a831a81418c40a0c5205064cfa83247d41913ea0ca1e5064cf283247941913ca0cb9d50654ea832e71419836a0cc1a5060d2a73049539804a9cc2244e60d227304913981489cc0244e6211a730e8d3985469cc2234e60d1a73048d398b449cc5224e62512731089398c429cc5a14e64102731e81398e409cc6a04e658fa732a7d39943e9cc99f4e65cf2732c7939953c9cca1e4e660ea7332713998389ccd1b4e6252a630e9531864a98c2a54c6112a63149131894898c4244c61d22630c91318c4698c5234c6251a631c89318d4498c6224c6490a63228531904298ca204c64d0263248131983e98cc9e4c660f2633675319a3a98cd9c4c63122531691298a4894c7a34a6391a531a8d298c4694c9224a64512532089298f4494c7224a6550a53288529934294c9214a65d02532c8129944094cd1f4a668f2533279299b3a94c8234863d1a431a8d21924490c8a24864112431e8921964290caa1486510a43268521974090cb204865502432881219a3e90cc9f4866cf2433479219c3a90ca224664d123324891991448ccba1466590a332a851998408cce1f4666cfa333879199b3c8ccc21446690223328111984088ce9f44670fa233a79119c3c88ce204266d02133c7d099e3e80c43740edd033740add0237406dd0137402dd0037416d90536412d9043640ed9033640ad90236406d90136402d909b5424d508b5420d507b541cd506b5418d50a34426d10934422d1083441ed1073441ad10bb342ccd0ab3428cd09b3424cd08b3432c90c3242ec90b3242ac90d31432c50c31436c10d30432c10c3043cbd0eaf438bd0daf43eb90f2e440b50fad442b1102c444ad10ab440ad11aa444a910aa446a5112944aa11228446a1112844c9d12a74489d11a746ead941b2604c980b2600c983b160cc582b1608c581b1604c58530612c1843060ec18330622bd882f61ebd872f61abd892e622b9882e61eb9872e628b589ad624b58b2c62ab18a2c626b18bab62cad8aab62ea98b2a632a58c29636a18d286389d8da7638998f2563a958e25640918fa463c91902363e8d8f236408999bb27
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage68 (q : ℕ) (lo : 1001518966 ≤ q) (hi : q < 1005713270) :
    Reach weight (range 132) 7 q :=
  certificate 1001518966 4194304 481 input68 (by decide +kernel) (by decide +kernel) q lo hi

private def input69 : ℕ := 0x23ca970923ca5609b3e9d588b4ea5509740a5509848dc8ea16e42d4b623e89a90b56d08ba86842963220619b1840ad8c50b6a60c83430041a1831ed0c40e6862463430c31a18226ccc50f666247b330c3d998b1cccc60d6662c6333085d91862cc8c5936463483231c3d918d1cc8c09862618b3130e55898b28c4c3946263893131e41898d1ec4c2186061cbb030c5d81892cc0c514606349b031c49818538bcc19c5e618daf3086d798136bcc41a5e61cd2f3126579902ebcc7165e640aaf31c55799128bcc29f5c60cfae30e7971853cb8c21e5c60cf2e3027971893ab8c61c5c638dae31a6d719134b8c7995c644c2e32c5d71952eb8ca155c618fad3127969863cb4c21e5a630ead31675698d38b4c79b5a638dad32269699034b4c79a5a64ccad31e65699430b4cb175a654bad32a59698040b0c51f58620fac30c7d618b3cb0c49e5861cf2c31c75618c3ab0c81c5863ce2c31e6d619334b0c89a58650cac32665619232b0cb1858654c2c32861618042acc3a05661902b30881598140acc59f56628fab31a79598c3cacc59e56648eab32275598f3aacc91c56644e2b32c69599534acca1a5660912a30289518642a8c1a15462d02a31481518740a8c81f5463cfaa31a7d51913ca8c81e54638f2a3267551923aa8cb9c54658e2a32a71519438a8cc1a5465cd2a33065518444a4c1a25260912930289498044a4c4a1526210a930c85498542a4c5a0526250293247d49913ea4c81f5263cfa931c7d49923ca4c89e52640f2931e7949963aa4ca1d5264cea932e71499638a4ca9c5265cda932c6d499834a4c024506111a83068d418146a0c0235061d12830c89418544a0c222506310a831685418a42a0c4a15063902831a81418c40a0ca1f5064cfa83227d41943ca0c99e50648f2832e7541963aa0cc1c5065ce283326d419836a0cc9a506112a73069539824a9cc0a54e615227308913982489cc0a44e6012273108d3987469cc2a34e6111a7314893989449cc4224e6390a7322813990409cc7a04e63902731a8139973e9cca9f4e650fa732e7939963c9cca9e4e650f273327539983a9ccd1c4e664e2733071399a369ccc9b4e6292a63129531884a98c3254c6152a63129131874898c3244c6311a63168d318f4498c7224c6351263188931934298c9214c6450a63208531954098ca204c6490263327d31983e98cc9e4c660f2633875319b3a98cd1d4c66ce2631a91298c4894c5a44a6292253208d298f4694c7234a6351a53248929914494c7a24a6590a532a8529944294c9a14a65d02532c8129954094ca204a668fa533679299a3c94cc9e4a670ea53367529904690c7a3486351a43268921924490c8a24864112431e8921974290cb21486550a43288521974090cb20486550243367d219a3e90cc9f4866cf2433479219c3a90caa246651123326891992448ccba1466590a333081199c3e8ccd9f46674f2333879199b3c8ccca1446610a233481119d3e88ce9e4467102133681099e3e84c4b7410dd03b740cdd02b7408dd01b7404dd00b7400dd0636416d90536412d9043640ed9033640ad90236406d90136426d50935422d5083541ed5073541ad50a34426d10934422d1083441ed1073442ecd0b3342acd0a33426cd0933434c90cb2430c90bb242cc90ab2436c50d31432c50c31438c10db0434c10cb0430c10faf43cbd0eaf438bd0daf440b90fae43cb9102d442b1102c444ad10ab440ad11aa444a910aa446a5112944aa11228446a1112844c9d12a74489d1ba8364c09930164c01930862c1d8b0662c158b0462c0d8b0b60c29830960c21830760c1983115ec417b0f5ec397b125cc4573105cc3d73145ac4d6b125ac5d631658c55631458c5d5b1656c555b1754c59531952c6d431a50c713b1b4ec75331c4cc7d2b1e4ac752b2048c7d231e48c811b1f46c791b2044cd1d9bb27
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage69 (q : ℕ) (lo : 1005713270 ≤ q) (hi : q < 1009907574) :
    Reach weight (range 132) 7 q :=
  certificate 1005713270 4194304 485 input69 (by decide +kernel) (by decide +kernel) q lo hi

private def input70 : ℕ := 0x61934e4452144cc401950c84c9e3ec4439954c0491f4cb849a252ac491b7840033730621b1850cd8c10d6a6147b430251998126ccc491666148b33143d998c1accc09864618bb23065d918528c8c5136463083231a3d918c1ec8c01a6260ccb13125d898a2cc4c395626289b131849898c22c4c11a60620c303046181892ec0c514606349b032045818f22c0c19d5e608eaf30871798238bcc51a5e61cd2f3166179902ebcc8955e640aaf32651799128bcc9135e6449af3107971863cb8c29e5c60cf2e31875718b3ab8c71c5c634e2e31671718e36b8c69b5c630dae32465719132b8c7995c650bae3107d69873eb4c31f5a614fad3127969863cb4c51d5a634e2d3206d698f36b4c71b5a63cd2d32665699232b4c8995a640cad32a6169952eb4c1a05860102c3167d61893eb0c61e58624f2c31c75619038b0c71c58650d2c32865619430b0c2215660d0ab30485598042acc4205661d02b30c81598540acc22056638fab31a7d598c3eacc59f56634f2b3187959923aacc81d56644e2b32a6d599734acca9a56650d2b30689518244a8c0a2546250aa30c85518b40a8c4a05462102a3227d518f3ea8c71f54640f2a31e7951953aa8c99d54648eaa32e71519438a8cb9b54654daa3008d498444a4c1a25260912930089498642a4c2a15263102931481498940a4c91f52640fa93267949923ca4c89e52640f2931e7949963aa4c99d5265ce2932c71499538a4cb9b52658da933069499832a4c0255060922830291418546a0c223506091a83028d418046a0c4a25061512830889418c42a0c5a1506290a831c8141933ea0c91f50654f283287941933ca0c91e5065cea832c75419838a0cc9b50660da83326941804c9cc2254e60d2a73049539814a9cc0254e615227308913983489cc1244e605227300913989469cc4234e61d1a730c8d3985469cc6224e62d127314893988449cc7a14e6390a73248139963e9cca1f4e65cf2732c7939953c9ccc1d4e668e2733271399a369ccc9b4e62d2a63149531894a98c4254c61d2a630c95318b4898c3a44c6391a631a8d318c4698c7a24c6391263268531924298c8a14c65902632a8131944098c9a04c664fa63307d319a3c98cc9e4c660f2633875319b3a98cd1d4c66ce2631c91298d4894c8234a63d1a531c8d29934494c9224a64512532089298f4494cb214a6550a53288529974094cb204a6550253367d299a3e94cd9e4a668f2533279299c3a94c8a3486411a431e8d218e4690c6a34864d1243248921914490c8224865d0a432c8521954290ca214866102432e8121964090cd9f48668fa433879219b3c90cd1e48670ea432c891995448cca224664d123330851997428ccb214666502333081199d3e8cce1f46674f2333879199b3c8ccca1446610a23348111994088ce9f44674f2233a81099c4084cda042678fa1312dd043740edd033740add0237406dd0137402dd0037418d905b6414d904b6410d903b640cd902b6408d909b5424d508b5420d507b541cd506b542ad10a34426d10934422d1083441ed10bb342ccd0ab3428cd09b3434c90cb2430c90bb242cc90db1434c50cb1430c50e30436c10d30432c10c3043ebd0f2f43abd0e2f440b90fae442b5102d442b1102c444ad10ab440ad11aa444a91229446a5112944aa11228446a1132744a9d122746ea11930364c09930164c01930862c1d8b0662c158b0462c2d830a60c25830860c1d83115ec417b0f5ec397b125cc4573105cc3d73145ac4d6b125ac5d631658c55631756c595b1854c5d531c50c6d431c4ec6d3b1d4cc71331f4ac792b1d4ac81231f48c79232046c7d1b1e46c85132044cd1d9bb27
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage70 (q : ℕ) (lo : 1009907574 ≤ q) (hi : q < 1014101878) :
    Reach weight (range 132) 7 q :=
  certificate 1009907574 4194304 459 input70 (by decide +kernel) (by decide +kernel) q lo hi

private def input71 : ℕ := 0x163cbbc114455311347922e114953ad118993ac13c9532812c95c11f40dc8c296645153220639a98818d4c38f686186b431631a18226ccc2926661c8b331835998a1accc19864614bb230859918928c8c3946462c9b231c45918132c4c31862614c3130861898c2ac4c5956263893132045898234c0c39860618c3031455818b28c0c51460614eaf30275798238bcc09c5e618daf31669798834bcc39a5e638c2f3225d798e2ebcc9165e640b2f32655799128bcc8145e614f2e31875718e38b8c71b5c634dae3186d719234b8c9995c650c2e3246171952eb8ca175c60102d3107d69873eb4c31f5a628f2d31079698b3ab4c69c5a640dad31e6d699134b4c81a5a63cd2d32265699630b4ca185a654bad30085618440b0c12058630fac3167d618b3cb0c51e58640eac32071618f38b0c99b58648dac3206d619434b0c99a58658cac32665619530b0c1a1566050ab31081598640acc22056638fab32475598f3aacc99c56648e2b32c6d599734accb1a56658cab30889518244a8c0a25460112a31285518542a8c6205462d02a31281518840a8c3a054644faa3207d518f3ea8c91e54640f2a31e7951953aa8ca1d5464ceaa32e71519638a8ca9c54658daa32a6d519834a8cc195461512930889498344a4c1225260512930089498a42a4c4a15263102931681498a40a4c91f52644fa93207d498f3ea4c91e52644f293207949963aa4ca1d5265ce2932c71499538a4cc1b5265cda930095418348a0c1245060522830091418646a0c2a3506111a83068d418246a0c0235062512831089418744a0c5a1506290a831a8141943ea0c99f50658f2832a7941943ca0c99e5065cea833271419838a0cd1b50660da83326941814c9cc0264e6152a73089539814a9cc0254e61d22730a913984489cc1a44e609227302913989469cc4234e61d1a730a8d398b449cc5224e62512732085398f429cc7214e6350a73228139973e9ccb1f4e654fa73287d39973c9ccb1e4e654f273347539993a9ccc1d4e668e2733271399a369ccc9b4e62d2a63149531894a98c4254c61d2a631891318b4898c5244c62522631c8d318d4698c6234c62d1a632089318f4498c7224c6351263248531914298cba04c65902632a8131944098c9a04c668fa63347931993c98cc1e4c670ea633675318e4894c6a44a62d2253228d29904694c7a34a6391a531a8d29934494c9224a63d12532e8529954294cb204a6550253367d299a3e94cc9f4a670f2533679299a3c94ce1d4a6491a43228d21904690c7a34864d1243228921974290cb21486550a43288521984090cba048670fa43367d219a3e90ce1e4866cf2432e891996448ccaa24664d123330851997428ccd204666502333081199d3e8cce1f46674f2333879199a4288cca1446610a23368111994088ce9f44674f2233a81099c4084cda042678fa1314dd04b7410dd03b740cdd02b7408dd01b7404dd00b7400dd0636416d90536412d9043640ed9033640ad90a35426d50935422d5083541ed5073542cd10ab4428d109b4424d108b4420d107b4430cd0bb342ccd0ab3428cd09b3434c90cb2430c90bb2438c50db1434c50cb1430c50e30436c10d30432c10faf43cbd0eaf438bd102e442b5102d442b1102c444ad10ab448a911aa444a912a9448a511a9444a5132844aa11228446a1132744a9d122746ea15930464c0d930264c05930064c218b0762c198b0562c118b0c60c2d830a60c25830860c1d83125ec457b105ec3d7b0e5ec4973115cc4173155ac516b135ac5d631658c55631756c595b1954c61531754c694b1c50c6d431c4ec75331c4cc7d2b1e4ac752b2048c7d231e48c811b1f46c85132044cd1d9bb27
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage71 (q : ℕ) (lo : 1014101878 ≤ q) (hi : q < 1018296182) :
    Reach weight (range 132) 7 q :=
  certificate 1014101878 4194304 464 input71 (by decide +kernel) (by decide +kernel) q lo hi

private def input72 : ℕ := 0x103c9188884895809a3a957894469d60a0448d588f4ea1509a48dc86ab6642d73120815b98208dcc1066c60093530445a98424d0c1116861083430e3da1822eccc19666614ab330651998724ccc3126661493331441998820ccc60f6662c6b33046191892cc8c5946461ca3231c49918e22c8c7106460cd3130465898530c4c19862624b3131255898b28c4c712626408b131e45898d22c4c19960608cb030e61818d2ac0c51560634a3031651818e26c0c6936063893031e4181853abcc19d5e60ce2f3126d798836bcc5995e644baf3205d79902cbcc8945e610fae3127971873cb8c31e5c634eae31475718e38b8c69c5c630e2e31e6d719232b8c8995c640cae32c5d718140b4c0205a618fad31a75698c3ab4c81c5a63ce2d31c71698d38b4c81b5a638dad32269699730b4cb185a654c2d32861698042b0c1a05860102c3187d618b3eb0c59e58640eac31c75619138b0c79c5864cdac3226d619534b0ca1a5864cd2c32e65619632b0ca995865cc2c32c61618044acc2215660d0ab30485598042acc4205661d02b31c7d598d3eacc61f56640f2b3267559923aacc89d56640eab32871599238accb1b56654dab3266d599634acca9a5661112a30689518144a8c4a1546210aa30c85518b40a8c91f5463cfaa3267951923ca8c81e54658eaa3287551933aa8cb1c54660daa33269518046a4c3225261512930889498344a4c1225260112931285498742a4c620526290293267d49923ea4c89f5264cf293247949913ca4cb9d52658ea932e71499638a4cc9a526092a830095418448a0c1a45061d1a830c8d418546a0c223506091a831489418944a0c4225061d12830a89418d42a0c6215062d0a831485419040a0c7a05063902832a7d41943ea0c99f5065cf2832c7941953ca0ca1e5064cf283307541973aa0cc9c50660e283346d419936a0cc1b5060d3273049939814c9cc0264e6192a730a9539844a9cc1254e6052a7310913987489cc3244e615227308913983489cc1244e62d1a73148d3989469cc4234e61d1a730c8d398c449cc5a24e62912731a853993409cc8a04e64102731e8139973e9cca9f4e65cf2732c79399a3a9ccc9d4e660ea733671399a389ccc9c4e668da731895318b4a98c5254c6252a631095318c4898c5a44c62922631291318e4698c6a34c6311a63228931904498c7a24c6391263288531934298c9214c65d02632c8131954098ca204c668fa63307d319a3c98cc9e4c670ea633675318e4894c6a44a6451a53208d298f4694c7234a64d1253248929914494cba14a6590a532a8529944294cc204a65d02532c81299c3e94cd9f4a668fa533879299b3c94c923486451a43208d218f4690ca224864d1243248921914490cba1486590a432a8521984090cba048670fa43367d219a3e90ce1e4866cf2432e891996448ccaa246651123334811999408ccc2046674fa33387d199d3c8cce1e466690a233085119b4088cd2044678fa233a7d119d4084ce2042678fa1316dd0537412dd043740edd033740add0237406dd0137402dd06b6418d905b6414d904b6410d903b640cd902b642ad50a35426d50935422d5083541ed50bb442cd10ab4428d109b4424d108b4420d107b4430cd0bb342ccd0ab3428cd0d32432c90c32438c50db1434c50cb1430c50eb0438c10db0434c10cb043ebd0f2f43abd10ae440b910ad440b510ac440b111ab444ad10ab448a911aa444a912a9448a511a9444a5132844aa11228446a1132744a9d122746ea15930464c0d930264c05930064c298b0962c218b0762c198b0562c31830b60c29830960c21830760c497b115ec417b0f5ec4d73125cc4573155ac516b135ac5d631658c55631856c5d5b1954c61531754c694b1c50c6d431d4ec713b1d4cc71331f4ac792b1d4ac81231f48c811b2144cd1d9bb27
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage72 (q : ℕ) (lo : 1018296182 ≤ q) (hi : q < 1022490486) :
    Reach weight (range 132) 7 q :=
  certificate 1018296182 4194304 479 input72 (by decide +kernel) (by decide +kernel) q lo hi

private def input73 : ℕ := 0x3479e7423caa8642310a4642451a65c2511245c25cd295a23d2a65a25912856270eb922aa9910216d8c48d6a6146b53004da18024d0c190686187b431631a1832accc3936660cc323046191892ec8c71264608d3130065898730c4c41762630b3132045898038c0c11b60604db030469818732c0c31960608cb030265818930c0c41860618c3031859818e2ac0c6956063c8b03007979823abcc49c5e620e2f30871798636bcc51a5e62ccaf3265579922abcc9145e60102e3127971883cb8c39e5c634eae31e71718d38b8c89b5c640dae31c6d718d36b8c99a5c644d2e32c61718340b4c0a05a60102d3127d69873eb4c31f5a638ead31a75698c3ab4c89c5a640e2d31e71698d38b4c91b5a64cd2d32269699232b4cb985a650c2d30685618340b0c02058630fac3167d618c3cb0c59e58644eac32075618f3ab0c99c58640e2c3266d619236b0c89b5864cd2c32e65619432b0cb9858658c2c32a61618642acc221566090ab30285598940acc4205661d02b30c81598540acc71f56634fab3207959933aacc91d56644eab32e6d599636acca9a5665ccab3048d518344a8c0a2546250aa3188151923ea8c81f5463cfaa3267951923ca8c81e54654eaa32875519738a8cb1c54654e2a3306d519736a8cc1a54660caa3068d498146a4c3a25261512930889498344a4c1225262d0a931485498942a4c4215263902931a81498c40a4c5a05264cfa93247d49943ca4c99e52648f293227949973aa4cb1d52650ea933071499738a4cc1b52664d293049541814aa0c0255061122830691418248a0c024506211a830e8d418646a0c2a3506111a831289418744a0c322506390a832081418f40a0c7205063502832e7d41963ea0ca1f50658f2832a7941943ca0cc1d50668da83326d41834c9cc1264e6053273009939864a9cc2a54e6112a73049539814a9cc4244e61d22730c913985489cc2244e62d1a73148d3989469cc4234e61d1a731a89398c449cc5a24e62912732285398f429cc9a04e649027322813990409ccc1f4e65cfa73307939973c9ccd1d4e664ea733671399a389ccc9c4e6312a631695318a4a98c4a54c63122631691318f4698c7234c6491263228931904498c7a24c6550a63268531974098caa04c6510263347d31993e98cd1e4c664f2633675318f4894c7244a6352253248d29904694c7a34a64d1253248929914494cba14a6550a53288529984094cba04a670fa53367d299a3e94ce1e4a66cf253268d21924690c8a3486411a431e8d21944490c9a24865d0a432c8521954290cc2048670fa43367d219d3c90ce1e4866cf2432e891996448ccaa246651123332851998428ccd204666502333a7d199c3e8cce9e466690a233285119b4088cd2044678fa233a81099c4084c338416dd0537412dd043740edd033740add0237406dd0137402dd073641ad90636416d90536412d9043640ed9033642cd50ab5428d509b5424d508b5420d507b542ed10b3442ad10a34426d10934422d10c3342ecd0b3342acd0a33436c90d32432c90c32438c50db1434c50cb143ac10e30436c10d30432c10faf43cbd0eaf442b9102e442b5102d444b110ac440b111ab444ad10ab44aa9122a446a9112a44aa51229446a5112944ca112a8448a111a844c9d12a746ea19930564c11930364c09930164c01930a62c258b0862c1d8b0662c35830c60c2d830a60c25830860c497b115ec417b135cc4973165ac556b145ac4d6b1758c59631558c655b1856c5d5b1954c61531a52c71431d4ec713b1e4cc75331c4cc7d2b1e4ac81231f48c811b2144cd1d9bb27
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage73 (q : ℕ) (lo : 1022490486 ≤ q) (hi : q < 1026684790) :
    Reach weight (range 132) 7 q :=
  certificate 1022490486 4194304 452 input73 (by decide +kernel) (by decide +kernel) q lo hi

private def input74 : ℕ := 0x51ead908734a190824895888e26b5788c38a970973e99708148a960a04a99409342e88da86645d5b120009c1800cdcc00b6c6085363081db18720d4c2106a6286b531035a98624d0c38f6862473431631a1842accc5116662c7b33143d998032c8c396646349b23164d918036c4c21962604cb130a61898430c4c61762628bb131859898b2cc4c595626408b13026d818634c0c29960620c3031c59818c2cc0c79260600f2f30e7579853abcc19d5e608eaf31271798838bcc49b5e620daf31869798a34bcc7985e634c2f3265d79912ebcc9965e64ca2f30c7d718b3cb8c51e5c638eae31a75719038b8c71c5c634e2e32269719432b8c9995c648cae32c5d718040b4c59f5a628fad3107d69893cb4c81d5a638ead32271698f38b4c91b5a650d2d32a65699332b4ca985a60d0ac30485618142b0c3205861102c30681618240b0c61f5862cfac3147d618c3cb0c59e58648eac32275618f3ab0c99c58644e2c3266d619534b0ca1a58658cac32865618842acc321566110ab31081598740acc3205663cfab31a7d59903cacc71e56650eab3267559923aacc89d56658e2b32e6d599636acca9b56650dab33069599734acc1a3546091aa3028d518544a8c0a2546250aa30e85518b40a8c91f54640faa3267951963aa8ca9d54650eaa3306d519736a8cc1a546012293088d498046a4c3a25261912930a89498444a4c1a25260912931885498b42a4c720526310293247d49913ea4ca1e5264cf293247949963aa4ca9d52660e293326d499836a4c2255060d2a83049541804aa0c2245060d22830491418148a0c024506251a83108d418646a0c2a3506111a831689418944a0c4225061d12831c85418d42a0c6215064502832081418e40a0cb9f50658fa832e7941963ca0ca9e50650f2833075419a38a0cc9c50668da83326d41844c9cc1a64e6093273029939804c9cc4254e6152a73089539834a9cc4a44e62122730e913986489cc2a44e6112273168d398a469cc4a34e6211a730e8d398e449cc6a24e631127316893992429cc8a14e6410a731e853993409cc9204e6450273307d39973e9ccc1e4e65cf273347539993a9ccd9c4e668e2731895318b4a98c5254c63922631a91318c4898c5a44c6411a631e8d318e4698c9224c64512632089318f4498cb214c6550a63288531934298cba04c65902632a8131944098cd1f4c664fa633679319a3c98cc9e4c670ea63367531904894c7a44a63922531a9129924694c8a34a6411a531e8d29944494c9a24a64912532e8529964294caa14a6610253387d299b3e94ce9e4a670f253367929934690c923486451a43208d21954490ca224864d1243308521974290cb214866502433081219d3e90ce1f4866cfa433a79219c3c90cd9e4865d12332c891995448cca22466650a333085199a408ccca046674fa333a79199a4288cca14467102233681119a4088cf1f4467502130ee1033840ae10238406e10138402e10038418dd05b7414dd04b7410dd03b740cdd02b7408dd01b741cd906b6418d905b6414d904b6410d903b642ed50b3542ad50a35426d50935422d5083541ed50bb442cd10ab4428d109b4424d108b4432cd0c3342ecd0b3342acd0a33436c90d32432c90c3243ac50e31436c50d31432c50eb0438c10db0434c10cb043ebd0f2f43abd10ae440b910ad440b5112c442b1102c446ad112b442ad12aa448a911aa444a912a9448a511a9444a5132844aa1122844c9d12a7470a019b0664c15930464c0d930264c05930b62c298b0962c218b0762c198b0d60c31830b60c29830960c4d7b125ec457b145cc4d73125cc596b155ac516b135ac5d631658c655b1856c5d5b1954c61531a52c75431c50c753b1c4ec79331d4cc812b1f4ac792b2048c811b2144cd1d9bb27
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage74 (q : ℕ) (lo : 1026684790 ≤ q) (hi : q < 1030879094) :
    Reach weight (range 132) 7 q :=
  certificate 1026684790 4194304 475 input74 (by decide +kernel) (by decide +kernel) q lo hi

private def input75 : ℕ := 0x240f3c120993ac13a793ac1268552b136814ab12a79d11a36e88e23704691b824089b11e56bc8001706102b730015b98024d4c20f6a6246b531631a98a18d4c1946861893430849a18820d0c50f6862c6b431631a1832eccc3166661cab331051998924ccc690666307b330c61918430c8c41764620b3230e59918b2ac8c51564630a3231651918e24c8c7116463c83231a41918136c4c01a62610cb130665898830c4c2986263c9b132249898436c0c39a60614d3030469818432c0c51860624c3031c5d818e2cc0c695606489b032049818f24c0c11f5e604faf3047979813cbcc01e5e620eaf30c7579853abcc51c5e624e2f30e71798a36bcc49b5e630d2f31c65799030bcc6985e64cb2f3245979942abcc1205c628fae3127d71883eb8c59e5c630eae31e71719236b8c81b5c63cdae32269719332b8c0215a61102d30281698040b4c61f5a62cfad32075698f3ab4c89c5a640e2d31e71699336b4c79b5a650d2d32a65699630b4ca985a650c2d30885618342b0c121586010ac30881618e3eb0c69f58630fac31c7961923ab0c89d5864ce2c32471619138b0ca9b58648dac32e65619532b0cb985860d12b30489598942acc421566190ab30885598a40acc4a05662102b30e8159913eacc81f5663cfab31a7d59903cacca9d56650eab32675599738accb1c56654e2b32e6d599834acc2235460d1aa3048d518146a8c0235461912a30a89518344a8c122546290aa31a81518c40a8c99f54648faa3227d51943ca8c99e54648f2a32e7551953aa8cc1c5465ce2a3306d519934a8cc1a546012a930091498546a4c123526051a93008d498944a4c4225261d12930c89498444a4c6215262d0a931285498e40a4c62052650fa93247d49953ca4ca1e5264cf2932c75499936a4cc1b52664d293009941854aa0c2255060d2a83049541804aa0c3245061522830891418348a0c1245060522830091418946a0c4235061d1a830c8d418546a0c5a25062512832085418f42a0c721506350a831885419140a0cb9f50658fa832a7d41973ca0cb1e50654f283327541983aa0cd1c50664e283346d419936a0c2264e6093273029939804c9cc4a54e6212a730a9539844a9cc4a44e62122730e913986489cc2a44e62d1a73148d3989469cc7224e63512731889398b449cc9214e6450a732085398f429cca204e64d027324813991409ccb9f4e660f273367539993a9ccd9c4e668e2731a95318c4a98c5a54c6292a631c91318d4898c6244c62d2263208d318f4698c7234c6351a63268931924498c8a24c64112632e8531964298caa14c6510a63268531974098cb204c6550263367d319a3e98cd9e4c668f263387531904894c7a44a63922531a9129934694c9234a6451a53208d29954494ca224a64d1253248929974294cb214a6550a53328129984094ce1f4a66cfa533a79299c3c94cd9e4a64d1a43248d21914690cb22486551243288921934490cc214865d0a43328121984090ce9f48670fa43367d219d3c90ce1e4865d12332c891995448ccd21466650a333085199b408ccd204666502333a7d199b4288cd214467102233681119e3e88cea042621c20770819c20570811c20370809c20170801c20c6e82dba0a6e825ba086e81dba066e815ba046e839b20d6c831b20b6c829b2096c821b2176a859aa156a851aa136a849aa116a841aa1768859a21568851a21368849a219668619a17668599a1566871921b64869921964861921d628718a1b628698a1962875821c6086d821a6087d7a1e5e88572205c8856a205a8896221588816223568895a25548915223548895225528914a235289942255089142264e8e1403360cc982b2608c981b2604c985b1614c584b1610c583b161ac18630616c18530612c189af624bd8a2e626b9892e62cb58aad628b58bac62cb18cab630ad8caa630a98da9634a58ea8638a18ea76389d8fa663c998ea6640958fa563c9590246428d9023642899a3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage75 (q : ℕ) (lo : 1030879094 ≤ q) (hi : q < 1035073398) :
    Reach weight (range 132) 7 q :=
  certificate 1030879094 4194304 493 input75 (by decide +kernel) (by decide +kernel) q lo hi

private def input76 : ℕ := 0x103881b8963275b08c32a190963aa1789732a1709c409d609c469d508a270088227448923423ca191040edcc0076e60433730c29b18412d8c2866c61483530451a18526d0c50f686207b431631a18928ccc4146662c9b33144d998826ccc4916663483330665918232c8c0996461cc3230c61918c28c8c514646349b231a49918e22c8c29a62608d3131859898e2ac4c6956263c9b131e45898038c0c29b6060cdb031069818434c0c19a60624cb031061818e2ec0c61760638b3031e51818d28c0c89260608faf3047979893abcc39d5e618eaf31671798838bcc39c5e618e2f3126d798836bcc59a5e630caf31e6179932ebcc9965e650aaf32455799328bcc0a05c60102e3167d718a3eb8c49f5c630f2e31679718e3ab8c69d5c640e2e31e71718e38b8c79b5c64cd2e32861718142b4c2205a60902d30081698c3eb4c61e5a640ead32271699038b4ca1a5a64cd2d32e65699432b4cb985a60d0ac30285618e3eb0c69f5862cfac31a7961923ab0c89d58640eac32871619338b0c91c58644e2c3286d619336b0cb9a58658d2c32869619732b0ca99586011ab30689598244acc0a2566250ab31085598642acc4a05661d02b3227d59903eacc79f56648f2b32c7559953aacca1d5665ce2b32c71599438accb9b56658dab33069599832acc024546111aa3048d518844a8c3a25461912a30a89518444a8c6215462d0aa31485518c40a8ca1f5464cfaa3247d51953ca8ca1e5464cf2a3247951963aa8ca9d54660e2a3326d519836a8cc9a546012a930491498148a4c024526191a93008d498944a4c4225261d12930c89498544a4c6a1526310a931485498f40a4c720526310293287d49933ea4c91f52658f293267949983aa4cb9d52664da93306d49804ca0c2a5506112a83069541824aa0c0a5506012a830c91418548a0c2245060d22830491418148a0c523506251a83108d418746a0c4a2506410a831c85418d42a0c9205064502831e8141973ea0ca1f5065cf2832c7941953ca0cc9d50660ea833471419938a0cd1b506153273089939834c9cc1264e6053273129539884a9cc3a54e6192a7314913989489cc4244e61d22730c91398c469cc5a34e6291a73128d398e449cc6a24e631127326853992429cc8a14e6410a731e853994409cc9a04e660fa73327939983c9ccd9d4e668ea733275399b389cc7254c6352a631895318b4a98c5254c63922631a91318c4898c8a34c6411a631c8d31934498c9224c64512632e8531964298caa14c6510a63308131974098cb204c66cfa63347d319c3c98cd9e4c668f263387531914894c8244a63d22531c9129934694c9234a6451a532c8929954494ca224a64d1253308529974294cb214a66502533081299d3e94ce1f4a66cfa533a79299c3c94cd9e4a6511a43268d21924690c8a34865d12432c8921954490ca22486610a432e85219a4090cca04866102433a7d219c3e90ce9e48670f24330891997448ccb22466690a3332851998428ccda04666902333281199e3e8cce9f4666d0a23348511994288cea04467102233681119e3e88cf2042621c20770819c20570811c20370809c20170801c20c6e82dba0a6e825ba086e81dba066e815ba106c83db20e6c835b20c6c82db20a6c825b2176a859aa156a851aa136a849aa116a85da21668855a2146884da212688699a19668619a17668599a1566871921b64869921964861921d628718a1b628698a1962875821c6086d821a6087d7a1e5e88572205c8856a205a88962215888d5a225689552245488d5226528954a245288d4a26508954224508993a38502cd8033610c983b260cc982b2608c981b2618c585b1614c584b1610c583b161cc186b0618c185b0614c184b0628bd89af624bd8a2e626b9892e62eb58b2d62ab58a2d630b18bac632ad8c2b632a98c2a636a58d2963aa18e2863a9d8e2763e998f2663a99902563e958f256429190246428d9023642899a3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage76 (q : ℕ) (lo : 1035073398 ≤ q) (hi : q < 1039267702) :
    Reach weight (range 132) 7 q :=
  certificate 1035073398 4194304 492 input76 (by decide +kernel) (by decide +kernel) q lo hi

private def input77 : ℕ := 0x2c711b212e713301125d6af11e8d4ad1148552c1388d22c11a3a090112dcc2086e6185b63064da98226d4c3126a6188b531241a98820d4c3906a608ab43084da18326d0c4126861893430e41a18330ccc21766614b3330c55998828ccc70f666347b33183d998234c8c09a64610cb230c61918a2ec8c497646349b231e41918336c4c29a62608d3131a5d898c2cc4c71562630ab13244d899124c4c792626408b130671818634c0c21a60630bb031e59818e2cc0c81560640a3031e51819226c0c8936063c9b03047d79843cbcc01e5e618eaf31671798938bcc41c5e630daf3166d798e32bcc8985e63cc2f3265d79942abcc9955e6010ae30281718040b8c51e5c624f2e31e75718e3ab8c69d5c648e2e3266d719236b8c81b5c63cdae32a69719334b8c91a5c65cc2e30485698042b4c2a05a61102d3187d698b3eb4c71e5a630f2d32275698f3ab4c71d5a64ce2d32071698f38b4c91b5a658d2d32e65699532b4c321586150ac30885618242b0c4a05861102c31c7d61903cb0c79e58638f2c31a7961923ab0c89d58640eac32a71619438b0c99c58658dac32a69619434b0cc19586011ab30689598144acc022566290ab31285598842acc3a15663102b31681598a40acc4a05662102b3247d59913eacc81f5663cfab3247959913cacc81e56658eab3287559933aaccb9c56658e2b32a71599438accc1a56660cab30095518148a8c2a3546111aa3048d518146a8c0235461d12a30c89518544a8c6215462d0aa31485518e40a8c62054650faa3267d51923ea8ca1e54660eaa32e7551963aa8cc1c54664daa3326951824aa4c0a5526012a930891498348a4c1245260522930e8d498546a4c2235260d1a93028d498a44a4c3a25261912930a89498e42a4c6a15262d0a932081498f40a4c7205263502932c7d49953ea4ca1f5265cf2932c7949953ca4ca1e5264cf293307549973aa4cc9c52660e293346d499936a4cc1b5260d3283049941814ca0c026506192a830a9541844aa0c1a5506092a831091418748a0c2a45061122830691418248a0c5a3506291a83128d418846a0c3a3506191a831489419042a0c7a1506390a831a85419340a0c9205064502832081418f40a0cb9f50658fa832a7d41983ca0cb9e50664ea833075419b38a0cd1c50664e283346d41874c9cc3264e6153273089939834c9cc1264e6252a73109539874a9cc3254e6152a731691398a489cc4a44e62122730e913986489cc6a34e6311a73168d398a469cc8224e63d12731c89398d449cc9a14e6490a7322853990429ccaa04e6510273268139993e9ccc1f4e660f2733875399a3a9ccd9c4e6392a631a95318c4a98c5a54c63d22631a9131924698c8a34c6411a63268931924498c8a24c65d0a632c8531954298ca214c66102632e81319c3e98cd9f4c668fa633879319b3c98c9244a64522532091298f4894ca234a64d1a53248d29914694cb224a6551253288929934494cc214a65d0a53348129994094cc204a674fa53387d299b3e94ce9e4a670f253288d21934690c9234865d12432c8921954490ca22486610a43348121994090cc2048674fa43387d219d3c90cc224665d123334851999428cce204666d02333481199e3e8cce214466d0a233485119d4088ce204466d02233c7d119f4084cf2042625c2087081dc20670815c2047080dc20270805c20070839ba0d6e831ba0b6e829ba096e821ba076e819ba056e841b20f6c839b20d6c831b20b6c829b2096c85daa166a855aa146a84daa126a845aa186885da21668855a2146884da21a668659a186685d9a1c6486d921a64865921d628718a1b628698a1d60871821b6087d7a1e5e88572205c8896a215a8816a225888562245688d5a22568995225548915223548994a25528914a235289942255089142264e8e14133602cd8033610c983b260cc982b2608c98631616c58531612c5843160ec587b061cc186b0618c185b0628bd89af624bd8a2e626b9892e62eb58b2d62ab58cac630b18bac632ad8c2b632a98c2a636a58d2963aa18e2863c9d8ea76389d8fa663c998ea6640958fa563c9590a46409190a3642899a3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage77 (q : ℕ) (lo : 1039267702 ≤ q) (hi : q < 1043462006) :
    Reach weight (range 132) 7 q :=
  certificate 1039267702 4194304 516 input77 (by decide +kernel) (by decide +kernel) q lo hi

private def input78 : ℕ := 0x19349188834ea9589344a9589c46dc89ab684694b42449599175cbc8d2d5c40013830825b9840edcc1866e60c63630231b18512d8c1156a600ab530251a98724d4c3126a6108b531441a98a1ed4c38f6a6306b53045da1812ad0c015686189b43084da18b20d0c58f6863473431839a18c1ad0c01866624b333085999852accc3146662c9b331a49998c22ccc690666387b33183d998234c8c09a64614cb230465918132c8c4186462cbb231859918d28c8c19c62604db13006d898734c4c29a6262cc3131c5d899028c4c9136264493130275818438c0c31b6060cdb031269818534c0c6186063cbb032255818f2ac0c71460608faf3027d798a3abcc39d5e618eaf31871798b38bcc51c5e624e2f31e69798d34bcc61a5e640caf31e65798e32bcc6995e644c2f32a5d79942abcc9955e6050ae30681718040b8c49f5c62cf2e3147971913ab8c79d5c638eae31a75719038b8c99b5c648dae3226d719036b8cb1a5c65ccae32c65719532b8cb985c6110ad30685698740b4c3205a61102d30481698d3eb4c71e5a640ead32671699138b4c81c5a64cdad32c69699434b4cb995a650cad32e61698044b0c2215861902c31a7d61903cb0c79e58638f2c3267561923ab0c89d58658e2c32a71619438b0c99c58650dac32c69619534b0c2a25661112b31485598842acc3a1566190ab31881598b40acc4a05664cfab3247d59913eacc81f5663cfab3267959923cacc89e56640f2b31e7959973aacca9d56650eab32c71599538accc1b5665cdab33065598348a8c1245460522a30091518646a8c2a3546111aa3068d518246a8c0a35462512a31089518744a8c3225461512a31685519040a8c72054654faa3287d51933ea8cb1e54650f2a3267951983aa8cc9c54660e2a3346d519936a8cc1b54664d2a3069549824aa4c0a5526012a930891498348a4c0a4526012293108d498746a4c2a3526111a93068d498b44a4c5225262512931089498744a4c322526390a931a85498c42a4c8205263d02931c81498d40a4cb1f52650fa932a7949943ca4cc1d52664e2933071499a36a4cc9b5260d3283049941814ca0c0265061d2a830c9541854aa0c2255060d2a83049541814aa0c4245061d22830a91418448a0c1a45062d1a83148d418946a0c4235061d1a831889418b44a0c522506450a832085418f42a0c721506350a832681419240a0c8a05064102831e8141983ea0cb1f50660f2832e79419a3aa0cc9d5066ce283347141884c9cc3a64e61932730a9939844c9cc1264e60532731695398a4a9cc4a54e6212a730e9539864a9cc5a44e629227312913988489cc3a44e6391a731a8d398c469cc5a34e64112731e89398e449cc6a24e64d0a7324853991429ccb204e655027328813993409ccc9f4e660fa73347939993c9ccc1e4e670ea733675399b389cc7254c6352a63189531904898c7a44c63922631a9131924698c8a34c6411a631e8d31944498c9a24c6491263228931974298cb214c6550a63288531984098cba04c670fa63367d319c3c98cd9e4c6492253229129904894c7a44a6511a53268d29924694cba24a65912532a8929944494cc214a6690253328129984094ce9f4a670fa533a79299c3c94cb23486551a43288d21934690cba24865912432a8921944490cc214866902433281219d3e90ce9e4866112332e89199a428ccca14667102333681199a408ccf1f466710a233685119d4088ce204466d02233c7d119f4084cf2042629c20970821c20770819c20570811c20370809c20170801c20e6e835ba0c6e82dba0a6e825ba086e81dba066e845b2106c83db20e6c835b20c6c82db20a6c85daa166a855aa146a84daa126a861a21768859a21568851a213688699a19668619a1766875921c6486d921a64865921d628718a1b628698a1e60875821c6086d821f5e8797a215c88172225a8856a205a88d6222588856225568915a23568895a265489552245488d5226528954a245288d4a27508994225508993a38506cd8133602cd8033610c983b260cc982b2608c986b1618c585b1614c584b1620c187b061cc186b0618c185b0628bd89af624bd8aae628b989ae62eb58b2d62ab58cac630b18bac632ad8c2b632a98c2a636a58d2963aa18e2863e9d8f2763a9d8fa663c998ea6640958fa56429190a3642899a3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage78 (q : ℕ) (lo : 1043462006 ≤ q) (hi : q < 1047656310) :
    Reach weight (range 132) 7 q :=
  certificate 1043462006 4194304 538 input78 (by decide +kernel) (by decide +kernel) q lo hi

set_option maxHeartbeats 3000000 in
private theorem group0 (q : ℕ) (lo : 716306294 ≤ q) (hi : q < 766637942) :
    Reach weight (range 132) 7 q := by
  by_cases h0 : q < 720500598
  · exact coverage0 q (by omega) h0
  by_cases h1 : q < 724694902
  · exact coverage1 q (by omega) h1
  by_cases h2 : q < 728889206
  · exact coverage2 q (by omega) h2
  by_cases h3 : q < 733083510
  · exact coverage3 q (by omega) h3
  by_cases h4 : q < 737277814
  · exact coverage4 q (by omega) h4
  by_cases h5 : q < 741472118
  · exact coverage5 q (by omega) h5
  by_cases h6 : q < 745666422
  · exact coverage6 q (by omega) h6
  by_cases h7 : q < 749860726
  · exact coverage7 q (by omega) h7
  by_cases h8 : q < 754055030
  · exact coverage8 q (by omega) h8
  by_cases h9 : q < 758249334
  · exact coverage9 q (by omega) h9
  by_cases h10 : q < 762443638
  · exact coverage10 q (by omega) h10
  exact coverage11 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group1 (q : ℕ) (lo : 766637942 ≤ q) (hi : q < 816969590) :
    Reach weight (range 132) 7 q := by
  by_cases h12 : q < 770832246
  · exact coverage12 q (by omega) h12
  by_cases h13 : q < 775026550
  · exact coverage13 q (by omega) h13
  by_cases h14 : q < 779220854
  · exact coverage14 q (by omega) h14
  by_cases h15 : q < 783415158
  · exact coverage15 q (by omega) h15
  by_cases h16 : q < 787609462
  · exact coverage16 q (by omega) h16
  by_cases h17 : q < 791803766
  · exact coverage17 q (by omega) h17
  by_cases h18 : q < 795998070
  · exact coverage18 q (by omega) h18
  by_cases h19 : q < 800192374
  · exact coverage19 q (by omega) h19
  by_cases h20 : q < 804386678
  · exact coverage20 q (by omega) h20
  by_cases h21 : q < 808580982
  · exact coverage21 q (by omega) h21
  by_cases h22 : q < 812775286
  · exact coverage22 q (by omega) h22
  exact coverage23 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group2 (q : ℕ) (lo : 816969590 ≤ q) (hi : q < 867301238) :
    Reach weight (range 132) 7 q := by
  by_cases h24 : q < 821163894
  · exact coverage24 q (by omega) h24
  by_cases h25 : q < 825358198
  · exact coverage25 q (by omega) h25
  by_cases h26 : q < 829552502
  · exact coverage26 q (by omega) h26
  by_cases h27 : q < 833746806
  · exact coverage27 q (by omega) h27
  by_cases h28 : q < 837941110
  · exact coverage28 q (by omega) h28
  by_cases h29 : q < 842135414
  · exact coverage29 q (by omega) h29
  by_cases h30 : q < 846329718
  · exact coverage30 q (by omega) h30
  by_cases h31 : q < 850524022
  · exact coverage31 q (by omega) h31
  by_cases h32 : q < 854718326
  · exact coverage32 q (by omega) h32
  by_cases h33 : q < 858912630
  · exact coverage33 q (by omega) h33
  by_cases h34 : q < 863106934
  · exact coverage34 q (by omega) h34
  exact coverage35 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group3 (q : ℕ) (lo : 867301238 ≤ q) (hi : q < 917632886) :
    Reach weight (range 132) 7 q := by
  by_cases h36 : q < 871495542
  · exact coverage36 q (by omega) h36
  by_cases h37 : q < 875689846
  · exact coverage37 q (by omega) h37
  by_cases h38 : q < 879884150
  · exact coverage38 q (by omega) h38
  by_cases h39 : q < 884078454
  · exact coverage39 q (by omega) h39
  by_cases h40 : q < 888272758
  · exact coverage40 q (by omega) h40
  by_cases h41 : q < 892467062
  · exact coverage41 q (by omega) h41
  by_cases h42 : q < 896661366
  · exact coverage42 q (by omega) h42
  by_cases h43 : q < 900855670
  · exact coverage43 q (by omega) h43
  by_cases h44 : q < 905049974
  · exact coverage44 q (by omega) h44
  by_cases h45 : q < 909244278
  · exact coverage45 q (by omega) h45
  by_cases h46 : q < 913438582
  · exact coverage46 q (by omega) h46
  exact coverage47 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group4 (q : ℕ) (lo : 917632886 ≤ q) (hi : q < 967964534) :
    Reach weight (range 132) 7 q := by
  by_cases h48 : q < 921827190
  · exact coverage48 q (by omega) h48
  by_cases h49 : q < 926021494
  · exact coverage49 q (by omega) h49
  by_cases h50 : q < 930215798
  · exact coverage50 q (by omega) h50
  by_cases h51 : q < 934410102
  · exact coverage51 q (by omega) h51
  by_cases h52 : q < 938604406
  · exact coverage52 q (by omega) h52
  by_cases h53 : q < 942798710
  · exact coverage53 q (by omega) h53
  by_cases h54 : q < 946993014
  · exact coverage54 q (by omega) h54
  by_cases h55 : q < 951187318
  · exact coverage55 q (by omega) h55
  by_cases h56 : q < 955381622
  · exact coverage56 q (by omega) h56
  by_cases h57 : q < 959575926
  · exact coverage57 q (by omega) h57
  by_cases h58 : q < 963770230
  · exact coverage58 q (by omega) h58
  exact coverage59 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group5 (q : ℕ) (lo : 967964534 ≤ q) (hi : q < 1018296182) :
    Reach weight (range 132) 7 q := by
  by_cases h60 : q < 972158838
  · exact coverage60 q (by omega) h60
  by_cases h61 : q < 976353142
  · exact coverage61 q (by omega) h61
  by_cases h62 : q < 980547446
  · exact coverage62 q (by omega) h62
  by_cases h63 : q < 984741750
  · exact coverage63 q (by omega) h63
  by_cases h64 : q < 988936054
  · exact coverage64 q (by omega) h64
  by_cases h65 : q < 993130358
  · exact coverage65 q (by omega) h65
  by_cases h66 : q < 997324662
  · exact coverage66 q (by omega) h66
  by_cases h67 : q < 1001518966
  · exact coverage67 q (by omega) h67
  by_cases h68 : q < 1005713270
  · exact coverage68 q (by omega) h68
  by_cases h69 : q < 1009907574
  · exact coverage69 q (by omega) h69
  by_cases h70 : q < 1014101878
  · exact coverage70 q (by omega) h70
  exact coverage71 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group6 (q : ℕ) (lo : 1018296182 ≤ q) (hi : q < 1047656310) :
    Reach weight (range 132) 7 q := by
  by_cases h72 : q < 1022490486
  · exact coverage72 q (by omega) h72
  by_cases h73 : q < 1026684790
  · exact coverage73 q (by omega) h73
  by_cases h74 : q < 1030879094
  · exact coverage74 q (by omega) h74
  by_cases h75 : q < 1035073398
  · exact coverage75 q (by omega) h75
  by_cases h76 : q < 1039267702
  · exact coverage76 q (by omega) h76
  by_cases h77 : q < 1043462006
  · exact coverage77 q (by omega) h77
  exact coverage78 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem covered (q : ℕ) (lo : 716306294 ≤ q) (hi : q < 1047656310) :
    Reach weight (range 132) 7 q := by
  by_cases h0 : q < 766637942
  · exact group0 q (by omega) h0
  by_cases h1 : q < 816969590
  · exact group1 q (by omega) h1
  by_cases h2 : q < 867301238
  · exact group2 q (by omega) h2
  by_cases h3 : q < 917632886
  · exact group3 q (by omega) h3
  by_cases h4 : q < 967964534
  · exact group4 q (by omega) h4
  by_cases h5 : q < 1018296182
  · exact group5 q (by omega) h5
  exact group6 q (by omega) hi

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
