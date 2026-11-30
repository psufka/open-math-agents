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
private def input79 : ℕ := 0x102a65d09028a5a08e2aad888f3aa9788c38ad7099409570904ea5589d4a9950a04a9d408e54d889aa6a46553222ab5890010e0c0047060013830829b98410dcc2076e60873630235b18518d8c18c6c6204b630455a98526d4c3906a6207b531635a9832ed0c115686149b431645a18a22d0c60f6862c7b43105d99892cccc39566620a333184d998a26ccc692666348b33026d918234c8c31964614cb230665918232c8c6166462cb323204d919124c8c21c62608e3130e69898634c4c29a62620cb131861898a30c4c41862638bb131c59898f2ac4c71562634ab132051898f28c4c29c6060ce3030471818138c0c41b6061cdb03026d818b32c0c51960624cb030e6581902ec0c71660644ab031c55819128c0c8146060cfaf3047d79803ebcc29e5e610f2f30079798b3abcc49d5e620eaf31871798938bcc71b5e62cdaf32069799132bcc7995e644c2f31e6179962ebcca975e650baf3265d79942abcc1a15c61902e30a81718140b8c61f5c62cfae3147d718d3cb8c61e5c62cf2e3147971913ab8c81d5c63ceae32671719238b8c81c5c63ce2e3266d719136b8ca1a5c658cae32a65719730b8cb185c6110ad30085698840b4c3a05a61102d30481698e3eb4c69f5a62cfad31a79698c3cb4c89d5a640ead31e75699338b4c91c5a654dad3286d699734b4cb1a5a654d2d32869699632b4ca995a60912c30289618044b0c3a15860d0ac30485618940b0c32058640fac31e7d618e3eb0c69f5863cf2c31a7961943ab0c99d58648eac32275619538b0ca1c5864ce2c32e6d619636b0ca1b58660d2c32c69618346acc123566051ab3008d598644acc2a25661112b30689598244acc0a2566210ab30e85598c40acc5205664cfab3227d59903eacc99e56648f2b32c7559953aacca1d5665ce2b32c71599736accc9a56660d2b3049551814aa8c2245460d22a30491518148a8c0245461d1aa30c8d518546a8c2235460d1aa3048d518a44a8c4a25462112a30e89518644a8c2a2546390aa31685518f40a8c7205463502a32c7d51953ea8ca1f5465cf2a32c7951943ca8cc1d5465ceaa33271519838a8cd1b54664daa3326951844aa4c1a5526092a93029549804aa4c2245260d22930291498048a4c4235261d1a930c8d498446a4c5a25262512930e89498c42a4c8205263d02931c81498d40a4cb9f52658fa932a7d49943ea4cb9e52658f2932a7949943ca4cc1d52664e293346d499936a4c2265060d3283049941814ca0c026506212a830e9541864aa0c2255060d2a831291418848a0c3a4506152283188d418b46a0c523506251a83108d418d44a0c622506490a832285419042a0c7a15064d02832481419140a0cc1f5065cfa83307941973ca0cd1d50664ea833671419a38a0c4264e61d32730c9939854c9cc2264e60d3273169539894a9cc4254e61d2a731891398b489cc5244e62522731091398e469cc6a34e6311a73168d3991449cc8224e63d12731c89398d449cca214e64d0a7324853991429ccba04e65902732a813994409ccd1f4e664fa73307d399a3c9ccc1e4e670ea733675398f4a98c7254c6352a63189531904898c7244c6352263268d31924698c8234c63d1a632a8931944498c9a24c64912632e8531964298caa14c6610263387d319b3e98ce9e4c670f263367931934894c9244a64522532091298f4894caa34a6511a53268d29924694cba24a65912532a8929944494cca14a6610a53348129994094ce9f4a670fa533a7929964690caa3486511a43268d21974490cb22486551243328521984290cd204866502433a7d219d3c90cc224666d0a3334851999428cce204666d02333c7d199c4288cda14467502233881119f4084cf204262dc20a70825c2087081dc20670815c2047080dc20270805c20070839ba0d6e831ba0b6e829ba096e821ba076e845b2106c83db20e6c835b20c6c82db20a6c85daa166a855aa146a84daa186885da21668855a214688699a19668619a1d64871921b648699219648758a1c6286d8a1e60875821c6086d821f5e8797a225c88572205c8896a215a8816a23588896221588955a245688d5a22568995225548915223548994a25528914a27508994225508e141b3604cd80b3600cd84b2610c983b260cc982b261ac58631616c58531612c5883061ec1873061ac18630628bd89af624bd8aae628b989ae62eb58b2d62ab58cac630b18cab630ad8caa636a58d2963ca18ea8638a18fa763c9d8ea7640998fa663c9990256429191236428d9a3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage79 (q : ℕ) (lo : 1047656310 ≤ q) (hi : q < 1051850614) :
    Reach weight (range 132) 7 q :=
  certificate 1047656310 4194304 556 input79 (by decide +kernel) (by decide +kernel) q lo hi

private def input80 : ℕ := 0x591a55e2351a95c21d2a85c2392a958261028582812a650248c3e21c85e90f3cf489a27445143822cad992156bc93295c4102b83062db98212dcc2886e6143b730c2db18516d8c2156a604ab530451a98128d4c0146a60c9b531641a98820d4c40f6a62c6b53085da1802ed0c0166860cab430455a18628d0c2946860ca3430e4da18a24d0c3126862c7b431835a18330ccc39766618b3331845998f20ccc68f66604db230469918034c8c1996461cc3230c61918e2cc8c714646409b231a4d918138c4c39a62620cb131e5d89902cc4c894626409b13067581823ac0c09d60618e3030a71818138c0c39b60618db031669818834c0c39a6062cc3032059818f2cc0c71660648ab03205581853ebcc11f5e618f2f30679798b3abcc51d5e620eaf31c6d798d36bcc81a5e63cd2f32661799030bccb175e654baf3285d79942abcc2215c6090ae30285718340b8c1205c60502e31c7d718d3eb8c51f5c638f2e31a79718c3cb8c91d5c63ceae32671719436b8c99b5c648dae3226d719734b8cb1a5c654d2e32869719732b8cb195c65cc2e30a85698242b4c4205a61d02d30c81698440b4c69f5a63cf2d31c79698d3cb4c81d5a63cead32671699238b4c89c5a658dad32a6d699336b4cb9a5a658d2d32869699732b4c1a25860512c31085618742b0c2215860d0ac31081618740b0c79f58638fac31a7d61913cb0c81e58650eac3267561923ab0cb9c58658e2c32871619736b0cb1b58660d2c32e69619832b0c1a3566091ab30e89598644acc1a25660512b31685598a42acc4a1566210ab30e85598e40acc6205662d02b3267d59943cacc99e56648f2b3227959953aacca1d56660e2b32e71599836accc9a56660d2b3069551824aa8c0a5546012aa30891518348a8c1245460522a30091518846a8c3a3546191aa3088d518346a8c5a25462912a31289518844a8c322546390aa31885519140a8c7205463502a32c7d51953ea8ca1f5465cf2a32c7951943ca8cc1d54668e2a33271519838a8cd1b5460132930a9549844aa4c1a5526092a93029549804aa4c2a45260d22930491498048a4c4a35261d1a930c8d498546a4c6225262d12931489498944a4c422526410a931e85498e42a4c6215264502932081498f40a4cb9f52658fa932a7d49943ea4cb9e52658f293327549983aa4cc9c52668da93326d49844ca0c1a6506093283029941804ca0c4a5506212a830e9541864aa0c2a5506112a831491418948a0c4245061d22830c91418548a0c623506291a83128d418e44a0c6a25063112832485419142a0c8215063d0a832881419340a0c9205064502832e7d41983ca0cd9d50668ea83367141894c9cc4264e61932730a9939844c9cc6254e62d2a73149539894a9cc4254e63122731691398a489cc4a44e6391a731a8d398c469cc8a24e64112731e893994429cc9a14e6490a732e813996409ccaa04e6510273347d39993e9ccc1f4e668f2733279399c3a9ccd9d4e6412a631e95318e4a98c6a54c64522632091318f4898c7244c6352263268d31914698c8234c65912632a8931944498c9a24c6610a632e8531964298cca04c66102633a7d319c3e98cd9f4c674f2633879319b3c98c9a44a6492253229129904894cb234a6551a53288d29934694cba24a65912532a8929944494cca14a6610a53348129994094ce9f4a674f2532e8d21964690caa3486511a43268d21974490cb22486551243348521994290cc214866d0243348121994090ce9f4866512333089199b428ccd21466650a333a81199c408ccda046678fa333a85119c4288cda14467502233e81099e4084c5b8414e104b8410e103b840ce102b8408e101b8404e100b841cdd06b7418dd05b7414dd04b7410dd0936422d9083641ed9073641ad90636416d90c3542ed50b3542ad50a35426d50c3442ed10b3442ad10a34436cd0d33432cd0c3343ac90e32436c90d32432c90eb1438c50db143ec10f3043ac10e30440bd0faf43cbd112e442b9102e444b510ad446b1112c44aad122b446ad112b44ca912aa448a9132944aa5122944ea11328470a119b0366c099b0166c019b0a64c25930864c1d930664c358b0c62c2d8b0a62c258b1160c41830f60c39830d60c3183155ec517b135ec497b165cc5573145cc4d73175ac596b155ac65631858c655b1856c65531b52c694b1f50c79431d50c7d3b1e4ec753b204cc7d331e4cc812b2148c891b2146cd5da3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage80 (q : ℕ) (lo : 1051850614 ≤ q) (hi : q < 1056044918) :
    Reach weight (range 132) 7 q :=
  certificate 1051850614 4194304 548 input80 (by decide +kernel) (by decide +kernel) q lo hi

private def input81 : ℕ := 0x10fac5c25d1a65a274fa55a21d3a9582652a756230ebf2186df90e38f886a47645903b214a9c11f46dc8ba96c42d6b4234b5812056c08087706081b83082db9851ad8c08c6c61c5363045da9842ad4c2946a6209b530c4da98426d4c3916a6188b531041a98a1ed4c1976860cb3430a55a18628d0c293686347b43125d998b2cccc49566620ab331651998b26ccc11b64600db230869918334c8c11a64618cb231a59918c2ac8c89364600eb130671898138c4c51a62620d3130a69898a32c4c61862638bb132259898f2cc4c8156263cab131e51899226c4c8936260ceb03047581813ac0c01d60618e3030671818834c0c39a6062ccb031861818e2ec0c8166063cab032251819028c0c794606489b030a7d79833ebcc11f5e604faf3107979863cbcc29e5e62ceaf3147579883abcc69c5e630e2f31c6d799134bcc81a5e63cd2f32465799132bcc9985e644c2f32c5d79952ebcc2215c60d0ae30e81718640b8c2a05c61102e31a7d718b3eb8c71e5c63ceae32671719536b8ca1b5c64cdae3246d719734b8cb1a5c650d2e32e65718044b4c2215a6090ad30085698940b4c4205a61902d30881698f3eb4c71f5a630fad31c79698d3cb4c91d5a650e2d32c6d699534b4c1a25860912c30289618044b0c4a1586190ac30a85618442b0c5a05862502c30e8161903eb0c79f58638fac3247961913cb0c79e58658eac32a7561943ab0c99d58658e2c32a71619736b0cb1b58660d2c33065618048acc1a3566091ab3028d598046acc4225661d12b30c89598444acc1a2566310ab31285598e40acca1f5664cfab3247d59913eacc99e56648f2b32e7559963aacca9d56660e2b32e71599936accc1b566112aa3069551814aa8c0255461522a30891518348a8c1245460522a30091518946a8c423546191aa30a8d518b44a8c5225462112a30e89518e42a8c6a1546310aa32281518f40a8cb9f54658faa3287d51973ca8cb1e54654f2a3287951993aa8cc1d54668e2a33271519a36a8cc9b546053293009949864aa4c2a5526112a93069549824aa4c0a5526012a930e91498648a4c2a45261122930691498248a4c0a4526291a93128d498846a4c3235263112931689498944a4c821526390a931a85499240a4c8a05264102931e8149973ea4cb1f5265cf2932c7949953ca4cc9d52660ea933271499a36a4c326506153283069941824ca0c0a6506013283129541884aa0c3a5506192a830a95418b48a0c5245062522831091418748a0c6235062d1a83148d418946a0c7225063112832685419242a0c8a1506410a831e85419440a0c9a050660fa83327941983ca0cd9d50664ea83367141894c9cc4264e61d32730c9939854c9cc6254e62d2a73149539894a9cc6244e62d22731491398f469cc6a34e6311a7324893991449cc8224e63d12732c853995429cca214e64d0a732e813996409ccaa04e6510273347d39993e9ccd1e4e664f2733875399b3a9cc8254c63d2a631c95318d4a98c9244c64522631e91318e4898c9a34c6491a63228d31964498ca224c64d1263308531974298cca04c66102633a7d319c3e98cd9f4c674f263387931934894c9244a64522532c8d29954694ca234a64d1a532e8929964494caa24a6690a53328529984294cda04a66902533a7d29974690cb23486551a43288d21984490cba2486591243348521994290cc214866d02433481219e3e90cca24666112333885199b428ccd214667502333881199b408ccea1446710a233685119d4088cfa042679021316e10538412e1043840ee1033840ae10238406e10138402e1083741edd073741add0637416dd0537412dd0936422d9083641ed9073641ad90636430d50bb542cd50ab5428d50cb4430d10bb442cd10ab4428d10db3434cd0cb3430cd0eb2438c90db2434c90f3143ac50e31436c50fb043cc10eb0438c1102f43ebd0f2f444b910ae440b911ad444b510ad446b1112c44aad122b446ad112b44ca912aa448a9132944aa5122944ea11328470a159b0466c0d9b0266c059b0066c29930964c21930764c19930e62c358b0c62c2d8b0a62c258b1160c41830f60c39830d60c557b145ec4d7b165cc5573145cc4d73175ac596b1958c61631956c615b1b52c7d431e50c75431f4ec793b1d4ec81331f4cc7933204ac89232148c891b2146cd5da3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage81 (q : ℕ) (lo : 1056044918 ≤ q) (hi : q < 1060239222) :
    Reach weight (range 132) 7 q :=
  certificate 1056044918 4194304 536 input81 (by decide +kernel) (by decide +kernel) q lo hi

private def input82 : ℕ := 0x28baa642311a4622110aa60278fa35c240dbf216a5c91a4edc8fac5e41033830035b98316dcc2876e6146363122db18616d8c30a6c61453630a55a98628d4c2946a6209b530e4da98822d4c3916a63083530e59a18928d0c3136862c8b431641a18a20d0c21966624bb331655998b28ccc693666309b332045998036c8c31a64610d3230669918234c8c51864634b3231859918d2ac8c8936463c9b23204991833ac4c31c62618db13086d898a34c4c41a6261cd3131465898732c4c6986262cc313205d89922ac4c8956263cab132251898f28c4c11d6060ce303126d818834c0c51960634c303186181902ec0c99560648ab032055819128c0c39f5e60cfaf3127979883cbcc21e5e638e2f31671798e36bcc89a5e640d2f31e69799430bcc2215c6050ae31081718740b8c3205c61102e31a7d718f3cb8c71e5c634f2e3247571913ab8c79d5c650e2e32671719636b8ca1b5c64cdae32e69719632b8ca995c60112d30e85698442b4c1a15a6090ad31281698640b4c2a05a63cfad31a7d69903cb4c79e5a644ead32c71699438b4c99c5a65cdad32c6d699536b4cb1a5a654d2d33065699732b4c0235861112c30689618144b0c022586250ac31085618742b0c6205862d02c3108161923eb0c89f58640fac3247961913cb0c79e58658eac32a7561943ab0c99d5865cdac3306561804aacc0a45660122b30a8d598446acc1a3566091ab3028d598046acc4a25662112b30e89598644acc2a2566310ab31285598d40acc62056650fab3267d59923eacca9e5665ceab32c75599936accc1b5660132a30a9551844aa8c1a5546092aa3029551804aa8c2a45461122a30691518248a8c0a4546251aa3108d518746a8c323546151aa31889518b44a8c5225462112a31e85518f40a8cb9f54658faa32a7d51973ca8cb1e54654f2a3327551983aa8cd1c54664e2a3346d519936a8c1a6526093293029949804ca4c325526152a93069549824aa4c0a5526012a931091498748a4c3245261522930891498348a4c5a3526291a93128d498846a4c3235263112931689498a44a4c821526390a931a85499340a4c9205264502932081498f40a4cb9f52658fa932a7d49983ca4cb9e52658f293347549993aa4cd9c52664e293346d49874ca0c326506153283089941834ca0c126506053283149541894aa0c4255061d2a830c9541854aa0c5a45062522831091418748a0c6a3506311a83168d418a46a0c8225063d12831c89419342a0c921506450a832085419640a0caa0506510283268141993ea0cc1f50664f2833079419c3aa0cd9d50668ea833671418a4c9cc4a64e61d32730c99398c4a9cc5a54e63922731a91398c489cc5a44e6292273208d398f469cc7234e6351a7324893991449cc8224e63d12732c853995429cca214e64d0a732e813996409cca204e668fa73327d399b3c9ccd1e4e664f273387539914a98c8254c63d2a631c95318d4a98c9244c64522632091318f4898ca234c64d1a63248d31974498cb224c65112633085319a4098cca04c66102633a7d319c3e98ce9e4c670f263289129934894c9244a64522532e8d29964694caa34a6511a532e8929964494cd214a6610a533681299a4094cca04a678fa533a7d29974690cb23486551a43288d21984490cba2486690a433285219b4090cd2048678fa4334891999448ccc22466710a333685199a428ccea04667102333681199e3e8ccea1446710a233a81119f4084cf2042631c20b70829c20970821c20770819c20570811c20370841ba0f6e839ba0d6e831ba0b6e829ba096e84db2126c845b2106c83db20e6c835b20c6c861aa176a859aa156a851aa1968861a21768859a215688719a1b668699a19668619a1d64871921b64869921f628798a1d628718a1f60879821d608817a1f5e88972215c88d6a225a8856a245888d6222588955a245688d5a26548955224548994a25528914a2750899420566c119b0366c099b0166c019b0b64c29930964c21930764c19930f62c398b0d62c318b0b62c45831060c3d830e60c3583165ec557b145ec4d7b165cc5573145cc5d6b165ac65631858c655b1a54c714b1b52c7d431e50c75431f4ec793b204cc7d331e4cc852b204ac89232148c891b2146cd5da3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage82 (q : ℕ) (lo : 1060239222 ≤ q) (hi : q < 1064433526) :
    Reach weight (range 132) 7 q :=
  certificate 1060239222 4194304 527 input82 (by decide +kernel) (by decide +kernel) q lo hi

private def input83 : ℕ := 0xf34a1988724b5908b1cb5888530ad88862cb5808e3cad708946f091a66641853730a31b18614d8c1156a604ab531641a98a1ed4c31768614b3430859a1852ad0c414686289b431641a18d1ed0c11a66610cb330665998232ccc5176662cb3331459998c2accc7136663493331e45998f20ccc01d64604e323026d918834c8c29a6463ca3230675898138c4c29b62628d3130e69898c32c4c51962638c3131861898b30c4c91662644ab131e55899328c4c31d60614eb03067581823ac0c41c6061ce3030e6d818934c0c69860648bb031e5d81922cc0c81660644ab032651819128c0c39f5e624f2f31675798e38bcc89a5e640d2f32265799032bcc7995e650c2f32461798642b8c2a15c6110ae30285718042b8c4a05c61902e30a81718440b8c69f5c640f2e31e79718e3cb8c69e5c64ceae32475719538b8c99c5c648e2e3286d719336b8cb9a5c60912d30289698642b4c2215a60d0ad30485698142b4c5205a634fad31c79698d3cb4cb1c5a64ce2d32e6d699636b4ca9b5a65cd2d32c69699832b4c0a3586011ac30889618344b0c1225860512c31485618942b0c5a05862502c3247d61913eb0c81f5863cfac3267961913cb0c79e5865ceac32c7561953ab0ca1d58654e2c33269619834b0c0255660d22b30491598148acc024566151ab3068d598146acc4a25661d12b30a89598d42acc6215663902b3188159953eacca1f56648fab32c7959953cacc99e56660eab33071599a36accc1b5660932a3029951864aa8c2a5546112aa3069551824aa8c0a55461922a30a91518448a8c1a45460922a30291518a46a8c4235461d1aa30c8d518546a8c6225462912a32085518f42a8c7215464902a31e8151963ea8ca9f5465cf2a32c7951953ca8cd1d54664eaa33075519a38a8cc9c54668daa3089949834ca4c126526053293009949864aa4c2a55260d2a93049549814aa4c3a45261522930891498b46a4c523526251a93108d498d44a4c6225262d12931489499142a4c7a1526390a932681499240a4c8a05264102932c7d49973ca4cd1d52664ea933671499a38a4cc9c526013a83109941874ca0c326506153283089941834ca0c1265060532831695418a4aa0c4a5506212a830e9541864aa0c5a45062922831291418848a0c3a4506391a831a8d418c46a0c5a3506291a831e89418e44a0c9a1506490a832285419640a0caa0506510283268141993ea0cc1f50668f2833279419b3aa0cd9c5062d3273149939894c9cc4264e61d32731a95398c4a9cc5a54e63922731a91398c489cc5a44e6451a73208d398f469cc7234e6351a7326893992449cc8a24e64112731e893997429ccb214e6550a7328853997409ccb204e6550273367d399a3e9ccc9f4e670f2733679399a3c9cce1d4e6492a63229531904a98c7a54c6492263229131904898c7a44c6511a63268d31924698cba24c65912632a8931944498cc214c6690263328131984098ce9f4c670fa633a7931954894ca244a64d2253249129974694cb234a6551a53288d29984494cba24a6690a533285299c4094cda04a66902533c7d29974690cb23486551a43288d21984490cda1486690a433285219c4090cda048678fa4334891999448ccc22466710a333685199d408cce20466750a233c81119d4088cfa042619ca0c7082dc20a70825c2087081dc20670815c20470845ba106e83dba0e6e835ba0c6e82dba0a6e84db2126c845b2106c83db20e6c835b2196a861aa176a859aa156a851aa1a68865a2186885da216688719a1b668699a19668619a1d64871921b6487d8a1e628758a1c6287d821e6087582205e88d72225c88572235a8896a215a89562245888d6222588995a25568915a23568995225548915227528994a255289d4226508199b0566c119b0366c099b0166c019b0c64c2d930a64c25930864c1d931062c3d8b0e62c358b0c62c2d8b1160c41830f60c3983165ec557b145ec4d7b175cc5973155cc5173185ac5d6b1958c61631a54c714b1b52c7d431e50c7543204ec7d3b1e4ec81331f4cc852b204ac89232148c891b2146cd5da3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage83 (q : ℕ) (lo : 1064433526 ≤ q) (hi : q < 1068627830) :
    Reach weight (range 132) 7 q :=
  certificate 1064433526 4194304 509 input83 (by decide +kernel) (by decide +kernel) q lo hi

private def input84 : ℕ := 0x50ba768230f2b5e238faa5e244bad5c24caad5c22d1ab5823533b23085d11356d48ea86a42d7b320035b98320d8c1106c600c353085da9812ed4c1956a620a3530e4da98a24d4c5906a6287b530661a18230d0c3156862c9b431a41a18c20d0c68e68600d3330a65998332ccc39866618c3331455998d26ccc613666408b331c45998338c8c29b64610db230c69918632c8c59864628c3231c59918d2cc8c8156463cab232251919126c8c19d62620e313106d898934c4c41a62638c313205d89912cc4c99562640ab131e5589873ac0c19d60608eb030c71818a36c0c49b60620db031c65818c32c0c81860640bb03265981922ac0c99460620faf30c7d79883cbcc71d5e634eaf31875798c38bcc91a5e644d2f32069798f34bcc9995e648caf32265799430bccb175e654baf30c85718442b8c1215c6050ae31281718540b8c79f5c634fae32079718f3cb8c69e5c648eae32a71719438b8c99c5c65cdae32c6d719536b8cb9a5c60d12d30489698044b4c4a15a6210ad30885698740b4c89f5a640fad31e7d698e3eb4c69f5a640f2d32a7569943ab4c99d5a648ead32e71699638b4ca1c5a65cdad32c6d699834b4cc195a60d1ac3048d618146b0c3225861512c30889618344b0c1225860512c31285618742b0c6205862d02c3247d618f3eb0c91e58640f2c32e7561953ab0ca1d58658e2c3306d619934b0cc1a586092ab30295598348acc1245660522b30091598746acc2a35660d1ab3028d598a44acc4225661d12b30c89598544acc721566350ab31885598a42acc8205663d02b31c81598d40accb1f56654fab3287d59933eaccb1e56654f2b3287959933caccc1d5665ceab33271599a36acc1a65460932a3029951854aa8c2255460d2aa3049551814aa8c4245461d22a30c91518548a8c1a4546291aa3128d518846a8c3a35463112a31689518a44a8c7a1546390aa31a85519340a8c8a05464102a32e7d51963ea8ca9f54660f2a32c79519a3aa8cc9d54660eaa33671519a38a8cc9c54668daa3089949834ca4c126526053293009949884aa4c325526152a93089549834aa4c4a45262122930c91498548a4c623526291a93128d498846a4c7225263512931889498b44a4c921526450a932085499340a4c920526450293307d49983ca4cb9e52668ea933275499b38a4c0a7506013a83109941874ca0c326506153283089941834ca0c5a5506292a83129541884aa0c3a55062d22831491418948a0c424506391a831a8d418c46a0c8a25064112831e89418e44a0c6a2506510a832685419242a0c8a15065d02832c81419540a0ca205064d0283347d41993ea0cc1f50668f2833875419b3aa0c5a64e62532730e99398e4a9cc6a54e6312a731695398e489cc6a44e6312273228d3990469cc7a34e6391a731a8d3993449cc9224e64512732e853996429ccaa14e6510a7330813997409ccb204e66cfa73347d399c3c9ccd9e4e668f273249531914a98c8254c63d2a63269131924898c8a44c64122631e9131964698caa34c6511a63268d31974498cb224c6551263288931994298cc214c66902633281319d3e98ce9e4c65922532a9129944894c9a44a65d1a532c8d29954694ca234a66112532e89299a4294cca14a67102533681299a4094cf1f4a65d1a432c8d21954690cc224866d0a43348521994290ce204866d02433c7d219a448ccca2466750a333885199b428ccea04667102333a85119f4088cf2044619ca0d70831c20b70829c20970821c20770819c20570845ba106e83dba0e6e835ba0c6e82dba136c849b2116c841b20f6c839b20d6c865aa186a85daa166a855aa1a68865a2186885da21c6686d9a1a668659a1d64871921b6487d8a1e628758a1f60879821d608857a205e88d72225c88572235a8896a25588916223588896226568955a245688d5a265489552245489d4a26528954a27508199b0566c119b0366c099b0166c31930b64c29930964c21930764c418b0f62c398b0d62c318b1160c41830f60c3983165ec557b145ec5d73165cc5573195ac616b175ac65631858c695b1a54c714b1b52c7d431e50c813b1f4ec793b204cc852b2248c85232246cd5da3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage84 (q : ℕ) (lo : 1068627830 ≤ q) (hi : q < 1072822134) :
    Reach weight (range 132) 7 q :=
  certificate 1068627830 4194304 515 input84 (by decide +kernel) (by decide +kernel) q lo hi

private def input85 : ℕ := 0x1a714b313681330132852b010a7562f10e9d42f1348932e118895ad112815ad12a914ac136814ac1328552b142912aa11a3e110c1f08891b7e4756ae2040dc98116e0c18e6e6186373082db98612dcc10f6c6047b631431b18518d8c0976a600bb530a59a9842cd4c1156a620a353164da98924d4c6106a608c3430c5da1862cd0c49568614ab431251a18728d0c3146863483430665998132ccc41866618c3330a61998a2cccc69566630ab331455998d28ccc793666349b331c4999833ac8c11b64614d3231665918e2cc8c89564634ab23245191803cc4c31d62614eb130475898938c4c21c6262cd3131665898f30c4c61862648ab132255899328c4c09f6061ceb030e71818a36c0c41b60630d3031469819030c0c79860634c303245d81912ec0c99660650ab03265581922ac0c0205e620faf30e7d798a3cbcc49e5e620f2f31a75798b3abcc81c5e634e2f32669799134bcca985e650c2f32c5d79952ebcc1225c60112e30885718a40b8c3a05c640fae31c7d71903cb8c79e5c638f2e31a7971943ab8c91d5c650e2e32e6d719636b8ca1b5c660d2e30689698244b4c4a15a6210ad30885698a40b4c4a05a62102d30e8169913eb4c81f5a63cfad3207969953ab4ca1d5a64cead32e71699638b4ca9c5a65cdad32c6d699536b4cc1a5a6091ac30e89618644b0c2a25860d12c30489618144b0c5a1586250ac31085618742b0c7205863102c3148161933eb0c91f58644fac3267961923cb0c89e58658eac32a7561943ab0cc1c58660d2c3049559814aacc0255661122b30691598248acc0a4566211ab30e8d598546acc1a35662d12b31489598844acc3a25661912b31a85598c42acc5a15664102b31c81598d40accb1f56654fab3287d59973caccb1e56654f2b33075599a38accc9c56660e2b3326d59844ca8c1a65460132a30e9551864aa8c2a5546112aa3069551824aa8c0a55462522a31091518748a8c3245461522a30891518b46a8c523546251aa3108d518746a8c7225463512a31489519142a8c8215463d0aa31c85519340a8c92054658faa32e7951993aa8cd9c54668e2a30a9949844ca4c1a6526093293029949804ca4c4a5526212a930e9549864aa4c2a5526112a931291498848a4c3a45261922930a91498c46a4c523526251a931c89498d44a4c622526490a932285499042a4c7a15265102932681499240a4c8a052660fa933079499b3aa4cd1d52664ea93367149824ea0c0a7506013a83129941884ca0c3a65061932830a9941844ca0c6255062d2a83149541894aa0c4255063122831691418a48a0c4a4506391a831a8d418c46a0c9225064512832089418f44a0c722506510a832685419242a0cba05065902832a81419440a0cd1f50664fa83307d419a3ca0cc9e5066cea831899398b4c9cc5264e62532731099398e4a9cc6a54e6312a731695398f489cc6a44e6312273248d3991469cc8234e63d1a7326893992449cc8a24e65d0a732c853995429cca214e66102732e81399c3e9ccd9f4e668fa733879399b3c9cc9a54c6492a63229531904a98c7a54c64d2263249131914898cb234c6551a63288d31934698cba24c65912632a8931994298cc214c66902633281319d3e98ce9e4c65922532a9129944894c9a44a65d1a532c8d29954694cc224a66d0a53348529994294ce204a66d02533c7d29984690cba3486591a43328921984490ce214866d0a433485219d4090ce204866d02433c7d219a448ccca2466750a333885199b428ccea0466750a233e81119e4088c43940ee5033940ae50239406e50139402e5003941ce106b8418e105b8414e104b8410e103b840ce10937422dd083741edd073741add0637428d909b6424d908b6420d907b641cd90d35432d50c3542ed50b3542ad50d34432d10c3442ed10eb3438cd0db3434cd0cb343cc90eb2438c90db243ec50f3143ac50fb043cc110af440bd11ae444b910ae446b5112d44ab1122c446b1112c44cad12ab448ad11ab44ea9132a44aa913a944ca513a8472a199b0566c119b0366c099b0166c35930c64c2d930a64c25930864c458b1062c3d8b0e62c358b0c62c49831160c41830f60c3983175ec597b155ec517b175cc5973155cc656b185ac5d6b1958c61631a56c6d531a54c714b2050c7d431e50c813b1f4ec793b204cc852b2248c85232246cd5da3b37
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage85 (q : ℕ) (lo : 1072822134 ≤ q) (hi : q < 1077016438) :
    Reach weight (range 132) 7 q :=
  certificate 1072822134 4194304 537 input85 (by decide +kernel) (by decide +kernel) q lo hi

private def input86 : ℕ := 0x2858eb912e653331183d7311226d5301246162f12a7152e11a9d4ad11c9942d10aa552b11e85e91736f487a4784551ba242a1a10206e4c0027260063830c21c1850ee0c2067060463731029b98324d8c28f6c61473631035b18a16d8c2166a620a353104da98032d0c2976861cab431651a18828d0c6136862c93431c45a18d1ed0c29a6660cd3330469998532ccc1996662cbb33145d99892eccc69666630ab33204d998f26ccc693666408b331e4599843ac8c19d64600eb230271918536c8c21b6460cdb230e69918e30c8c61864640bb23225991912ac8c79564644a3232051918f28c8c29d62608eb130a71898a32c4c79862634c313205d89932cc4c19f60608fb03027d81833cc0c41d60614eb031271818c36c0c59b60628db031c69818d34c0c61a60630cb03226181932ec0c91760648b303285581922ac0c0205e628faf3107d79873ebcc71d5e634eaf32071798f38bcc81b5e64cd2f32269799332bccb985e658baf30489718044b8c3215c6110ae31681718740b8c89f5c648f2e3227971933ab8c91d5c65ce2e32c71719538b8ca1c5c65cdae32c6d719734b8c0235a61112d30689698244b4c0a25a6290ad31085698742b4c3215a6150ad31881698b40b4c5205a62502d3108169923eb4c89f5a640fad31e7d69933cb4c81e5a658ead32a75699738b4cb1c5a658dad33069699832b4c1a3586091ac3008d618844b0c3a25861912c30a89618444b0c1a25860512c31885618942b0c4215863902c3188161933eb0c91f58644fac3287961963ab0ca1d5865ce2c3306d619934b0c225566052ab30095598548acc2245660d22b30491598148acc024566251ab3108d598746acc323566151ab3088d598b44acc4225661d12b31c85598c42acc8a05664102b31e81598e40accb9f56658fab32c7959953caccc9d56660eab33471599938accc1c56668dab3326d59824ca8c0a65460132a30e9551864aa8c2a5546112aa30695518948a8c4245461d22a30c91518548a8c6235462d1aa3148d518846a8c7225463112a31689519242a8c8a1546410aa32681519240a8c8a054660faa32e7d51983ca8cd1d54664eaa33671519a38a8c326526153293069949814ca4c026526252a930c9549854aa4c5a45262922931291498748a4c324526311a93168d498e44a4c6a25263112932685499242a4c8a1526410a931e85499440a4c9a0526490293307d49993ca4cc1e5266cea93347549993aa4cd9c526113a83069d41824ea0c0a7506013a83149941894ca0c4265061d32830c9941854ca0c6255062d2a83149541894aa0c6a45062d22831491419046a0c7a3506391a831a8d418c46a0c9225064512831e89419642a0caa1506510a832685419740a0cb205065502832881419b3ca0cd1e50664f2833675418c4c9cc5a64e62932731299398e4a9cc6a54e6312a732091398f489cc7244e6352273248d3991469cc8234e63d1a7328893993449cc9224e64512732e853996429ccaa14e6610273387d399b3e9cce1e4e66cf273269531924a98c8a54c6412a63289131924898c8a44c65d1a632c8d31954698ca234c65d12632c8931954498cd214c6650a633085319b4098cd204c66502633c7d319d3e98cba44a65922532a9129944894cba34a6591a532a8d29994494cc224a66d0a533485299d4094ce204a66d02533c7d29984690cba3486691243328921984490ce214866d0a433485219d4090ce204866d02433c7d219b448ccd224666512333a85199c428ccda14667502333a85119f4088cf2044621ca0772819ca0572811ca0372809ca0172801ca0e70835c20c7082dc20a70825c2087081dc2126e845ba106e83dba0e6e835ba0c6e855b2146c84db2126c845b2106c83db21a6a865aa186a85daa1a68865a218688759a1c6686d9a1a668659a1f64879921d64871921b6487d8a1e628758a1f6087982215e8817a235c88972245a88d6a225a89562245888d6222588995a25568915a27548995227528994a27508e5443360ecd833360acd8233606cd86b2618c985b2614c984b2622c5883161ec5873161ac58930622c1883061ec18baf62cbd8aaf62eb98b2e62ab98cad630b58cac634ad8daa634a98ea9638a5902863ea18f286409d8fa763c9d90266449590a56469191246448d9abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage86 (q : ℕ) (lo : 1077016438 ≤ q) (hi : q < 1081210742) :
    Reach weight (range 132) 7 q :=
  certificate 1077016438 4194304 529 input86 (by decide +kernel) (by decide +kernel) q lo hi

private def input87 : ℕ := 0x124cc3e114496b212c854301266162f13e891ae11c8d52d13a953ab1165e010c46f48b22764690bb22495d11448e88fa17244d5b5226bd910116e0c28e6e61073730039b9801adcc30a6e61093631235b1871ad8c58c6c6285b630a5da9892cd4c3956a618ab530e51a98c26d4c5916a604cb431655a18138ccc01c66604db330869998632ccc31866638b3331a55998f28ccc714666449b331e4d999022ccc79166610eb230871918338c8c49b64618db231669918934c8c39a64630cb231665918a32c8c49964620cb231c61918e2ec8c69764648b3231e55919328c8c91464600fb13027989803cc4c41d62618eb130675898836c4c59a62634cb132061898f30c4c69862640bb13265989922cc4c99562644ab13265189833ec0c11f60600fb03087981803cc0c41d60618eb030a75818a36c0c69a6063ccb032461819130c0c8186063cc303285d81932ec0c9166060502f30081798b3ebcc41f5e628f2f31079798f3abcc61d5e640daf31e6d799334bcca995e650caf32e61799430bcc0235c61112e30289718044b8c4215c6190ae31881718840b8c3a05c648fae31e7d71923cb8c81e5c63cf2e32a7571933ab8cb9c5c658e2e32c6d718046b4c2a25a60912d30289698044b4c4a15a6210ad30e85698642b4c6205a648fad3227d69903eb4cb1d5a650ead32e71699538b4cc1b5a664d2d33069699832b4c0245860d1ac3028d618046b0c4225861d12c30c89618544b0c6215862d0ac31485618942b0c7205863102c3287d61923eb0c89f58654f2c3287961933cb0cb9d58658eac32a75619838b0cc9b58660dac3326961804cacc225566092ab30295598648acc2a45661122b30491598148acc024566251ab3108d598746acc323566151ab31489598844acc8215663d0ab31c85598d42acc6215664902b32281599040acc7a05665cfab32c7d59953eacca1f5665cf2b32a7959993aaccc1d56664e2b3326d59854ca8c2265460d32a3049951814ca8c026546252aa3109551864aa8c2a55462922a31291518848a8c3a45461922a30a91518c46a8c5a3546291aa3128d518e44a8c6a25463112a32485519042a8c7a15464d02a32481519140a8cc1f54660f2a3367551993aa8cd9c546013a930e9949864ca4c2a6526113293069949824ca4c0a6526292a93129549884aa4c3a5526192a930a95498b48a4c5245262522931091498748a4c6a3526311a93168d498a46a4c8225263d12931c89498d44a4c9a1526490a932285499042a4cb205265502932881499340a4cc9f52660fa93327949983ca4ce1d5266cea933475499b38a4c2275060d3a83049d41814ea0c0275062d3283149941894ca0c4265061d32830c99418c4aa0c5a5506292a831295418e48a0c6a45063122831691418a48a0c8235063d1a831c8d418d46a0c9225064512831e89419642a0caa1506510a832685419740a0cb20506550283347d419b3ca0cd1e50664f2833875418d4c9cc6264e62d3273149939904a9cc7a54e6392a731a953990489cc7a44e63922731a913993469cc9234e6451a73208d398f469ccaa24e651127326893997429ccb214e6550a733081399c3e9ccd9f4e674f2733879399b3c9cc9a54c6492a63229531944898c9244c65d1a632c8d31954698ca234c66112632e8931964498cd214c6650a633085319b4098cd204c678fa632e9129964894caa44a6512253308d29974694cca24a66112533885299b4294cd214a67502533881299b4094cf1f4a6611a43348921994490cc22486710a433685219d4090ce2048678fa433689199a448ccca2466750a333885199e408ccea0466790a233a85119f4088cf2044625ca087281dca0672815ca047280dca0272805ca0072839c20d70831c20b70829c20970821c2077084dba126e845ba106e83dba0e6e835ba0c6e859b2156c851b2136c849b2116c841b20f6c869aa196a861aa176a86da21a68865a218688759a1c6686d9a1a668659a1f64879921d64871921f628798a1d6287d821e608857a205e88d72225c8956a245a88d6a225a89562245888d6226568955a245689d52265489d4a265289d4239510cd83b360ccd82b3608cd81b361ac98632616c98532612c988b1620c587b161cc586b1624c188b0620c18baf62cbd8aaf62eb98b2e62ab98cad630b58dab634ad8daa634a98ea9638a5902863ea18f286409d8fa76429990266449590a56469191246448d9abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage87 (q : ℕ) (lo : 1081210742 ≤ q) (hi : q < 1085405046) :
    Reach weight (range 132) 7 q :=
  certificate 1081210742 4194304 545 input87 (by decide +kernel) (by decide +kernel) q lo hi

private def input88 : ℕ := 0xb3e91a88d1cb9908d24b5889640a580944a99789a3ca568974ca158a44a9d40902504891d7e46cfbb21cadc11254dc8d286e45d5b420415c9810ae4c0837260c5b830629c18112e0c307706106b731031b98716dcc2916c60c83630e5da9862cd4c5156a620a3531a45a98c22d4c11968600cb430c61a18530d0c3976861cb3431255a18c24d0c7916863c83430271998434ccc11a66620c3330e61998e2cccc8146663ca333244d999026ccc7936663c93330275918838c8c29c64618db231669918934c8c41a6462ccb231265918d30c8c61864644bb23245991912cc8c91564640ab232451919226c8c01e6261ceb130a75898b38c4c49c62630db13166d898a36c4c71a62634d3131869898d32c4c61962644c3131c6189922ec4c99662648b313285589843ec0c19f60614f303047981813cc0c01e6061ceb030c75818b38c0c49c60640cb031a65819130c0c81860650bb03265d81922ec0c99660650ab032655818042bcc2205e60902f30281798b3ebcc51f5e624faf31879798b3cbcc49e5e63ceaf31a75799038bcc99b5e648daf3226d799434bcc99a5e658caf32a65799432bcc9995e65cc2f32a61799430bcc0235c61112e30489718144b8c4a15c6210ae30e85718642b8c6205c62902e3247d71913eb8c79f5c64cf2e32279718f3cb8cb1d5c654eae32c71719636b8ca9b5c660d2e3048d698146b4c0235a61512d30889698344b4c0a25a60112d31485698942b4c4215a61d0ad31681698a40b4c89f5a640fad31e7d69963ab4ca9d5a650ead32e71699538b4cb9b5a660d2d30095618248b0c0a4586151ac3048d618146b0c4a25862112c30e89618644b0c2a25863902c31a81618c40b0ca9f58650fac3267d61923eb0cb1e58654f2c3267961963ab0cc9c58660e2c3346d619936b0cc9a5860932b3029959804cacc325566152ab3089559834aacc125566052ab30095598748acc3245661522b30691598248acc523566251ab30e8d598646acc2a35663112b31689599042acc7a1566390ab32481599140acc8205663d02b32e7d59963eacca9f56650fab32e7959963cacca9e56668eab3327559983aaccd1c56668dab30c9951854ca8c2265460d32a3029951804ca8c4a5546212aa30e9551864aa8c2a55462d22a31491518948a8c4245461d22a3188d518b46a8c5235463d12a31c89518d44a8c6225464d0aa32485519142a8c7a15465502a32881519340a8cc1f54664f2a33675519a3aa8cd9c546013a93109949874ca4c326526153293089949834ca4c1265262d2a93149549894aa4c4255261d2a930c95498a48a4c4a45262122931c8d498d46a4c6235264112931e89498e44a4c6a25264d0a932485499142a4cb205265502932881499340a4cc9f52660fa93347949993ca4cc1e52670ea933675499b38a4c2a7506113a83069d41824ea0c0a7506013a831699418a4ca0c4a65062132830e9941864ca0c725506352a831895418b4aa0c5255063922831a91418c48a0c5a4506411a831e8d418e46a0c6a35064d12832289419044a0c7a25065d0a832c85419542a0ca215065d02832c81419540a0cd9f50668fa83327d419c3ca0cd9e50668f2833875418e4c9cc6a64e63132731699398a4c9cc8254e63d2a731c95398d4a9cc8a44e64122731e91398e489cc6a44e64d1a73248d3991469cc8234e65912732a893994449cc9a24e6610a732e853996429ccca04e66102733a7d399c3e9ccd9f4e674f2733879399b3c9cca254c64d2a63249531914a98caa44c6512263269131924898cba34c6591a632a8d31984498cba24c6690a633285319c4098cda04c66902633c7d31974894cb244a6552253289129984694cba34a6691253328929984494ce214a66d0a533485299d4094ce204a678fa53308d219a4490cca2486750a433885219b4290cea04867102433889199b448ccd22466750a333885199f408ccf204667d0a233c85119f4088cf2044625ca087281dca0672815ca047280dca0272805ca007283dc20e70835c20c7082dc20a70825c2087084dba126e845ba106e83dba0e6e835ba166c855b2146c84db2126c845b2106c83db21a6a865aa186a86da21a68865a218688759a1c6686d9a1a6687d921e64875921c6487d8a1e6287d821e608857a205e89172235c88972255a8916a235a8896a265889562245888d6226568955a245689d5226548a14a27528994a27508e54034610cd83b360ccd82b3608cd873261ac98632616c98532612c988b1620c587b161cc589b0624c188b062ebd8b2f62abd8bae62cb98cad630b58d2c636ad8d2b636a98d2a63aa58e29640a18fa863ca190276429990266449590a56469191246448d9abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage88 (q : ℕ) (lo : 1085405046 ≤ q) (hi : q < 1089599350) :
    Reach weight (range 132) 7 q :=
  certificate 1085405046 4194304 575 input88 (by decide +kernel) (by decide +kernel) q lo hi

private def input89 : ℕ := 0x22494b7104915301227153013e852af102856ae1189d4ae13c852ae11a9952c1388942c13085e1115ccc922c5a40833930219c9820ae4c0857261c4b830e21c18410e0c287706007b730439b98918dcc1136c60c8b630e39b1861cd8c50d6c62c63630465a98132d4c1186a600c3530e59a9872ad4c4946a6349b53184da98d22d4c7906a63483530469a18132d0c39868628bb431459a18c2ad0c51568630a3431451a18e26d0c712686388b431a45a1803accc09b66618d3330669998832ccc59866620c333165d998e2cccc79466614eb23067591823ac8c09d6461ce3230c71918538c8c41b6461cdb230a6d918c34c8c7186463cbb23245991912ac8c9946460cfb13087989803cc4c41d6261ceb130a75898b38c4c49c6262cdb131a69898d32c4c81862650bb13265d89912ec4ca156260cfb030c7981803cc0c59d60628eb03107581873ac0c49c60630db032069818f34c0c69960648c3032061818f30c0ca9760650bb032a5981932cc0ca15606010af30881798040bcc59f5e624f2f32075798f3abcc69d5e648e2f32271799038bcc91b5e640daf32a69799434bcc99a5e658caf32a65799432bcc9995e65cc2f32a61798246b8c0a35c6011ae30a89718344b8c1225c60512e31685718942b8c3a15c6190ae3188171933eb8c91f5c64cf2e3247971913cb8c81e5c65ceae32c75719738b8cb1c5c660dae32e6d719934b8c1a35a6091ad3028d698046b4c3225a61112d30689698244b4c0a25a62d0ad31285698842b4c7205a63102d3148169933eb4c91f5a644fad3267969953ab4ca1d5a660e2d3326969824ab0c0255860d22c30491618148b0c3a3586191ac30a8d618346b0c123586051ac31489618944b0c3a25861912c30a89618e42b0c6a1586310ac31685618a42b0c8205863902c31a8161963eb0ca9f58650fac3267d61963cb0ca9e58650f2c3267961983ab0cb9d58664e2c33071619a36b0cc9a5860532b3009959864aacc225566052ab31091598748acc3245661522b30891598348acc1245662d1ab3148d598946acc4235661d1ab31889598b44acc8215663d0ab31c85598d42acc9a05664902b32281599040acc7a056658fab32a7d59963caccd1d56664eab33075599b38accd1c56664e2b30c9951854ca8c2265460d32a30299518a4aa8c4a55461d2aa30c9551854aa8c5a45462922a31291518848a8c3a4546391aa31a8d518c46a8c5a3546291aa32089518f44a8c7225463512a32685519242a8c8a1546410aa32c81519540a8ca205464d02a3327d51983ea8cc9e54660f2a33875519b3aa8cd1d5466ce2a3029d49804ea4c4265261d32930c9949854ca4c2265260d32931695498a4aa4c4a55261d2a931891498b48a4c4a4526391a931a8d498c46a4c8a25264112931e89498e44a4c6a2526510a932685499242a4c8a15265d02932c81499540a4ca2052668fa93327d49983ea4cd1e52664f2933875499b3aa4c327506153a83089d41834ea0c127506053a83009d418b4ca0c526506253283109941874ca0c725506352a831895418b4aa0c7245063522831891419146a0c8235063d1a831c8d419344a0c9225064512832e85419642a0caa1506510a833081419740a0cb2050670fa83367d419a3ea0ce1e5066cf2833479418e4c9cc6a64e6313273169939914a9cc8254e63d2a731c95398d4a9cc9244e64522732091398f489cc9a34e6491a73228d3996449ccaa24e651127326893998429ccba14e66502733081399d3e9cce1f4e66cfa733a79399c3c9ccaa54c6512a63269531924a98cb244c6552263289131934898cba34c6591a632a8d31984498cda14c6690a633285319c4098cda04c678fa632e9129964894caa44a6611a53348929994494cc224a6710a533685299d4094ce204a6651a43308d219a4490cca2486750a433885219b4290cea04867112333689199f408ccf204667d0a233c85119f4088cf2044629ca0972821ca0772819ca0572811ca0372809ca0172801ca107083dc20e70835c20c7082dc20a70825c2136e849ba116e841ba0f6e839ba0d6e85db2166c855b2146c84db2126c845b2106c86daa1a6a865aa186a871a21b68869a21968861a21d668719a1b6687d921e64875921f628798a1f6087982215e8817a255c89172235c88972255a8916a235a8896a265889562245888d6226568955a245689d5226548a14a275289d4239502d18034612cd843360ecd833360acd823361cc986b2618c985b2614c988b1620c587b161cc589b0624c188b062ebd8b2f62abd8c2e62eb98b2e632b58c2d634b18dab634ad8daa634a98ea9638a5902863ea190276429991256429591a4644919abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage89 (q : ℕ) (lo : 1089599350 ≤ q) (hi : q < 1093793654) :
    Reach weight (range 132) 7 q :=
  certificate 1089599350 4194304 573 input89 (by decide +kernel) (by decide +kernel) q lo hi

private def input90 : ℕ := 0x38b2e5e2293aa5822864320c5e090f3cfc88a07c4455b7216b9a9195ac4912c5c40433930411c98106e4c082726046b830c29c18812e0c3097061443831031b98026d8c48f6c6207b630c3db18b1ad8c50d6c6246b631035b18132d4c0196a620bb530e59a98b2ad4c5156a628a3531c45a98f20d4c6906a608d3430865a18830d0c31868624bb431659a18c28d0c594686349b431e49a18e24d0c6926863c8b430271998834ccc41966638bb331a5d998e2cccc81566634ab33205199803cc8c31d6460ceb231071918738c8c31c64628d3231269918d32c8c59964628cb231c61918d30c8c9176463cbb23265991823cc4c51d62624eb13107589873ac4c31d6262ce3131471898938c4c69a62640cb131e65898e32c4c89862648bb13067d81813ec0c21e60628eb03107581873ac0c61c6062ce3031a6d818c36c0c79a60644cb032661819130c0c81860658bb032a5d81942ac0c1215e6050af30085798140bcc0205e62cfaf31879798a3cbcc79d5e634eaf32471799038bcc79c5e64cdaf3246d799534bcca1a5e64cd2f32e65799632bcca995e658c2f32a61798146b8c0235c61512e31485718842b8c6a05c62d02e3148171933eb8c91f5c644fae3207d71933cb8c91e5c644f2e32e7571943ab8cb9c5c660dae33069718048b4c2235a60d1ad3048d698744b4c3225a61112d30689698c42b4c5215a63502d31881698b40b4ca1f5a64cfad3227d69933cb4c91e5a65cead32c7569953ab4cb9c5a664dad3326969834ab0c125586012ac30891618248b0c0a45860122c3108d618746b0c323586151ac3068d618246b0c5a25862912c31089618744b0c322586390ac31a85618c42b0c8205863902c32c7d61953eb0ca1f5864cfac32e7961963cb0ca9e58650f2c33075619a38b0cc9c58660e2c3346d619936b0c2265660532b3009959864aacc225566092ab30295598848acc3a45661922b30a91598348acc5a3566251ab3108d598746acc6a25663112b31689598a44acc8a1566410ab31e85598e42acc9a05664902b32281599040accc1f56658fab3307959973caccd1d56664eab33671599a38accd1b5662132a30e9951864ca8c2a65461132a30699518b4aa8c525546252aa3109551864aa8c5a45462922a31291518848a8c3a4546391aa31a8d518b46a8c8225463d12a31c89518d44a8c9a1546490aa32285519640a8ca205464d02a3327d51983ea8cd1e54664f2a33079519c3aa8cd9d5466ce2a3069d49824ea4c0a7526013a93129949884ca4c3a65261932930a99498c4aa4c5a5526292a93129549884aa4c6245262d22931491498948a4c723526351a93188d499144a4c8225263d12931c89499542a4ca215264d0a932485499740a4cb205265502932881499a3ea4cc9f52660fa93347949993ca4ce1d5261d3a830c9d41854ea0c2275060d3a83049d41814ea0c6265062d3283149941894ca0c426506392a831a95418c4aa0c7a45063922831a91418c48a0c923506451a83208d418f46a0c8a25065d0a832c85419542a0ca215066102832e81419c3ea0cd9f50668fa833879419b3ca0c7264e6353273189939914a9cc8254e63d2a731c953992489cc8a44e64122731e913994469cc9a34e6491a73228d3997449ccb224e655127328893998429ccd204e66502733081399d3e9cce1f4e674f273387939964a98caa54c6512a63269531974898cb244c6512263269131974698cb234c6551a63328931984498cda14c6690a633285319c4098cda04c678fa632e9129964894caa44a6651a53308d299a4494cca24a6750a533885299b4294cea04a6691a43328d21984690cda24866912433289219d4290ce214866d0a433a81219c448ccda2466750a333e81199e408ccfa1446790a233e81118b72829ca0972821ca0772819ca0572811ca0372809ca0172841c20f70839c20d70831c20b70829c2146e84dba126e845ba106e83dba0e6e85db2166c855b2146c84db2126c845b21b6a869aa196a861aa1c6886da21a68865a218688759a1c6686d9a1f64879921d6487d8a1e62881821f6087982215e8817a255c89172235c88972255a8916a235a8896a265889562245888d6227568995a25568a152275489952285289d4a27508e54134602d18034614cd84b3610cd83b360ccd82b361ec9873261ac98632616c98931622c5883161ec58731628c189b0624c18baf62cbd8cae630b98bae632b58c2d634b18dab634ad8daa634a98f2963aa58e29640a190276429991256429591a4644919abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage90 (q : ℕ) (lo : 1093793654 ≤ q) (hi : q < 1097987958) :
    Reach weight (range 132) 7 q :=
  certificate 1093793654 4194304 558 input90 (by decide +kernel) (by decide +kernel) q lo hi

private def input91 : ℕ := 0x1038f3f13071431114915ac13c9142a11a95e11448ec8ba6724754b6234a9a90a62c8902d604043b930439c1811ae0c18c7061053831025c18510e0c307706009b730041b98128d8c1936c6049b631241b18a1ed8c38f6c6187b631639b18b1ad8c58c6c62863630469a98332d4c2186a604c353125da98b2ad4c5156a620ab531851a98a28d4c5936a63c8b530669a18632d0c29968600cb430c61a18430d0c61768628bb431a51a18c26d0c71168610e3330671998238ccc09c66618db331269998834ccc31a6662ccb331465998932ccc4196661ccb331861998b30ccc71766640b3331c59998d2cccc7956663ca333067991823cc8c09e64620eb230c7591843ac8c19d64628e3230c71918538c8c41b64630d3231669918d32c8c61964640c3231a6191912ec8c91664644ab23245191833ec4c09f62614f313087989833cc4c09e62628eb131671898a38c4c71b62640d3131e69898d34c4c69962648c3132261899030c4c79862654bb13285589853ec0c19f60608fb030c7981843cc0c19e60604f303187581893ac0c69c60630e3031671818a38c0c71b60630db032269819034c0c79a60638d3031a69819132c0c7996064cc3032461819130c0ca176064cbb03285981942ac0c1a15e6090af30085798640bcc2205e60902f30281798d3ebcc61f5e628faf31c79798d3cbcc61e5e62cf2f3227579903abcc79d5e64ce2f32271799436bcc99b5e644daf32c69799534bcca1a5e64cd2f32e65799632bcca995e650caf3088d718046b8c3a25c61912e30a89718444b8c5a15c6290ae31285718e40b8c6205c62d02e3148171933eb8c91f5c650f2e3267971923cb8c89e5c65ceae32c7571953ab8ca1d5c65ce2e3306d719934b8cc1a5c60122d30a8d698446b4c1235a6011ad31089698744b4c3225a61512d30889698c42b4c5a15a6290ad31285698e40b4c6a05a650fad3267d69923eb4ca9e5a648f2d32c75699838b4c2255860d2ac3049561814ab0c2245860d22c30491618148b0c024586211ac30e8d618646b0c2a3586111ac3068d618b44b0c5225862512c31089618744b0c721586350ac31885619140b0c7a05863902c32e7d61953eb0ca1f5865cf2c32c7961953cb0ca1e58660eac33271619838b0cd1b58664dac3069959814cacc026566212ab30e9559844aacc1a55662522b31091598748acc3245661522b30891598c46acc5a3566291ab3128d598846acc7225663112b32485599142acc8215663d0ab32681599240acc8a056660fab32e7d599a3aaccc9d56668e2b3049d51814ea8c4265461d32a30c9951854ca8c2265462d2aa3149551894aa8c4255461d2aa31891518b48a8c5245462522a31c8d518d46a8c6235464512a32089518f44a8c7225463512a32885519242a8c8a15465d02a32c81519540a8ca2054668faa3327d51983ea8cd1e54664f2a33875519b3aa8c2275260d3a93049d49804ea4c526526253293109949874ca4c3265261532931895498b4aa4c525526252a931a91498c48a4c5a4526292293208d498f46a4c723526351a93188d499244a4c8a25264112931e89499642a4caa1526510a932685499740a4cb205265502932881499a3ea4cc9f5266cf293347949993ca4ce1d5266cea93109d41874ea0c2a7506113a83069d41824ea0c6265062d3283149941894ca0c7a5506392a831a95418c4aa0c8245063d22831c91418d48a0c923506451a83208d418f46a0ca225064d12832489419742a0cb21506550a833081419c3ea0cd9f50670f2833679418f4c9cc7264e6353273189939924a9cc8a54e6412a731e953993489cc9244e64522732091398f489ccaa34e6511a73268d3992469ccba24e65912732a893994449ccc214e669027332813998409cce9f4e670fa733a7939964a98caa54c6512a63269531974898cb244c6552263289131984698cba34c6591a63328931984498ce214c66d0a633485319d4098ce204c66d02633c7d31984894cba44a6592253328d29984694cd224a66512533a85299c4294cda14a6750253348d21994690cc234866d1243348921994490cea1486710a433c81219d4090cea24667112333689199e428ccea14667d02333c81199f4288cf214462dca0a72825ca087281dca0672815ca047280dca0272805ca1170841c20f70839c20d70831c20b70829c2156e851ba136e849ba116e841ba0f6e85db2166c855b2146c84db2126c845b21c6a86daa1a6a865aa186a871a21b68869a219688799a1d668719a1b6687d921e64875921f628798a206087d821e608897a215e8817a255c89172235c88972255a8916a235a8996225588916227568995a25568a15227548a14a275289d4239506d18134602d18034614cd84b3610cd83b360ccd883261ec9873261ac98632616c98931622c5883161ec58a30626c1893062ebd8b2f632b98c2e62eb98cad630b58d2c636ad8d2b636a98f2963aa58e29640a190a76409d90a6646959125646919abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage91 (q : ℕ) (lo : 1097987958 ≤ q) (hi : q < 1102182262) :
    Reach weight (range 132) 7 q :=
  certificate 1097987958 4194304 608 input91 (by decide +kernel) (by decide +kernel) q lo hi

private def input92 : ℕ := 0xc8d432106696b110a816301367942f120994ad1144e110b3500899f7c43923d22489e90b4ef08d9f7845923b23289d91c40ec90a470461536216b9a91d5ec081077260c33930219c9811ce0c00e7060c6b831229c18710e0c1926e6108b730841b9811edcc48d6e6245b730059b18228d8c1936c6089b63024db18620d8c50f6c6187b631435b18b18d8c09a6a620c3530e61a98430d4c1986a604c353125da98c2ad4c5956a630a3531651a98a28d4c6136a6348b531e41a98136d0c29a6860cd3430469a18632d0c29868630bb431a51a18b28d0c8136860ceb330275998638ccc29c6660ce3330271998336ccc49a66620d3331665998a32ccc61866640bb331c59998d2cccc89566640ab332251999028ccc8936660cf323047991813cc8c01e64620eb230c7591853ac8c21d64628e3230e71918a36c8c71a64634d3231869918b34c8c71964634cb231865919130c8c81864638c323225991942ac8c99564618fb13067d89863cc4c21e62608f313167589893ac4c41d6262ce3131471898e36c4c69b62640d3131e69898d34c4c89962644c3132061898f30c4cb1762654bb13285589883ec0c39f60618fb03047d81883cc0c39e60618f303087981833cc0c61d6062ceb031275818e38c0c69c60630e3032269819034c0c79a60644cb031e65819430c0cb1760654bb032a59818442bcc1a15e6090af30085798640bcc2205e60902f30281798b3ebcc71e5e630f2f3247579913abcc79d5e648e2f32271799436bccb9a5e658d2f32a69799434bccb995e658caf32a65798048b8c2235c60d1ae3028d718046b8c3a25c61912e30a89718444b8c1a25c6310ae31685718a42b8c4a15c63902e31a81718c40b8c5a05c64cfae3247d71943cb8c99e5c648f2e32c75719738b8cc9b5c660dae3326971804ab4c1a45a60922d30291698546b4c2235a60d1ad3048d698146b4c0235a62512d31089698744b4c3225a61512d31a85698b42b4c5215a63d02d31c81698d40b4ca1f5a64cfad32a7969943cb4c99e5a65cead33271699838b4cc9b5a660dad3326969804cb0c2255860d2ac3049561814ab0c0255861522c30891618248b0c0245861d1ac30a8d618446b0c5a25862912c31289618844b0c3a2586390ac31885619240b0c8a05864102c31e81618e40b0cb9f58658fac32a7d61943eb0cb9e58658f2c3287961993ab0cc1d58668e2c33271619a36b0c2a65661132b3069959824cacc0a65660132b3129559884aacc3a5566192ab30895598a48acc4a45662122b30e91598648acc2a4566311ab3168d598a46acc4a35663912b31a89598c44acc921566450ab32085598f42acca205664d02b32481599140accc1f56660f2b3347559993aaccd9c5660d3aa3049d51814ea8c0275462532a30e9951864ca8c2a65461132a31895518b4aa8c525546252aa31095518c48a8c5a45462922a31291518d46a8c6235464512a32089518f44a8c722546550aa32885519342a8c9215465d02a32c81519540a8ca2054668faa3327d519a3ca8cc9e54670eaa3367551844ea4c1a7526093a93029d49804ea4c5a6526293293129949884ca4c3a65261932931895498b4aa4c525526252a931c91498d48a4c6245262d2293208d498e46a4c6a35264912932289499044a4c7a2526590a932a85499442a4c9a15265d02932c81499540a4cd1f52664fa933679499a3ca4cc9e52670ea93129d41884ea0c3a7506193a830a9d41844ea0c6265062d3283149941904aa0c7a5506392a831a95419048a0c7a45063922831a91419346a0c923506451a83208d418f46a0caa25065112832689419742a0cb21506550a833081419c3ea0cd9f50674f2833879419b3ca0c8264e63d32731c9939924a9cc8a54e6412a731e953993489cc9244e64522732091398f489ccb234e6551a73288d3993469ccba24e65912732a893994449ccca14e6610a7334813999409cce9f4e674f2732e9531964a98caa54c6512a632e9131964898caa44c6512263308d31974698cd224c66512633089319c4298cda14c6690a633a81319c4098cda04c678fa63309129974894cd234a6651a53308d299b4494cd224a66512533a85299c4294cea04a6691a43328d21984690ce224866d12433489219d4290ce214867d02433c81219d448cce224666d12333e85199e428ccfa04667902333e85119e4288c639416e50539412e5043940ee5033940ae50239406e50938422e1083841ee1073841ae10638416e10b3742add0a37426dd0937422dd083741edd0bb642cd90ab6428d909b6424d90e35436d50d35432d50c3543ad10e34436d10d34432d10f3343acd0e33436cd0fb243cc9103143ec50f31440c10fb0444bd10af440bd12ae448b911ae444b9132d44ab5122d446b5132c44ab1122c44ead132b450a913aa450a513a9406d18134602d18034616cd8533612cd843360ecd8333622c9883261ec9873261ac98632624c588b1620c58a30626c18930630bd8baf632b98c2e62eb98cad636b18d2c636ad8d2b638a98daa63ea58f2963aa590286429d90276449990a6646959125646919abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage92 (q : ℕ) (lo : 1102182262 ≤ q) (hi : q < 1106376566) :
    Reach weight (range 132) 7 q :=
  certificate 1102182262 4194304 623 input92 (by decide +kernel) (by decide +kernel) q lo hi

private def input93 : ℕ := 0x118b1b88a1cadb88342a9909332a9888e34b9788d40b1788644ad789c3ca578943cad709246a9689a3ea9609a44e890a5704296b7220c199165acc8631644004b930219c9831ae0c20a706089b731239b9881cdcc0966c6149b630a45b18b1ed8c50f6c60cd3530269a98132d4c0196a61cc3530861a9892ed4c5946a6309b530071a18236d0c01b68614d3430669a18532d0c0996861cc3430c61a18e2cd0c61668634ab431c51a18c28d0c893686409b431e4da18e26d0c81268604eb330a71998338ccc31b66624d3331069998a32ccc5186663cb3331c5999912accc91466644a333205199833ec8c11f64604fb23007d91833cc8c11e64624eb230a75918b38c8c59b64628db231669918d32c8c8186463cc323245d91952cc8c9166461cfb130c7d89853ec4c19f62608fb13027d89843cc4c51d62638e3131a71898d36c4c61b62644d3131e69899132c4c81962648c313226189942ac4c41f6061cfb030c7d81833ec0c41e60618f3031875818a3ac0c69c60640db031c6d819134c0c81a6063cd3032465819032c0c79960650c303266181962ec0ca17606110af30685798042bcc3205e60902f31c7d798d3ebcc61f5e64ceaf3247579913abcc79d5e650e2f32671799238bcc89c5e658daf32a6d799336bcc91b5e65cd2f32a69799434bccb995e654caf30095718048b8c2a35c6111ae3048d718146b8c0235c62512e31089718644b8c2a25c6310ae31685718a42b8c4a15c63502e3188171943eb8c99f5c648fae3287971933cb8cb9d5c658eae32a75719838b8cc9b5c660dae3326971824ab4c0255a61122d30691698248b4c0a45a60122d30e8d698646b4c2a35a6111ad3048d698a44b4c4225a61912d31a85698c42b4c5a15a6290ad32081698e40b4c6a05a658fad32a7d69943eb4c99f5a65cf2d32c7969953cb4ca1e5a64cf2d3307569973ab4cc9c5a664dad3306d69804cb0c2a5586112ac3069561824ab0c0a5586012ac30c91618548b0c2245860d22c30491618148b0c4a3586211ac30e8d618646b0c2a35863112c31489618944b0c422586410ac31e85618e42b0c6a15864902c31e8161963eb0ca9f58650fac32e7961963cb0cc9d58660eac33471619938b0c3265661532b3089959824cacc0a6566252ab3109559874aacc3255662922b31291598848acc3a45661922b3188d598b46acc5235663912b31a89598c44acc9a1566490ab32285599042acc7a15665102b32681599240accc1f56664f2b33079599b3aaccd1d5666ce2b3089d51834ea8c127546053aa3009d518a4ca8c4a65462132a30e9951864ca8c2a6546312aa31695518a4aa8c4a55463522a31891518b48a8c524546411aa31e8d518e46a8c6a35464912a32289519044a8c7a2546590aa32a85519442a8c9a15465d02a32c81519540a8ca2054668faa3327d519b3ca8cd1e54664f2a33875519b3aa8c028526153a93069d49824ea4c0a7526013a931699498a4ca4c4a65262132930e9949864ca4c725526352a931895498b4aa4c5255263922931a91498c48a4c5a4526451a93208d498f46a4c723526351a932689499244a4c8a25264112931e89499742a4cb21526550a932885499740a4cb20526550293367d499a3ea4cc9f5266cf2933479499c3aa4c4a7506213a830e9d41864ea0c2a7506113a831c99418d4ca0c6265062d3283149941904aa0c7a5506392a831a95419148a0c8245063d22831c91418d48a0c9a3506491a83228d419046a0cb225065512832889419344a0cc215065d0a832c85419940a0cc2050674fa83387d419b3ea0ce9e50670f283367941904c9cc7a64e63932731a9939934a9cc9254e6452a732095398f4a9cc9a44e649227322913996469ccaa34e6511a73268d3997449ccb224e655127332853998429ccda04e66902733281399d3e9cce9e4e65d2a632c9531954a98ca254c65d22632c9131954898ca244c6611a63348931994498cc224c6710a633685319d4098ce204c678fa633091299a4694cca34a6611a533689299a4494cea14a6710a533c81299d4094cd23486651a433889219b4490cd22486750a433e81219e4090cea24667112333e85199e428ccfa04667902333e85119e4288c639416e50539412e5043940ee5033940ae50239424e108b8420e107b841ce106b8418e10b3742add0a37426dd0937422dd083741edd0bb642cd90ab6428d909b6438d50db5434d50cb543ad10e34436d10d34432d10fb343ccd0eb3438cd0fb243cc9103143ec50f31440c1112f442bd102f44ab9122e446b9132d44ab5122d446b5132c44ab1122c44ead132b450a913aa450a513a9408d181b4604d180b4600d18633616cd8533612cd843360ecd88b2620c987b261cc986b2626c58931622c58a30626c18930632bd8c2f62ebd8cae630b98cad636b18d2c636ad8e2a636a98fa963ca58ea9642a190286429d9126642999225646959125646919abb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage93 (q : ℕ) (lo : 1106376566 ≤ q) (hi : q < 1110570870) :
    Reach weight (range 132) 7 q :=
  certificate 1106376566 4194304 598 input93 (by decide +kernel) (by decide +kernel) q lo hi

private def input94 : ℕ := 0x7309dc8813c9db88e2ea9a09030a998802abd908a38ad908f24b9889534a988902cbd808d4ea5789342ad70944ca168964ea5608a370489a57845153722eb9912254c481077260c33930839c18514e0c0936e60c93730845b9841edcc38d6e60cb3630051b18426d8c4926c61893631045b18b1ed8c50f6c61c7b631839b18b1cd8c58d6c604db530669a98632d4c1996a608cb530265a98930d4c2986a610c3531a55a98d26d4c8126a63893532045a98f22d4c09c68614cb430865a18332d0c4186861cc343185da18e2cd0c69668630b3431c55a19126d0c89268610eb33067599823accc09d66618e3330671998936ccc59a66624d3331069998b32ccc61866634bb33245999912cccc91566644ab332055998f2accc99466644a333244d99823ec8c09f64600fb230a7991843cc8c41d6461ceb230c7591853ac8c59c64620e3231c69918c34c8c79964634cb232261918f30c8ca1764648bb23285591873ec4c29f6260cfb130e7989853cc4c21e62630eb13167589893ac4c71c62634e3131871898e36c4c61b62644d3132069898f34c4c71a62648cb132461899130c4ca9762650bb132a5989873ec0c31f60628f303127981863cc0c71d60634eb031875818b3ac0c51d6063ce3031a71818d36c0c89a60640d3031e69819332c0c91960644cb032a61819430c0ca97606150af30885798242bcc0a15e6010af31081798640bcc2205e634faf3187d798e3cbcc99d5e644eaf32075799438bccb1b5e654daf3266d799734bcca1a5e65ccaf32c6579804ab8c1a45c60922e30291718048b8c3235c6151ae3088d718246b8c0a35c6011ae31289718644b8c2a25c6350ae31885718a42b8c6a05c63102e32a7d71933eb8cb1e5c654f2e3287971933cb8cc1d5c664e2e33071719a36b8cc9b5c660dae3326971834ab4c0a55a6012ad30891698348b4c1245a60122d3108d698746b4c3235a6151ad3088d698346b4c1235a62d12d31289698844b4c3225a6390ad31a85698c42b4c8205a63902d31a8169973eb4cb1f5a654fad3287d69933eb4cb9e5a658f2d32a7969943cb4cc1d5a668e2d33271699936b4c026586192ac30a9561844ab0c1a5586052ac30095618748b0c3245861522c30691618248b0c0a4586291ac3128d618846b0c3a3586191ac31889618b44b0c5225862512c32085618f42b0c721586350ac32481619140b0c8205863d02c32e7d61963eb0ca9f5865cf2c32c79619a3ab0cc9d58660eac33671619a38b0cc9c586013ab30e9959864cacc2a65661132b3069959814cacc525566252ab3109559874aacc3255662d22b31491598948acc4245661d22b3188d598b46acc5235664112b31e89598e44acc6a25664d0ab32485599142acc8215665902b32a81599440acc9a056664fab3307d59993caccc1e56670eab33675599a3aaccd9c5660142a30a9d51844ea8c1a7546093aa3029d51804ea8c5a65462932a3129951874ca8c326546312aa31695518a4aa8c7245463522a31891518b48a8c8235463d1aa31c8d518d46a8c9a25464912a32289519044a8c7a2546590aa32a85519442a8c9a15465d02a32c81519540a8cd1f54664faa33679519a3ca8cc9e54670eaa304a1498150a4c028526193a930a9d49844ea4c1a7526093a93029d49804ea4c5a6526293293129949884ca4c3a6526392a931a95498c4aa4c5a55263922931a91498c48a4c8a3526411a931e8d498e46a4c9a25264912932289499742a4cb21526550a932885499840a4cba0526590293367d499a3ea4ce1e5266cf2933479498a4ea0c4a7506213a830e9d41864ea0c2a75063932831a99418c4ca0c5a6506452a832095418f4aa0c725506352a832491419148a0c8245063d2283268d419246a0c8a35065d12832c89419544a0ca225064d12833085419742a0cd205066502833081419d3ea0cd9f50674f283387941914c9cc8264e63d32731c99398d4c9cc9a54e6492a73229539904a9cca244e64d227324913991489ccba34e6591a732a8d3994469ccba24e65912732a89399a429ccca14e6610a733681399a409ccca04e678fa733a7d39974a98cb254c6552a63289531974898cb244c6552263308d319a4498cca24c6710a633685319d4098ce204c66522533091299a4694cca34a67112533689299a4494cea14a67d02533c81299b4690cd23486651a433889219b4490cea14867d02433c81219d448cce224667d0a333c85199f408ccfa144631ca0b72829ca0972821ca0772819ca057284dc21270845c2107083dc20e70835c20c7085dba166e855ba146e84dba126e845ba106e861b2176c859b2156c851b2136c875aa1c6a86daa1a6a865aa1d68871a21b68869a21f668799a1d668719a1f6487992206287d8a216088182225e8857a265c89572245c88d72265a8956a245a88d6a265889562245889d5a26568a15227548a14a2752815a30468c0da30268c05a30068c319b0b66c299b0966c219b0766c45931064c3d930e64c35931362c498b1162c55831460c4d831260c657b185ec5d7b195cc61731a5ac6d631a58c715b1b56c71531b54c7d4b1e52c754b2150c8143214ec8933214cc912b234ac892b2348cd9dabb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage94 (q : ℕ) (lo : 1110570870 ≤ q) (hi : q < 1114765174) :
    Reach weight (range 132) 7 q :=
  certificate 1110570870 4194304 630 input94 (by decide +kernel) (by decide +kernel) q lo hi

private def input95 : ℕ := 0x102289d88b3ab5809c3aa5808d4aa1809936a978944aa5708b46b1689244ad688a3704891980458d3f22291e91048f48d1e7a435735228b1a91a56d488af68465633234b9890314e4c209726084b930a21c9850ce4c1867260c7b830435c18518e0c20c706285b831029c18126dcc3126e60c93730e45b98620dcc48f6e6207373045db1832ad8c0156c6149b631445b18c1ed8c11b6a61ccb530c65a98432d4c0996a624c3531061a98630d4c4976a62cb3531a55a98b2ad4c6946a64493531e45a98338d0c09c68610db43026da18634d0c49968614cb431859a19028d0c9136863c9b432249a1853accc09d66600eb331071998538ccc49b66614db331669998c32ccc69866640bb332659999128ccc19f64600fb230c7991853cc8c21e64604f323007991883ac8c39d64630e3231671918a38c8c51b64638d3232065918f32c8c69964648c3232261919030c8ca9764650bb23265991942ac8c31f62614fb13087d89833ec4c49e62618f3131c71898d38c4c89a62640d3132665899430c4c99862658bb132a5989893ec0c31f6062cf303107981863cc0c71d60640e3031c71818d38c0c89b60640db031c6d819334c0c89a60640d3031e69819332c0c89960658c3032a6181962ec0ca976060112f30c85798542bcc2215e60d0af30485798142bcc0215e62502f31081798740bcc3205e61502f31e7d798e3ebcc61f5e640f2f31e7979913abcca9c5e658daf32a6d799336bcca9a5e660caf32e6579824ab8c0a55c6012ae30691718248b8c0a45c60122e30c8d718546b8c2235c60d1ae3028d718a44b8c4a25c6390ae31a85719040b8c7a05c63902e31a8171943eb8cb9e5c658f2e32a7971943cb8c99e5c664e2e3346d719936b8cc1b5c60d2ad3029569804ab4c2a45a61122d30691698248b4c0a45a60122d3128d698846b4c3a35a6191ad30a8d698b44b4c4a25a62112d30e89698c42b4c8a05a64102d31e81698e40b4cb9f5a658fad32a7d69943eb4cb9e5a658f2d32a7969993ab4cc1d5a668e2d33271699838b4cd1b5a664dad3069961824cb0c0a65860132c30c9561854ab0c1a5586052ac31091618748b0c3245861122c30691618b46b0c523586211ac30e8d618d44b0c6225862d12c31489619142b0c721586350ac32481619140b0cb9f58658fac3307961973cb0cd1d58664eac33671619a38b0cc9c586013ab3109959874cacc3265661532b30699598b4aacc525566252ab3109559874aacc3255662d22b31491598948acc4245661d22b31c8d598d46acc6235662d1ab32089598f44acc6a25664d0ab32485599142accb205665502b32881599340accc9f56660fab3347959993caccc1e56670eab33675599b38acc028546153aa3089d51834ea8c127546053aa3009d518b4ca8c5265462532a30e99518e4aa8c6a5546312aa31695518a4aa8c7245463522a31891518b48a8c8a3546411aa31e8d518e46a8c6a35464d12a32489519144a8c8225463d12a32e85519642a8caa1546510aa32e81519640a8caa05466cfaa3347d51993ea8ce1e5466cf2a33479519c3aa8c1a852609429302a1498050a4c3a7526193a930a9d49844ea4c1a7526093a93029d498c4ca4c5a65262932931299498e4aa4c6a5526312a931e91498e48a4c6a4526312293248d499146a4c8235264d12932489499144a4cba1526590a932a85499442a4cc205265d0293387d499b3ea4cd1f52670f2933679498a4ea0c4a7506213a830e9d41864ea0c726506353283189941924aa0c8a5506412a831e95418e4aa0c9245064522832091418f48a0ca235064d1a83248d419146a0cba25065912832a89419444a0cc215066902833281419840a0ce9f50670fa833a79419c3ca0c9264e64532732099398f4c9cc7264e64d2a73249539914a9cca244e64d227324913997469ccb234e6551a73288d3998449ccba24e659127334853999429ccda04e66902733c7d39974a98cb254c6552a63309131974898cb244c6651a63308d319a4498cca24c6750a633885319b4298cea04c66522533091299a4694cca34a67112533689299d4294cfa04a6790253368d219a4690cca34867512433889219b4490cf21486750a433e81219e4090cea24667d0a333c85198e72835ca0c7282dca0a72825ca087281dca0672815ca1370849c21170841c20f70839c20d7085dba166e855ba146e84dba126e845ba186c85db2166c855b2146c875aa1c6a86daa1a6a865aa1d68871a21b68869a21f668799a1d6687d921e648818a216088182235e8897a215e89972255c89172235c8996a255a8916a265889562285689d5a26568a552285489d52285289d4a0568c11a30368c09a30168c01a30c66c2d9b0a66c259b0866c1d9b1164c41930f64c39931462c4d8b1262c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1b56c71531f52c794b1d52c8543214ec8933214cc912b234ac892b2348cd9dabb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage95 (q : ℕ) (lo : 1114765174 ≤ q) (hi : q < 1118959478) :
    Reach weight (range 132) 7 q :=
  certificate 1114765174 4194304 600 input95 (by decide +kernel) (by decide +kernel) q lo hi

private def input96 : ℕ := 0x1489da88e26b1a096369da08a48a1909334b978854ea9788050ad609b44a9588b4cf4862d6e495335232b199235ab8808b7260053930425c98112e4c0097260c33930841c1811ee0c30c706205b830251b98422dcc1916e6248373123db98228d8c5906c62883631241b18b1ed8c68e6c6306b63006da98634d4c1996a608cb53145da98d2ad4c6156a63ca3531c51a98d28d4c6146a63c9b532045a98338d0c21b68604db431065a18732d0c6186862cc3431061a18d2cd0c81568640a343244da1853accc19d66604eb331071998738ccc29c66624db331669998d32ccc61866640bb33245999912cccc79666644ab332651999128ccc19f64618f3230879918a3ac8c41d6461ceb231871918b38c8c49c64638db23166d919034c8c71a64634d3232265919032c8c99864644c3232c5d91942ec8ca166461cfb130c7d89893cc4c79b62644d3132a61899430c4cb1762654bb130481818040c0c51f60620fb030e7d81893cc0c39e60638eb031a75818c3ac0c71c60634e303206d819334c0c91a60658c3032a61819430c0c3a15e6090af31281798840bcc3205e640faf31a7d79903cbcc79e5e638f2f3287579923abcc89d5e65cdaf32c6d799536bccc195e65ccaf3069571824ab8c0a55c6012ae30891718348b8c1245c60122e3108d718746b8c3235c6151ae31689718a44b8c4a25c6390ae31a85718c42b8c5a15c63d02e31c8171963eb8cb9e5c658f2e32a7971943cb8cc1d5c664e2e33071719a36b8cc9b5c60132d3029569804ab4c2a45a61122d30691698248b4c0a45a60122d3128d698846b4c3a35a6191ad30a8d698c44b4c5a25a62512d31e85698e42b4c6a15a64902d32281699040b4cb9f5a654fad3287d69973cb4cb1e5a654f2d3287969993ab4cc1d5a668e2d33271699a36b4cc9b5a61132c3069961814cb0c0265861d2ac30c9561854ab0c2255860d2ac30295618848b0c3a45861922c30a91618448b0c5a3586291ac3108d618e44b0c6a25863112c31689618a44b0c921586450ac32085618e42b0c9a05864902c32281619040b0cc1f5865cfac32c7d619a3ab0cc9d5866ce2c3347161824eacc0a7566013ab3129959884cacc3a65661932b30a9959844cacc5a5566292ab3129559884aacc6245662d22b31491598948acc424566391ab31a8d598c46acc8a25664112b31e89598d44acca215664d0ab32485599142accba05665902b32a81599340accd1f56664fab3307d599a3caccc9e56670eab33675598250a8c0a85460142a30c9d51854ea8c2275460d3aa3049d51814ea8c5a65462932a3129951884ca8c6a5546312aa31695518e48a8c6a45463122a3248d519146a8c8235463d1aa32689519244a8c8a25465d0aa32c85519542a8ca215466102a32e81519c3ea8cd9f54668faa33879519b3ca8cd1e54611429306a1498250a4c0a8526014293109d49874ea4c2a7526113a93069d498c4ca4c5a65262932931299498e4aa4c6a5526312a932091498f48a4c724526352293248d499146a4c8235263d1a932889499344a4c9225264512932e85499642a4caa1526610293387d499b3ea4ce1e5266cf293169d418a4ea0c4a7506213a830e9d418f4ca0c726506353283189941924aa0c8a5506412a831e95419348a0c9245064522832091418f48a0caa3506511a83268d419246a0cba25065912832a89419444a0cca1506610a833481419940a0ce9f50670fa833a7941924c9cc8a64e6413273289539934a9cc9254e6452a732a913994489cc9a44e65d1a732c8d3995469cca234e66112732e89399a429cce204e66d02733481399e3e9ccba54c6592a632a9531984898cba44c6691a63328d31984698cda24c66912633289319d4298ce214c66d0a633a81319a4894cca44a6612253368d299a4694cca34a67112533689299d4294cfa04a6790253388d219b4690cd234867512433889219b4490cfa1486790a433e81219e4090cea24667d0a333c85198e72835ca0c7282dca0a72825ca087281dca067284dc21270845c2107083dc20e70835c2176e859ba156e851ba136e849ba116e861b2176c859b2156c851b21d6a871aa1b6a869aa196a875a21c6886da21f668799a1d6687d921e648858a206288582206088d7a225e8857a265c89572245c88d72265a8956a245a89d62265889562285689d5a29548a15227548a14a2752819a30568c11a30368c09a30168c01a30d66c319b0b66c299b0966c45931064c3d930e64c518b1362c498b1660c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1b56c75531c54c814b1f52c794b2150c893b214ec8933214cc912b234acd9dabb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage96 (q : ℕ) (lo : 1118959478 ≤ q) (hi : q < 1123153782) :
    Reach weight (range 132) 7 q :=
  certificate 1118959478 4194304 568 input96 (by decide +kernel) (by decide +kernel) q lo hi

private def input97 : ℕ := 0x162e9db08f4699a08c4aa1889e4091888e42ad809c40a180854ca9788b3eb5708c4aa97089210c8ea07648d237220b5b12150d88ab0644004b930421c98918e0c40c7061c5b830a4db98026dcc4116e6247b730659b18526d8c4926c6308b631645b18a20d8c60f6c614d3530869a98134d4c3996a620c3531c55a98d2ad4c8146a63ca3531a51a98f24d4c29b6861cd3431465a18732d0c6186862cc3431c5da1902cd0c79668638b3431e55a19128d0c814686449b430c7599833accc41c6662cdb33126d998636ccc61a66634cb331865998b32ccc79866638c333265d99902eccc99666648b3332259999328ccc31f6460cfb23047d91813ec8c39e64618f323087991823cc8c09e6462ceb230e75918b38c8c51c64638db231a6d918d34c8c8996463ccb232661919230c8c89864658bb23285991942ac8c02062620fb130c7d89893cc4c41e62618f3131c75898d3ac4c61d6262ceb131c71898d38c4c79b6264cd3132269899034c4c79a6264ccb132465899132c4cb1862654c3132861899330c4ca97626090303008181883ec0c39f60630f303127981883cc0c71d60634eb031875818f38c0c69c60640db032669819234c0c89a60650cb032665819630c0ca9860650c3030489798842bcc3a15e6150af30885798a40bcc4a05e62102f31e7d798e3ebcc69f5e644f2f3207979943abcc99d5e648eaf32e71799638bcca1c5e64ce2f32e6d799636bcca9b5e650daf33069799734bcc2255c60d2ae3029571804ab8c2245c60922e30291718048b8c4235c6151ae3088d718b44b8c5225c6390ae31a85718c42b8c8a05c64102e31e81718e40b8cb9f5c658fae3287d71973cb8cb1e5c654f2e3327571983ab8cc9c5c668dae3326d71804cb4c2a55a6112ad30295698748b4c3245a61522d30891698348b4c1245a60522d3108d698746b4c3235a6151ad31889698b44b4c5225a62512d32085698f42b4c7215a64902d32281699040b4c7a05a658fad3287d69973cb4cb1e5a654f2d3347569993ab4cc1d5a668e2d3327169844cb0c1a65860932c3029961804cb0c4a5586212ac30e9561864ab0c2a55860d2ac31291618848b0c3a45861922c3188d618b46b0c523586211ac31c89618d44b0c6225862d12c32485619142b0c7a15864902c3228161983eb0cb9f58660f2c3347561993ab0cd9c58668e2c3069d59824eacc0a7566013ab3129959884cacc3a65661932b30899598c4aacc5a5566292ab3129559884aacc6245662d22b31291598e46acc6a35664912b32289599044acc7a25663912b32885599342acc9215665d02b32c81599540acca2056668fab3327d59983eaccd1e56664f2b33875599b3aacc1a85460942a302a1518050a8c3a7546193aa30a9d51844ea8c1a7546093aa3029d518c4ca8c5a65462932a31299518e4aa8c6a5546312aa32091518f48a8c7245463522a31891519246a8c8a3546411aa31e8d519344a8c9225464512a32e85519642a8caa1546510aa33081519740a8ce1f5466cfaa3347d519c3ca8cd9e54611429306a1498250a4c0a8526014293129d49884ea4c3a7526193a930a9d49844ea4c6265262d3293149949904aa4c7a5526392a931a95499048a4c7a45263922931a91499346a4c923526451a93208d499544a4ca225264912932e85499642a4caa1526610293387d499b3ea4ce9e52670f2933679498b4ea0c527506253a83109d41874ea0c8265063d32831c99418d4ca0c925506452a832095418f4aa0c9a45064922832291419048a0cb23506551a83288d419346a0cba25065912832a89419444a0cca1506610a833481419940a0ce9f50674f283269939924c9cc8a64e64132731e9939954a9cca254e64d2a7324953996489ccaa44e651227326913997469ccb234e6551a733089399b429ccd214e6650a733881399b409ccf1f4e6612a632e9531964a98cc244c65d2263348d31994698cc234c66d1263348931994498cea14c6710a633c81319d4098cd244a66522533091299b4694cd234a6651a533a89299c4494cda24a6790a533e81299e4094ce234866d1a43348d219d4490ce224866d12433e85219e4290cfa04867902433a89199f428ccf2146619d20e72835ca0c7282dca0a72825ca087281dca147084dc21270845c2107083dc20e70835c2176e859ba156e851ba136e849ba196c861b2176c859b2156c851b21d6a871aa1b6a869aa1d68871a21b6887d9a1e668759a206487d921e648858a206288582206088d7a225e8857a265c89572245c8996a255a8916a275889962285689d5a29548a15227548a14a0668c15a30468c0da30268c05a30068c359b0c66c2d9b0a66c259b1264c45931064c3d930e64c518b1362c498b1660c55831460c4d83195ec617b195cc61731a5ac6d631a58c715b1d54c71532052c7d4b1e52c89432150c893b214ec8d33224cc912b234acd9dabb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage97 (q : ℕ) (lo : 1123153782 ≤ q) (hi : q < 1127348086) :
    Reach weight (range 132) 7 q :=
  certificate 1123153782 4194304 594 input97 (by decide +kernel) (by decide +kernel) q lo hi

private def input98 : ℕ := 0x41654e0482356b84c2254b4449e80458bc021691f91936fc87247c4045b930a25c98212e4c2867260c8b830e39c1871ae0c30d706246383005db9802cdcc0956e608a3731245b98a20dcc4906e61c83731839b9832ed8c3166c614b3630655b1822ad8c3946c6289b630c4db18a24d8c50f6c610db53066da98236d4c39a6a60cd3530e65a98b2ed4c6966a640ab531c51a98f26d4c11d68604eb430a71a18438d0c49a68628cb430e65a18f2ed0c71768640b3431c59a1912ad0c79568640a343027d99823cccc09e6661ceb330a75998a38ccc41c6662cdb33126d998c34ccc69866648bb33225d99932cccca1566648ab332255999328ccc39f64618fb230a7d91833ec8c11f64604fb230e7991863cc8c21e64630eb231675918a3ac8c71c64634e3231671918f34c8c91964640cb231e65919330c8c89864658bb230481898a3ec4c41f6261cfb13147989893cc4c71d62630eb132071898f38c4c71c62640db132469899134c4c81a6264ccb132465899530c4c0216061103030481818140c0c02060628fb03127d818c3cc0c49e6063ceb031c75818d3ac0c89c6064cdb032869819334c0c89a60658cb032a65819432c0cb9860658c3032a61819430c0c1a25e60912f30289798044bcc4a15e61d0af30c85798442bcc5a05e62502f3108179913ebcc79f5e648f2f3207979953abcca1d5e64ceaf32e71799638bcca1c5e65cdaf32c6d799536bccc1a5e65cd2f3009971854ab8c2255c60d2ae3049571814ab8c3245c61522e30891718348b8c1245c60122e3128d718846b8c3a35c6191ae31689718944b8c4225c63d0ae31c85718c42b8c9205c64102e31e8171973eb8cb1f5c654fae3287d71973cb8cb1e5c654f2e3327571983ab8cd1c5c664e2e3346d719936b8c0a65a60132d30c9569854ab4c2255a60d2ad30295698848b4c3a45a61922d30a91698348b4c1245a60522d3168d698a46b4c4a35a6211ad30e8d698c44b4c5a25a62912d32085698f42b4c6a15a64902d32281699040b4cb9f5a658fad32a7d69973cb4cb1e5a668ead3327569983ab4cd1c5a664e2d3346d69844cb0c1a65860932c3029961804cb0c4a55861d2ac30c9561854ab0c2255862922c31291618848b0c3a45861922c3168d618a46b0c7225863512c31889619242b0c8a1586410ac31e85619440b0c9a05864902c3228161983eb0cc9e5866ceac3347561993ab0cd9c586113ab3069d59824eacc0a7566013ab3149959894cacc4265661d32b30c9959854cacc625566292ab31295598c48acc5a45662922b31e8d598e46acc6a35664912b32289599044acc7a2566590ab32a85599442acc9a15665d02b32c81599540acca2056668fab3327d599a3caccc9e56670eab33675598450a8c1a85460942a302a1518050a8c4275461d3aa30c9d51854ea8c2275460d3aa3049d518c4ca8c5a65462932a31299518f4aa8c725546352aa31895519048a8c7a45463922a31a91519246a8c8a3546411aa31e8d519444a8c9a25464912a32e85519642a8caa15466102a3387d519b3ea8ce9e54670f2a33679518550a4c2285260d429304a1498150a4c028526253a93109d49874ea4c327526153a93089d498e4ca4c6a65263132931699498a4ca4c8255263d2a931c95498d4aa4c8a45264122931e91498e48a4c6a45264d1a93248d499146a4c8235265912932a89499444a4c9a2526610a932e85499642a4cca05266102933a7d499c3ea4cd9f52674f2933879499b3ca4c6275062d3a83149d41894ea0c8265063d32831c99418d4ca0c9a5506492a83229541904aa0c7a55064d22832491419148a0cb23506551a83288d419346a0cba25065912832a89419a42a0cca1506610a833681419a40a0cca050674fa833a7941934c9cc9264e64532732099398f4c9ccb254e6552a73289539934a9ccba44e65922732a913994489cc9a44e65d1a732c8d3995469ccca24e66112733685399a429ccca14e67102733681399e3e9ccc254c65d2a633091319a4698cca34c67112633689319a4498cea14c6710a633e81319e4098cd244a6652253388d299b4694cd234a67512533889299b4494cfa14a6790a533e81299e4094ce234866d1a433a89219c4490cfa1486790a433e81219e4090cfa24667912333e8519a04288c3ba40ce902ba408e901ba404e900ba400e907b941ce506b9418e505b9414e504b9410e50a38426e10938422e1083841ee10bb742cdd0ab7428dd09b7432d90c3642ed90b3642ad90eb5438d50db543cd10eb4438d10db443ecd0f33440c90fb2442c51031442c11030446bd112f44cb912ae448b9132d44ab5122d44eb1132c450ad13ab452a9142a44ea91429474a19a30568c11a30368c09a30168c359b0c66c2d9b0a66c259b1264c45931064c3d931462c4d8b1262c59831560c5183195ec617b195cc61731b5ac696b1c58c6d631d56c715b1d54c71532052c7d4b1e52c89432150c893b214ec8d33224cc912b234acd9dabb47
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage98 (q : ℕ) (lo : 1127348086 ≤ q) (hi : q < 1131542390) :
    Reach weight (range 132) 7 q :=
  certificate 1127348086 4194304 606 input98 (by decide +kernel) (by decide +kernel) q lo hi

private def input99 : ℕ := 0x2049634118715b31026d73111a816301269943013a8d3301068572f12a6572f12a954af12a7562e13c894ad1309d42c11891f91640f886a9764691bb224a5d11d44e88f2b6847d6b120631c98614e4c0117061083830041c1841ce0c40d7060cb3730851b98228dcc3936e6208b73123db9881edcc2176c614b3630c51b18b26d8c6116c63483631a3db18b1ed8c21c6a608e353046da98934d4c41a6a61cd3530a69a98832d4c6186a638bb531a5da98f2cd4c7166a634ab532051a98d28d4c8936a60ceb430c71a18238d0c51a6861ccb431c5da18e2cd0c7956860cf333027999873accc31d66614eb330875998a38ccc41c66618e333186d998b36ccc49b66634d3331669998d32ccc61966644c3332061998f30ccc9166664ca3330e7d91863ec8c21f6460cfb23107991853cc8c61d6462ceb231475918e38c8c69c64630e3231671918e36c8c69b64640d3232665919132c8c81964650c3232661919130c8ca1764654b3230481898140c4c59f62620fb130e7d898b3cc4c61d62640e3131e71898d38c4c89b62640db132469899134c4ca9962654c3132861898440c0c1a06060903030081818c3ec0c61e6063ceb031c75818d3ac0c89c60640e303266d819036c0ca9a60650d3032c65819432c0cb9860654c303008d798244bcc0a25e6210af30c85798b40bcc5205e62502f3108179923ebcc89f5e63cfaf3247979903cbcc79e5e654eaf3287579933abccb1c5e654e2f32871799736bccb1b5e654daf33069799832bcc0265c6152ae3089571834ab8c1255c6052ae30c91718448b8c1a45c60922e30291718a46b8c4a35c6211ae30e8d718646b8c6225c62d12e31489718944b8c8215c63d0ae31c85718d42b8c9205c64502e32081718f40b8cb1f5c65cf2e32c7971953cb8cc9d5c668e2e33271719a36b8cc9b5c61132d3049969814cb4c0265a61d2ad30c9569814ab4c4245a61d22d30c91698448b4c1a45a62d1ad3128d698846b4c3a35a63112d31689698a44b4c8a15a6410ad31c85699340b4c9205a64502d3208169983eb4cb9f5a658fad3307969973cb4cd1d5a664ead33671699a38b4c3265861532c3089961834cb0c0a6586292ac3129561884ab0c3a5586192ac30a95618b48b0c5245862522c31091618748b0c324586311ac3168d618a46b0c7a25863912c31a89618c44b0c9a1586490ac32285619042b0c7a15865502c32681619240b0cc9f58660fac3327961983cb0ce1d5866ceac33475619b38b0c028566113ab3069d59824eacc0a7566013ab3149959894cacc4265661d32b30c99598c4aacc5255663522b31891598b48acc524566411ab31e8d598e46acc6a35664912b32289599044acc7a2566590ab32a85599442acc9a15665d02b32c81599540accd1f56664fab33679599a3caccc9e56670eab300a5518550a8c2285460d42a304a1518150a8c028546253aa3109d51874ea8c327546153aa3089d518d4ca8c5a65462932a32095518f4aa8c725546352aa32291519048a8c7a45463922a31a91519346a8c923546451aa3208d518f46a8caa25465112a32689519244a8cba1546590aa32a85519840a8ce9f54670faa3367d519d3ca8ce1e5466cf2a30ca1498550a4c2285260d429304a1498150a4c028526253a93109d49874ea4c327526153a931c99498d4ca4c6265262d3293229549904aa4c7a5526392a931a95499248a4c8a45264122931e91499346a4c923526451a932c89499544a4ca225264d12933085499742a4cd205266502933081499d3ea4ce1f5266cfa933a79499c3ca4c6275062d3a83149d41894ea0c8a65064132831e99418e4ca0c6a65064d2a83249541914aa0ca245064d22832491419148a0cba3506591a832a8d419446a0cc225065d12832c89419544a0cd21506650a833085419b40a0cd205066502833c7d419d3ea0c9a64e6493273229939964a9ccaa54e6512a7326953997489ccb244e655227328913998469ccba34e6591a7332893998449cce214e66d0a733485399d409cce204e66d02733c7d39984a98cca44c6612263348d31994698ce224c66d12633489319d4298cfa04c6790263349129994894ce234a66d1a533a89299c4494cfa14a6790a533e81299e4094cea3486711a43368d219d4490ce224867d0a433c85219f4090cfa2466791233408511887481dd20674815d2047480dd20274805d20074841ca0f72839ca0d72831ca0b72829ca0972859c21570851c21370849c21170841c20f70861ba176e859ba156e851ba136e869b2196c861b2176c859b2156c875aa1c6a86daa1f68879a21d68871a21b6887d9a1e668819221628818a216088182245e88d7a225e89972255c89172275a8996a255a89d6226588a15a27568a55228548a14a3a500d583b460cd182b4608d181b4604d1873361acd8633616cd8533624c988b2620c987b262ac58a31626c5893162ec18b3062ac18a30632bd8c2f632b98dad634b58e2c636b18eab638ad8eaa638a9902963ea58f29644a190a86449d90a76489991a6644999225646959b3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage99 (q : ℕ) (lo : 1131542390 ≤ q) (hi : q < 1135736694) :
    Reach weight (range 132) 7 q :=
  certificate 1131542390 4194304 615 input99 (by decide +kernel) (by decide +kernel) q lo hi

private def input100 : ℕ := 0x4d0a56a22c7af6824ca2d6423cd2d6221cfaf602691a95e26d1a85e21122d5c248ead5c26d1295c24513f22495e91248f485af6e45583323cb5892854bc80837460013a30a29c98114e4c1137061c83831239c18b18e0c0976e60cb3730055b98624dcc2926e6248b731045b98c20dcc60f6e62c6b730e59b1842ad8c4146c62c9b631649b18a24d8c60f6c614e3530271a98636d4c29b6a610db531069a98734d4c29a6a618cb531861a98d2ed4c8166a644ab532055a98d2ad4c9146a63ca353204da9843ad0c09d6861ce3430c71a18338d0c11c68604e343106da18a34d0c41a68630cb431665a18932d0c41968638c3431a61a18f2ed0c91668640b3431c59a1902ad0c99468644a3432051a19226d0c89368604fb33087999833cccc09e66600f333127599883accc39d66618eb331671998938ccc41c66630db33146d998d34ccc61a6663ccb33226199932eccca9666650b333245999942accc9956664ca3330c7d91853cc8c61d6462ceb231a71919036c8c79b64634db231e69919332c8c81964654c323286191962ec8c1a06260903130281898040c4c59f62628fb13107d89873ec4c61e62628f3132075898f3ac4c71d6263ce313226d899434c4c89a62654cb132c61899430c4c0a1606010b030881818240c0c0a0606010303187d818a3ec0c61e6062cf3032275818f3ac0c91c60644e3032071819336c0c91b60654d3032869819732c0ca9960650cb032e61819630c0ca98606011af30a89798444bcc1a25e60912f31485798942bcc4215e63102f31681798a40bcc4a05e644faf3207d798f3ebcc99e5e640f2f32675799738bccb1c5e654e2f3306d799736bccb1b5e664d2f33069799832bcc1a65c60932e3029971804cb8c3255c6152ae3069571824ab8c0a55c62122e30e91718648b8c2a45c61122e30691718248b8c5a35c6291ae3128d718846b8c3a35c6191ae31889718a44b8c8215c63d0ae31c85718d42b8c9a05c64902e32281719040b8c7a05c65cfae32c7d71983cb8cb9e5c658f2e3347571993ab8cd9c5c668e2e33271719a36b8c2265a60d32d3029969804cb4c4255a61d2ad30c9569844ab4c4a45a62122d30e91698648b4c2a45a62d1ad3148d698946b4c4235a61d1ad31c89698d44b4c6225a62d12d32485699142b4c8215a63d0ad32681699240b4c8a05a660fad32e7d69983cb4cb9e5a668ead33671699a38b4c0275861d32c30c9961854cb0c1a65860932c30299618b4ab0c525586252ac3109561864ab0c5a45862922c31291618848b0c3a4586391ac31a8d618c46b0c5a3586291ac32089618f44b0c7225863512c32685619242b0c8a15865902c32a81619340b0cc9f58660fac3327961983cb0ce1d5866ceac33475619b38b0c028566153ab3089d59834eacc127566053ab3009d598b4cacc5265662532b3109959874cacc725566352ab31895598b4aacc5255663922b31a91598c48acc5a4566451ab3208d598f46acc723566351ab32689599244acc8a25664112b31e89599742accb21566550ab32885599740accb205665502b3367d599a3eaccc9f5666cf2b33479599c3aacc0295461542a308a1518350a8c1285460542a300a151894ea8c4275461d3aa30c9d51854ea8c7265463532a31899518b4ca8c526546412aa31e95518e4aa8c6a55464522a32091518f48a8c7245463522a3268d519246a8c8a3546411aa32c89519544a8ca225464d12a33085519742a8cc2054674faa3387d519b3ea8ce9e54670f2a33679518750a4c32852615429308a1498350a4c128526054293169d498a4ea4c4a7526213a930e9d49864ea4c726526353293189949924aa4c8a5526412a931e95498e4aa4c9245264522932091498f48a4ca235264d1a93248d499146a4cba25265912932a89499444a4cc215266902933281499840a4ce9f52670fa933a79499c3ca4c6a7506313a83169d418a4ea0c9265064532832099418f4ca0c9a5506492a832295419448a0c9a45064922832e8d419646a0caa3506511a833089419744a0cd21506650a833881419b40a0cd2050678fa83289939934c9cc9264e64532732e9539964a9ccaa54e6512a732e913996489ccaa44e6512273308d3997469ccd224e66512733089399c429ccda14e6690a733a81399c409ccda04e678fa73329531984a98cca44c6612263368d319a4698cca34c67112633689319d4298cfa04c67902633691299a4894cca44a6711a53368d299d4494ce224a67d0a533c85299f4094cea3486711a43368d219d4490cfa1486790a433e89199e448cd02144625d2087481dd20674815d2047480dd20274805d20074841ca0f72839ca0d72831ca0b72829ca1670855c2147084dc21270845c2107083dc2186e85dba166e855ba146e869b2196c861b2176c859b21e6a875aa1c6a86daa1f68879a21d68871a21f668799a20648858a20628858220608917a235e8897a265c89572245c89d6a265a8956a27588996229568a15a27568a55228548a14a3a502d58035610d183b460cd182b4608d181b461ecd873361acd8633616cd8932622c98ab1628c589b162ec18b3062ac18caf630bd8dad634b58e2c636b18eab638ad8eaa638a9902963ea59128642a191276489991a6644999225646959b3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage100 (q : ℕ) (lo : 1135736694 ≤ q) (hi : q < 1139930998) :
    Reach weight (range 132) 7 q :=
  certificate 1135736694 4194304 637 input100 (by decide +kernel) (by decide +kernel) q lo hi

private def input101 : ℕ := 0x188d3b4106994331126d6b113a8923112c755b012e6172f1346d62e10c9d5ae1307962d13a815ac1448d3ac12c5e011a3afc8c207c42d3bd21a99e91052ec86ae6e431737218c9990118e4c30b7261453930229c98412e4c014706188b830241c18a1ce0c50d706186b830659b9822cdcc0166e62893730e49b98722dcc6106e6306b730261b1872ed8c2976c610bb630a55b18a28d8c7116c6288b631a41b18c1ed8c29c6a60ce353086da98734d4c4996a620cb531661a98a30d4c8176a63cbb532255a9902ad4c7956a648a3532051a98638d0c11c68604e343086da18b34d0c41a68630cb431665a18a32d0c71868630c3432459a1902cd0c7966863cab432251a19226d0c21f66604fb330a7999843cccc01e66620eb330c75998b38ccc51b66638d3331a69999032ccc79966638cb33285d99942accc995666010323107d91863ec8c29f64624f323107991873cc8c31e64634eb231875918b3ac8c51d64640e3231e71918e38c8c81b6463cdb231a6d919334c8c91a64644d3231e69919332c8cb1864654c3232c5d91952ec8c0216260d03130081898c3ec4c61e62640eb131e75898e3ac4c91c62644e3131e71899336c4c91b6264cd3132a65899730c4cb18626090b030285818042c0c3206060d03030281818040c0c61f6062cfb03147d818c3cc0c59e60644eb032671819138c0c81c6063ce303266d819136c0ca9a60650d3032669819732c0cb1960654cb032e61819630c0c1235e60d12f30489798b42bcc4a15e6190af3148179923ebcc89f5e640faf31e7d79933cbcc91e5e640f2f32a75799738bcca9c5e65cdaf33269799834bccc195e61132e3069971824cb8c0a65c61d2ae30c9571854ab8c2255c60d2ae3049571814ab8c3a45c61922e30a91718448b8c5a35c6291ae3128d718846b8c6a25c63112e31689718a44b8c8a15c6410ae31e85718d42b8c9a05c64902e3208171983eb8cb9f5c658fae3307971973cb8cd1d5c664eae33671719a38b8c2a65a61132d3049969814cb4c0265a6252ad3109569864ab4c2255a62522d31091698748b4c3245a61522d3188d698b46b4c5235a6251ad31c89698d44b4c6225a6490ad32285699042b4c7a15a65102d32681699240b4c8a05a660fad32e7d699b3ab4cd1d5a664ead3367169814eb0c0275862132c30e9961864cb0c2a65861132c30699618b4ab0c525586252ac30e95618c48b0c5a45862922c31291618848b0c723586351ac3188d618b46b0c8225863d12c31c89618d44b0c921586450ac32c81619540b0ca2058668fac3327d61983eb0cd1e58664f2c33079619c3ab0cd9d5860942b302a159864eacc2a7566113ab3069d59824eacc0a75662d32b3149959894cacc426566392ab31a95598c4aacc5a55663522b31891599146acc8235663d1ab31c8d599344acc9225664512b32e85599642accaa1566510ab33081599740accb205666cfab3347d599c3caccd9e56668f2b304a5518152a8c0295461942a30aa1518450a8c1a85460942a302a1518050a8c527546253aa3109d51874ea8c327546153aa31c99518d4ca8c5a6546412aa31e95518e4aa8c6a55464922a32291519048a8c7a45464d1aa3248d519146a8cba25465912a32a89519444a8c9a2546610aa32e85519a40a8cca05466102a33a7d519c3ea8cd9f54674f2a33879518850a4c3a85261942930aa1498450a4c1a85262d3a93129d49884ea4c3a75263d32931c99498d4ca4c626526492a93229549904aa4c7a55264d22932491499148a4c7a4526551a93288d499346a4c9235265d12932c89499544a4ca22526650a933085499a40a4cca05266102933a7d499c3ea4ce9e526393a831a9d418c4ea0c5a7506293a83249941914ca0c8265063d3283289541934aa0c9255065922832a91419448a0c9a45064922832e8d419646a0caa3506511a833089419744a0cd21506650a833881419b40a0cd2050678fa83289939934c9cc9264e65d2a732c9539954a9cca254e65d22732c913995489cca244e6611a7334893999449ccc224e6710a733685399d409cce204e678fa73329531984a98cd244c66522633091319b4698cd234c6651a633a89319c4498cda24c6790a633a85319f4098cf204c66d2253349129994894cea34a6711a53368d299d4494cfa14a6790a533a8d219c4690cda34867512433e85219e4290cfa24667912334085118974821d20774819d20574811d20374809d20174801d21172841ca0f72839ca0d72831ca0b72829ca1770859c21570851c21370849c21170841c20f70861ba176e859ba156e851ba1a6c865b2186c85db21e6a875aa1c6a86daa1f68879a21d68871a21f668799a21648819221628818a22608858220608957a245e88d7a225e89d72265c89572275a8996a285889d6229568a15a27568a55228548a14a3a504d580b5600d5843460ed1833460ad18234620cd87b361ccd86b3618cd85b3626c98932622c98b3162ac58a31626c58bb062cc18ab0632bd8d2e636b58d2d638b18dac63aad8e2b63ca98eaa638a9902963ea59128642a191a76449d9226646999126648959b3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage101 (q : ℕ) (lo : 1139930998 ≤ q) (hi : q < 1144125302) :
    Reach weight (range 132) 7 q :=
  certificate 1139930998 4194304 622 input101 (by decide +kernel) (by decide +kernel) q lo hi

private def input102 : ℕ := 0x4cc1c7a2390267024cf29682204b2662492a664250b2d622211ac602352aa602493a96026d0296025d1a86020d22d5c24d2aa5823c8432186a110e410086a57e4392be23085f11b3ef48728784553bc222a5d90d5ee08d2a7046d5b6234b1a91660cc8caf6440023a30039c98218e4c08c726185b930c29c98326e0c3127060c93830a45c18720e0c40f7061c7b830a3dc18a1ae0c58c7060ca3731249b98b22dcc2176c61cb3631651b18928d8c4146c6309b63164db18a26d8c6916c6347b630675a9813ad4c11c6a604e3531469a98834d4c31a6a62ccb531c61a98d30d4c5986a628c353205da98d2ed4c7166a644ab532051a98f28d4c01e68618eb430675a1813ad0c41c6861ce3430a71a18836d0c51a6862ccb431465a18c30d0c91768648b3432251a1823eccc09f66614f333087999833cccc11e6662ceb33147599883accc31d66630e3331671998d36ccc59b66628db332069998f34ccc71a66634d3331a65999330ccc81866654bb33285d99932eccca9666650ab330081918a3ec8c41f64618fb230a7d918b3cc8c49e64638eb231a75918c3ac8c59d64640e3231e71918d38c8c81b64638db232669919134c8c81a6464ccb232265919730c8cb1864654c3232861919330c8cb17646050b130085898440c4c1a06260903130281898040c4c61f62628fb131c75899138c4c79c6264cdb13246d899534c4ca1a6264cd3132e65899432c4cb98626110b030285818042c0c2206060d03030281818d3ec0c61f6062cfb031c7981923ac0c89d60640eb031e75819338c0c89c60650db03266d819236c0cb9a60654d3032869819632c0ca196065cc303068d798246bcc0a35e6011af30c89798544bcc2225e60912f30289798b42bcc4a15e61d0af31881798b40bcc5205e64cfaf3227d79903ebcc99e5e644f2f32c7579953abcca1d5e664d2f3306979844cb8c1a65c60532e3009971884ab8c3a55c6152ae3089571834ab8c4a45c61d22e30a91718448b8c5a35c6291ae3128d718846b8c7225c63512e31889718b44b8c8a15c6410ae31e85719340b8c9205c64502e33079719a3ab8cc9d5c66ce2e3347171864cb4c2a65a61132d3069969824cb4c0a65a60132d3129569884ab4c3a55a6192ad30a95698a48b4c4a45a62122d30e91698648b4c5a35a6291ad31c89698d44b4c6225a64d0ad32485699142b4c8215a63d0ad32881699340b4c9205a660fad3327969983cb4cd9d5a668ead33275699b38b4c127586053ac3129961884cb0c3a65861932c30a9961844cb0c6255862d2ac3149561894ab0c4255863122c31691618a48b0c4a4586351ac3188d619144b0c8225863d12c31a89619442b0c9a1586490ac32e81619640b0caa05865102c3347d61993eb0cc1f58668f2c33279619c3ab0cd9d5860d42b304a1598150acc0285661d3ab30c9d59854eacc2275660d3ab3049d59814eacc6265662d32b3149959894cacc426566392ab31a95598c4aacc7a45663522b31891599246acc8a3566411ab31e8d599344acc9225664512b32e85599642accaa1566510ab33081599740acce1f5666cfab3347d599c3caccd9e5660d4aa304a5518152a8c0295461d42a30ca1518550a8c2285460d42a304a1518150a8c5a7546293aa3129d51884ea8c3a7546193aa31c99518d4ca8c626546492aa3229551904aa8c7a5546392aa32491519148a8c8245463d22a3288d519346a8c923546451aa32e89519644a8caa25465112a33085519a40a8cca05466102a33a7d519c3ea8ce9e54670f2a312a1498850a4c3a85261942930aa1498450a4c6275262d3a93149d49894ea4c4275261d3a932099498f4ca4c726526353293249549914aa4c8255263d2a932691499248a4c8a45264122931e91499646a4caa3526511a93268d499744a4cb225265512932889499942a4cc215266902933281499d3ea4ce9e526393a831a9d418c4ea0c5a75064d3283249941914ca0c8265063d32832a9541944aa0c9a5506492a832c91419548a0ca245064d22832e8d419646a0caa35066112833685419a42a0cca15067102833681419e3ea0cb264e6553273289939934c9cc9264e65d2a732c9539954a9cca254e65d22732c913995489ccca34e6611a7334893999449ccea14e6710a733685399d409cce204e6692a63329531984a98cd244c66522633091319c4698cda34c6691a633a89319c4498cda24c67d0a633c85319f4098cf204c67122533691299a4894cea34a6711a53368d299d4494cfa14a6790a533a8d219c4690cf224867512433e85219e4290cfa24667912334085118a74825d2087481dd20674815d2047480dd20274805d20074849ca1172841ca0f72839ca0d72831ca0b7285dc21670855c2147084dc21270845c2196e861ba176e859ba156e851ba1a6c865b2186c87daa1e6a875aa1c6a87da21e68875a21f668799a21648819221628818a22608858220608957a245e88d7a225e89d72265c89572275a8996a285889d622a568a55a285689d5a29548a1523a506d58135602d58035610d183b460cd182b4608d188b3620cd87b361ccd86b3618cd89b2624c98b3162ac58a31626c58bb062cc18ab0632bd8d2e636b58d2d638b18eab638ad8faa63ca98eaa640a591a8644a192276469d91276489991a6648959b3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage102 (q : ℕ) (lo : 1144125302 ≤ q) (hi : q < 1148319606) :
    Reach weight (range 132) 7 q :=
  certificate 1144125302 4194304 641 input102 (by decide +kernel) (by decide +kernel) q lo hi

private def input103 : ℕ := 0xb9d4ed444264ed043a752c84c1a54c44fa050c0499e5abc491e5ab847a358b8469586440d4122a6a01173cfc8aa27c4317b8230bda1030ce8c0867460473930e2dc98616e4c30a7261093830249c18222e0c3166e614b3730255b98626dcc4126e6248b73183db98132d8c2986c604c3630e5db18a2cd8c4966c61cb3631055b18a28d8c4946c620a3630e51b18c26d8c5936c63893631a49b18c22d8c70f6c61ce3530c71a98338d4c09c6a624db530a6da98834d4c6196a62ccb531465a98c30d4c7976a638bb531e59a99328d4c9146a644a3532051a99226d4c01f68618eb430675a1813ad0c31c68614e343126da18836d0c31b68634cb431865a19030d0c69868648bb432459a1912cd0c99568644a3430c7d99853eccc21f6661cf3330c7999853cccc21e66608f3331675998a3accc49d66630e3331671998a38ccc71b66634db332069998f34ccc79966648c3332261999030cccb1766654bb33285d99932eccca1666650ab330481918040c8c59f64628fb23107d91873ec8c31f6462cf323147991893cc8c39e64630eb232071918f38c8c69c64648db23226d918f36c8c89a64650cb232665919730c8ca18646090b130085898340c4c1206260503130081898c3ec4c59f62628fb131c79898c3cc4c89d62640eb131e75899338c4c89c62640e313246d899136c4ca9a62650d3132669899732c4ca196265cc3130885818242c0c0216062103030e81818640c0c2a06061103031a7d818c3ec0c61e60644eb032075818f3ac0c99c6064cdb032c69819534c0ca1a6065ccb032c65818048bcc2235e60d1af3048d798146bcc0235e61912f30a89798344bcc1225e62d0af31485798942bcc4215e63102f31681798a40bcc99f5e644faf3287979923cbccb9d5e660e2f32e71799934bccc1a5e61532e3089971834cb8c0a65c60132e3109571874ab8c3255c6152ae30895718a48b8c4a45c62122e30e91718648b8c2a45c6311ae3168d718946b8c7225c63512e32485719142b8c8215c63d0ae32681719240b8c8a05c660fae32e7d71983cb8cd9d5c668eae33275719b38b8c3265a61532d3089969824cb4c0a65a6292ad3109569874ab4c3255a62d22d31491698948b4c4245a61d22d31a8d698c46b4c5235a63d12d31c89698d44b4c9a15a6490ad32285699042b4caa05a65102d3268169993eb4cc1f5a664f2d33079699c3ab4cd1d5a66ce2d3069d61824eb0c0a7586013ac3129961884cb0c3a65861932c30a99618c4ab0c5a5586292ac31295618c48b0c5a45862922c31e8d618e46b0c6a3586311ac32489619144b0c8225863d12c32a85619442b0c9a1586490ac32e81619640b0caa05865102c3347d61993eb0cd1e58664f2c33875619b3ab0c2285660d42b304a1598150acc028566213ab30e9d59864eacc2a7566113ab3069d59824eacc0a75663132b31699598a4cacc4a6566392ab31a95598c4aacc8245663d22b31c91598d48acc923566451ab3208d598f46acca225664d12b32489599742accb21566550ab33081599c3eaccd9f56674f2b33879599b3cacc2295460d4aa304a5518152a8c0295462142a30ea1518650a8c2285462d3aa3149d51894ea8c4275461d3aa32099518f4ca8c7265463532a3189951924aa8c8a5546412aa31e95519348a8c9245464522a32091518f48a8caa3546511aa3268d519246a8cba25465912a32a89519444a8cca1546610aa33481519940a8ce9f54670faa33a79518950a4c4285261d42930ca1498550a4c6275262d3a93149d49894ea4c8265263d32931c99498d4ca4c9a5526492a93229549904aa4c7a55264d22932491499148a4cb23526511a93268d499744a4cb225265512933485499942a4cc215266d02933481499940a4ce9f52674f2931c9d418d4ea0c6275064d3283249941914ca0c8265063d32832c9541954aa0ca255064d2a832e91419648a0caa45065122832e8d419646a0caa35066512833089419b42a0cd21506650a833a81419c40a0cda050678fa832c9939954c9cca264e64d32732e9539964a9ccaa54e66122732e913996489ccca34e6611a7334893999449ccea14e6710a733685399d409ccd254c6652a633095319a4898cca44c6711a63368d319a4698cea24c67112633689319f4298cf214c67d02633c81319c4894cda44a66922533a8d299c4694cf224a67512533e85299e4294cea3486711a433e89219e4490cfa14867d12333c8919a0428cd0214462dd20a74825d2087481dd20674815d2047480dd20274805d20074849ca1172841ca0f72839ca0d72831ca1770859c21570851c21370849c21170865ba186e85dba166e855ba1b6c869b2196c861b21f6a879aa1d6a871aa1f68879a21d688819a1f668799a21648819222628858a206288982216088182255e8917a235e8897a275c89972275a8996a285889d622a568a55a285689d5a29548a1523a506d58135602d58035612d1843460ed1833460ad188b3620cd87b361ccd86b3628c989b2624c98b3162ac58a3162ec18b3062ac18d2f634b98dad634b58eac638b18f2b63aad8e2b63ea98f2a63aa99029646a191286489d91a76449d9226646999b3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage103 (q : ℕ) (lo : 1148319606 ≤ q) (hi : q < 1152513910) :
    Reach weight (range 132) 7 q :=
  certificate 1148319606 4194304 628 input103 (by decide +kernel) (by decide +kernel) q lo hi

private def input104 : ℕ := 0x286d436104597b51207153410c99433102816321166d6b1128756b0140912b011e8572f1109562f11a5219123b0088a37e468f3f2347df11052f08aac6e47d5b5224c5992750cc8fae624184b930055c18328e0c1147060c93831045c18030dcc3966e610b3730659b98428dcc6126e6387b731a3db98332d8c0996c610c363125db1852ed8c4166c628ab631055b1872ad8c7136c62c9b630275a98838d4c39c6a624db530e6da98c34d4c59a6a628d3531865a98b32d4c7976a644b3532255a99328d4c9146a600fb430c75a1853ad0c09d68624e3430a71a18b36d0c41b68630d3431669a18a34d0c69968630cb431c61a1932ed0c91768640bb432659a1922cd0c8966864cab430c7d99853eccc21f6660cfb33027d99843cccc19e6662ceb331275998c38ccc59c66638db332069998f34ccc69a66648cb331e65999230cccb1766650bb332855998340c8c0206462cfb23147d91893ec8c41f6461cfb231679918a3cc8c49e64640eb231c75918d3ac8c61d64644e3232071918f38c8c91b6463cdb232869919334c8c89a64654cb232e61919630c8c221626090b130085898740c4c3206261103130481898e3ec4c61f6262cfb13147d898e3cc4c69e62630f313167989923ac4c89d6263ceb132671899238c4ca1b6264cdb132a69899434c4cb9962658cb132a65899432c4cb98626110b030685818242c0c0a1606010b031281818840c0c3a06061903030a81818440c0c71f6063cf3031c79818d3cc0c99d60648eb03227581903ac0ca1c6064ce3032471819636c0ca9b6064cdb032c69819434c0cb9960658cb032a65818048bcc2a35e6111af3068d798246bcc0a35e62112f30e89798644bcc2a25e61112f31885798942bcc7205e650faf3227d79923cbccb1d5e654eaf33071799936bccc9a5e61932e30a9971844cb8c1a65c60932e3029971804cb8c4a55c6212ae30e9571864ab8c2a55c62d22e31491718948b8c4245c61d22e30c91718c46b8c5235c6251ae31c89718d44b8c6225c64d0ae32485719142b8c8215c63d0ae32881719340b8cc1f5c664f2e33079719b3ab8cd1d5c664eae3367171804eb4c4265a61d32d30c9969854cb4c1a65a62d2ad3149569894ab4c4255a61d2ad30c95698b48b4c5245a62522d31091698748b4c7235a6351ad3188d698b46b4c5235a64112d31e89698e44b4c6a25a64d0ad32485699142b4cb205a65502d32881699340b4cc9f5a660fad3347969993cb4cc1e5a670ead33675699b38b4c2275860d3ac3049d61814eb0c0275862932c3129961884cb0c3a65861932c30a99618c4ab0c5a5586292ac31295618e48b0c6a45863122c31691618a48b0c7a3586391ac31a8d619244b0c8a25864112c31e89619642b0caa1586510ac32685619640b0caa05865102c3347d61993eb0cd9e58668f2c33279619c3ab0cd9d586014ab308a1598350acc1285660542b300a159894eacc4275661d3ab30a9d59844eacc6265662932b32095598e4aacc6a55664122b31e91598e48acc6a45664d1ab3248d599146acc8235663d1ab32a89599444acc9a25664912b32e85599642accaa15666102b3387d599b3eacce9e56670f2b33679598552a8c2295460d4aa304a5518152a8c0295462542a310a1518750a8c3285461542a308a1518c4ea8c5a7546293aa3129d51884ea8c8265463d32a31c99518d4ca8c9a5546492aa3229551904aa8c7a55464d22a32491519148a8c824546591aa32a8d519446a8c9a35465d12a32c89519544a8ca22546650aa33085519a40a8cca054674faa33a79518a50a4c4a85262142930ea1498650a4c6275262d3a93149d49894ea4c8a65264132931e99498e4ca4c6a65264d2a93249549914aa4c8255265122932691499248a4c8a45265d1a932c8d499546a4ca235265d12932c89499544a4cd21526650a933085499b40a4cd205266502933c7d499d3ea4c8275063d3a831c9d418d4ea0c6275064d3283249941914ca0cba5506592a832a9541944aa0c9a55065d22832c91419548a0ca24506611a832e8d419646a0cca25066112833885419b42a0cd215067502833881419b40a0cf1f5065d32732c9939954c9cca264e64d32732e9539964a9ccaa54e66122732e91399a469ccca34e6611a733689399a449ccca24e6750a733885399b429ccea04e6692a633295319a4898cca44c6711a63368d319d4498ce224c67d0a633c85319f4098cf204c67122533691299d4694ce234a67d12533c89299f4294cea34867d12433c89219f448ccf22466810a334085118b74829d20974821d20774819d20574811d20374809d2017484dca1272845ca107283dca0e72835ca0c7285dc21670855c2147084dc21270869ba196e861ba176e859ba156e86db21a6c865b2186c87daa1e6a875aa1f68879a21d688819a1f668799a21648819222628858a20628898221608957a245e88d7a275c89972285a89d6a265a8a16227588a95a29568a15a29548e94235606d58135602d58035614d184b4610d183b460cd188b3620cd87b361ccd86b3628c989b2624c98bb162cc58ab1628c58bb062cc18d2f634b98dad63ab18e2c63ead8f2b63aad8faa63ca98eaa642a59029648a191a8644a192276469d912764a999226646999b3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage104 (q : ℕ) (lo : 1152513910 ≤ q) (hi : q < 1156708214) :
    Reach weight (range 132) 7 q :=
  certificate 1152513910 4194304 637 input104 (by decide +kernel) (by decide +kernel) q lo hi

private def input105 : ℕ := 0x10d64d048a154c84c9f50c8479a5cc44ba34ec4489b5cc0412854b84da554ac4fa254ac459c84440bc222872011248fc8a267a45d23d23c81e91052f084ac724556b6236b5a1195ecc8d30644a553024eb171010ce8c2057461473930435c98718e4c28c7261c5393005dc1822ae0c0947061c8b831439c18b1ae0c0186e608bb730e59b9842cdcc3156e62493731845b98d1cdcc09a6c610cb630665b18132d8c3186c608c363105db1872ed8c5966c628a3631c4db18e24d8c6926c6408b631e45b1853ad4c21d6a608eb530275a98738d4c29c6a628db53126da98836d4c49a6a634cb531665a98f30d4c6986a648bb531e5da9912cd4c9956a64ca3532451a99128d4c09f68600fb430279a1803cd0c31d6862ce3431471a18b36d0c51b68634d3431869a18b34d0c69868640bb432459a1942ad0c9956864ca343107d99873eccc31f66614fb33067d99813eccc49e66620f3330c7999853cccc21e6660cf3331275998e38ccc69c66630e3331671998e36ccc69b66630db332269999034ccc8996663ccb332861999330ccc91866644c3332c5d99942cccc0216461103230681918240c8c02064630fb23167d918a3ec8c59e64628f323127991903ac8c79d64648e3232071919336c8c81b64650d3232469919632c8ca196464ccb232e61919530c8ca18646110b130485898142c4c0216261d03130a81898240c4c71f62634fb13187d898e3cc4c61e62648eb132275898f3ac4c99c62648e3132271899536c4ca1b6264cdb13246d899734c4ca9a62650d3130089818642c0c221606090b030085818940c0c4206061d03030881818f3ec0c71f60634fb03187d818f3cc0c71e60648eb032275819538c0c91c6065cdb032c6d819536c0ca1b6064cdb032e69819634c0ca9a60660cb032e6581804abcc1245e60522f30c8d798546bcc2235e60d1af3048d798146bcc0235e62512f31089798744bcc2a25e61112f31a81798c40bcca1f5e648faf32c7979953cbcca1e5e660eaf32e7579963abccc1c5e664daf3306d799934bcc0275c61932e30a9971844cb8c1a65c60932e30299718a4ab8c4a55c6212ae30e9571864ab8c2a55c62d22e31491718948b8c4245c61d22e31a8d718b46b8c5235c63d12e31c89718d44b8c9a15c6490ae32285719042b8cb205c65502e32881719340b8cc9f5c664f2e33875719b3ab8cd1d5c66ce2e3009d69884cb4c3265a61532d3089969834cb4c5a55a6292ad3129569884ab4c3a55a63122d31691698a48b4c4245a6391ad31a8d698c46b4c8a25a64112d31e89698e44b4c6a25a6510ad32685699242b4c8a15a65d02d32c81699540b4ca205a64d02d3347d69993eb4cc1f5a668f2d33279699c3ab4c028586153ac3089d61834eb0c127586053ac3009d618b4cb0c5265862532c3109961874cb0c326586352ac31895618b4ab0c7245863522c31891618b48b0c8235863d1ac31c8d618d46b0c9a25864912c32289619044b0c7a25865d0ac32c85619542b0ca215865d02c32c81619540b0cd9f58668fac3327d619b3cb0cd1e58664f2c33875618052acc2a85661142b306a1598250acc0a85660142b3129d59884eacc3a7566193ab30a9d598e4cacc6265662d32b3149959904aacc7a5566392ab31a95599148acc8245663d22b31c91598d48acc9a3566491ab3228d599046accb225665512b32889599344accc215665d0ab32c85599940accc2056674fab3387d599b3eacce9e56670f2b33679598652a8c2a9546114aa306a5518252a8c0a9546014aa312a1518850a8c3a85461942a30aa1518c4ea8c5a7546293aa3129d51914ca8c8265463d32a31c99518d4ca8c9a5546492aa3229551904aa8c7a55464d22a32491519148a8cb23546551aa3288d519346a8cba25465912a32a89519a42a8cca1546610aa33681519a40a8cca054674faa33a79518b50a4c52852625429310a1498750a4c328526313a93169d498a4ea4c9265264532932099498f4ca4c7265264d2a93249549914aa4ca245264d22932491499746a4cb23526551a93288d499844a4cba2526690a933285499c40a4cda05266902933c7d49904ea0c7a7506393a831a9d41944ca0c9a6506493283229941974aa0cb25506552a832895419748a0cb245065522832891419846a0cba35066912833289419844a0ce215066d0a833485419d40a0ce205066d02833c7d41974c9ccb264e6553273289939984a9ccba54e66122732e91399a469ccca34e6611a733689399a449ccca24e6750a733885399e409ccea04e6692a633295319b4898cd244c66522633a8d319c4698cda34c67512633889319f4298cf214c67d02633a91299c4894cda44a6751a533e89299e4494cea34867d12433c89219f448cd021466810a2318e905ba414e904ba410e903ba40ce902ba408e901ba404e909b9424e508b9420e507b941ce506b942ee10b3842ae10a38426e10d37432dd0c3742edd0e36436d90d36432d90c3643ed50f3543ad50fb443cd1103343ecd10b2440c91131442c51031446c11130442c1132f44abd122f446bd13ae44cb9142d44eb5142c44eb1152b452ad142b452a902b5608d581b5604d580b5600d58534612d1843460ed18334622cd883361ecd8733628c989b2624c98bb162cc58ab162ec18b30634bd8dae634b98e2d636b58eac638b18fab63cad8eab63ea98f2a63aa990a9640a59228646a191286489d91a764a999226646999b3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage105 (q : ℕ) (lo : 1156708214 ≤ q) (hi : q < 1160902518) :
    Reach weight (range 132) 7 q :=
  certificate 1156708214 4194304 656 input105 (by decide +kernel) (by decide +kernel) q lo hi

private def input106 : ℕ := 0x1f58d046a054d0411562c8441e5ac8442552c8479860c449185ec4441a5cc44d9c54c049205abc51234abc432956b84f244cb851234cb447a180468f3f23475f9164ef085aa7647133a22ab9b1145cd88caf68481633250a981265abc82867460433a30615d18308e8c1907261473930639c9821ce4c28d7260c6b931031c98518e4c50b726185b93005dc1812ce0c4927061893830e41c1871ee0c60e7062873830861b98030dcc4176e610bb731259b9852cdcc2166e624a3731051b98628dcc6136e6388b731c41b98234d8c2996c60ccb630465b18132d8c2986c60cc3630261b18b2ed8c3976c62cb3631459b18c2ad8c5956c630a3631651b18a28d8c6936c6309b632045b1803cd4c31d6a614eb530675a98838d4c29c6a628db53126da98636d4c61a6a62cd3531469a98c32d4c5996a640c3531a61a9922ed4c8976a640bb531e5da9932cd4c9956a644ab532651a99228d4c19f68604fb430879a1823cd0c09e68620eb430c75a18b38d0c49c68630db43146da18936d0c71a68634d3431869a19130d0c91668650ab432655a1922ad0c41f6661cfb330c7d99853eccc49e66614f3331875998b3accc51d66634e3331e6d998e36ccc69b66648d3332269999034ccc99966648cb332861999330ccc91866658bb33285d998142c8c0216461503230481918140c8c61f6462cfb23147d91893ec8c59e64628f3232075918f3ac8c71d64648e3232271918f38c8c99b64648db232a69919334c8cb1964654cb232865919332c8cb9864654c3230485898142c4c0216262103130881898d3ec4c61f6263cf313267589923ac4c89d62640eb131e75899438c4c91c62658db132a6d899336c4cb9a62658d3132a69899434c4cb196260113030e85818642c0c2a1606110b030685818142c0c5206062503030e81818f3ec0c71f60640f3031c7981933ac0c91d60644eb032c71819438c0c99c6065cdb032a6d819832c0c0a55e60d22f30491798148bcc0245e6191af30a8d798446bcc1235e6051af31289798844bcc2a25e6390af31885798b42bcc5215e64102f31e81798e40bcc6a05e658faf32a7d79943ebcc99f5e658f2f32a7979943cbcc99e5e65ceaf33271799838bccd1b5e664daf3326979804eb8c4265c61d32e30c9971854cb8c2265c60d32e3049971814cb8c5a55c6292ae3129571884ab8c3a55c6192ae31691718a48b8c4a45c62122e30e91718e46b8c6a35c6311ae3168d718a46b8c8225c63d12e31c89718d44b8c9a15c6490ae32285719640b8caa05c65102e3327d71983eb8cd1e5c664f2e33079719c3ab8cd9d5c66ce2e3069d69824eb4c0a75a62532d3109969864cb4c2a65a61132d31895698a4ab4c4a55a6212ad31891698b48b4c5245a62522d31c8d698d46b4c6235a64512d32089698f44b4c7225a6510ad32685699242b4cba05a65902d32a81699440b4cd1f5a664fad3307d699a3cb4cc9e5a670ead33675698150b0c028586193ac30a9d61844eb0c1a7586093ac3029d61804eb0c5a65862932c3129961884cb0c3a6586392ac31a95618c4ab0c5a5586292ac31c91618d48b0c624586451ac3208d618f46b0c723586351ac32689619244b0c8a25864112c32e85619642b0caa1586510ac32e81619640b0cd9f58668fac3327d619c3cb0cd9e58668f2c33875618054acc0a9566014ab30ca1598550acc2285660942b302a1598050acc527566253ab3109d59874eacc327566153ab31c99598d4cacc6265662d32b3229559904aacc7a5566392ab31a95599248acc8a45664122b31e91599346acc923566451ab32c89599544acca225664d12b33085599742accca05666102b33a7d599c3eaccd9f56674f2b33879598652a8c2a9546114aa306a5518152a8c5285462542a310a1518750a8c2a8546313aa3169d518a4ea8c4a75464532a32099518f4ca8c7265463532a3269551924aa8c8a55465122a32691519248a8c8a45465d1aa32c8d519546a8ca235466112a32e89519644a8cd21546650aa33085519b40a8cd205466502a33c7d519d3ea8c5a852629429312a1498850a4c3a8526393a931a9d498c4ea4c5a7526493293229949904ca4c7a6526512a93269549924aa4c8a55265522932891499348a4cba3526591a932a8d499446a4cc225265d12933485499942a4ce205266d02933481499e3ea4c8a7506413a831e9d418e4ea0c6a7506513283269941924ca0cba5506592a832a9541944aa0cba45065922832a91419448a0cc235066912833289419844a0ce215066d0a833a81419c40a0cf1f5065d32732c9939954c9cca264e6612a732e953998489ccd234e6651a733889399b449ccd224e6750a733885399f409ccf204e66d2a63349531994a98cda44c66922633a8d319c4698cda34c67512633e85319e4298cea44a67122533691299d4694cfa24a67912533c8d219d4690cfa24867912434085198c7482dd20a74825d2087481dd20674815d2047484dca1272845ca107283dca0e72835ca187085dc21670855c2147084dc21a6e865ba186e85dba1c6c86db21a6c865b2186c87daa1e6a875aa1f68879a220668859220648898a216288d82226088582265e8957a245e88d7a285c89d72265c8a16a275a8a562285889d622a568a55a28568a552056ac11ab036ac09ab016ac01ab0b68c29a30968c21a30768c459b1066c3d9b0e66c55931464c4d931264c5d8b1662c558b1860c5d831a5ec6d731a5cc716b1b5ac75631c58c7d5b1e56c755b1f54c79532152c91432350c8943244ec8d3b254cc9133234ccdddb3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage106 (q : ℕ) (lo : 1160902518 ≤ q) (hi : q < 1165096822) :
    Reach weight (range 132) 7 q :=
  certificate 1160902518 4194304 669 input106 (by decide +kernel) (by decide +kernel) q lo hi

private def input107 : ℕ := 0x2ce2a6c25d0256c21c6b26625d0296627d12464268e2a622691286223d02e6021d42a602510ad5e24922b5c2113ac5a2511ac5a2651ab582912a854234dc222266110d4ef889a47c46cfbe23c85e90e54ec85b0704596362002dd18212e8c006746285b930055c18c1ae0c2176e624a3731c49b98d22dcc70f6e610d3630069b18532d8c1196c604cb631061b18530d8c1986c62cbb63145db18b2cd8c5166c624b3631855b1892ad8c6146c6349b631e49b19022d8c09f6a608f3530079a9863ad4c29d6a60ceb530e71a98936d4c39b6a630d3531669a98a34d4c6996a62ccb532061a98f30d4c7186a634c353245da9942ad4c9946a60cfb43047da1803ed0c31d6862cdb432065a18f32d0c69968644c3431e61a1932ed0c9176864cb3432855a18040ccc49f66620fb330a7d99893cccc29e66634eb331675998a3accc69c66630e3331e6d998e36ccc69b66648d3332069999332ccc91966644cb332a6199962eccca97666050b230c81918340c8c120646050323187d918b3ec8c51f64638f3231a79918b3cc8c89d64638eb231a75919338c8c89c64640e3231e71919236c8cb1a64654d3232869919632c8ca1964658c3230a85898442c4c121626050b130085898940c4c4206261503131c7d898d3ec4c61f62640f3131c7989933ac4c91d62654e313286d899336c4ca9a62660cb130489818144c0c4216061d0b030a85818442c0c1a16062903031281818840c0c3a06061903031e7d818e3ec0c69f60644f3031c79818d3cc0c99d60648eb032c71819538c0ca1c6065cdb032c6d819536c0ca1b6060d2af3029579804abcc2245e60d22f30491798148bcc0245e61d1af30a8d798446bcc1a35e6091af31489798844bcc3a25e61912f31c85798d42bcc6215e62d0af32081798e40bcca9f5e650faf3267d79973cbccb1e5e654f2f3287979983abccc9c5e660e2f3346d799936bcc1275c6053ae3109971874cb8c3265c61532e30899718b4ab8c5255c6252ae3109571874ab8c6245c62d22e31491718948b8c7235c6351ae3188d719044b8c7a25c63912e31a89719442b8c9a15c6450ae32e81719640b8ca205c668fae3327d71983eb8cd1e5c664f2e33875719b3ab8c1a75a6093ad3029d69804eb4c4a65a62132d30e9969864cb4c6255a62d2ad3149569894ab4c6a45a63122d31691698f46b4c7235a6351ad3188d699244b4c8a25a64112d31e89699642b4caa15a6510ad32685699740b4cb205a65502d32881699a3eb4cc9f5a668f2d33279699c3ab4cd9d5a60d42c304a1618150b0c028586193ac30a9d61844eb0c1a7586093ac3029d618c4cb0c5a65862932c3129961884cb0c725586352ac31895618b4ab0c7245863522c31891619246b0c8a3586411ac31e8d619344b0c9225864512c32e85619642b0caa1586510ac33081619740b0ce1f5866cfac3347d619c3cb0cd9e5860152b306a5598252acc0a9566014ab30ea1598650acc2285660d42b304a1598150acc5a7566293ab3129d59884eacc3a7566193ab31c99598c4cacc925566452ab32095598f4aacc7255664922b32291599048acc7a4566511ab3268d599246acc8a35665d12b32c89599544acca22566610ab33481599840acce9f56670fab33879598752a8c329546154aa308a5518352a8c129546054aa316a1518a50a8c4a85462142a30ea1518d4ea8c6275462d3aa3149d51924ca8c8a65464132a31e9951944aa8c9a5546492aa32295519548a8ca245464d22a32491519746a8cb23546551aa3288d519844a8cba2546690aa33285519c40a8cda05466902a33c7d518c50a4c5a852629429312a1498850a4c727526353a93189d498b4ea4c9a6526493293229949904ca4c7a6526512a93269549924aa4cb245265522932891499348a4cba3526591a932a8d499844a4cda1526690a933285499c40a4cda052678fa93229d41904ea0c7a7506393a831a9d41964ca0caa6506513283269941974aa0cb25506552a832895419748a0cb24506552283328d419846a0cd225066512833a85419c42a0cda1506750283388141974c9ccb264e6553273289939984a9ccca44e6612273348d3999469cce224e66d12733489399d429ccfa04e67902733695319a4a98cca54c67122633691319a4898cea34c6711a63368d319d4498cfa14c6790a633a91299c4894cda44a6791a533a8d299f4494cf224a67d1a433c8d219f4490cf22486810a434085198c7482dd20a74825d2087481dd20674815d2147284dca1272845ca107283dca0e72835ca187085dc21670855c2147084dc21a6e865ba186e871b21b6c869b2196c87daa1e6a87da21e688859a20668899221648819223628898a216288d82226088582265e8957a245e88d7a285c89d72285a89d6a2a588a562285889d622a568a55a28568a552056ac11ab036ac09ab016ac01ab0c68c2da30a68c25a30868c1da31166c419b0f66c399b1564c51931364c5d8b1662c558b1960c61831760c6d7b1a5ec6d731a5cc716b1b5ac79631d58c71631f56c795b1d56c81531f54c79532152c91432350c913b234ec9533244ccdddb3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage107 (q : ℕ) (lo : 1165096822 ≤ q) (hi : q < 1169291126) :
    Reach weight (range 132) 7 q :=
  certificate 1165096822 4194304 619 input107 (by decide +kernel) (by decide +kernel) q lo hi

private def input108 : ℕ := 0x1434a5b08826c5988d36b1988e44a9908e32b9889342ad889242b5809c40a980954aa978953eb5709a38b570844eb170964ead609f4ca160a144a958932f088f227842d5ba24299c9105ee08732664797b224ab9790016e8c2097460c4ba30a41c9881ce4c18e726186b93005dc1802ce0c01570604a3831449c18724e0c591706248b830e45c18c1ae0c58d70614c3731a45b98f20dcc01b6c610d3630a65b18332d8c0996c620c363145db18b2cd8c5156c638a3631a51b18c28d8c8136c64493632049b18f24d8c7916c604fb530e75a9863ad4c29d6a620e3531a69a98c34d4c59a6a634cb531865a9922ed4c9956a64ca353047da1833cd0c01e68628eb430c75a18b38d0c51c68624e3431a6da18a36d0c79a6863ccb431c65a18d32d0ca9768650bb43265da18040ccc49f66620fb330e7d99863eccc29f66628f3331c75998d3accc61d66638e3331a71999036ccc79b66638db331a6d999334ccc91a66640d3332665999232ccca18666090b230285918640c8c2206460903231c7d918b3ec8c51f64638f3231a79918b3cc8c89d6464ce3232271919038c8ca1b6464cdb23246d919534c8ca1a6465ccb232c65919432c8c3a1626190b130a85898442c4c1a1626050b131281898840c4c3a0626190313207d898f3ec4c71f62640f3131e79898e3cc4c89d62658e3132671899636c4ca9b6265cd3132c69899732c4c1a26060513031285818842c0c2a1606110b031281818840c0c3a06063cfb031c7d818d3ec0c91e6063cf3032a7581933ac0cb9c60654e3032871819736c0cb1b60660d303089579834abcc1255e6052af30095798448bcc1a45e60922f30291798048bcc4235e61d1af30c8d798446bcc1a35e62d12f31489798944bcc4225e61d12f31c85798d42bcc8a05e64102f31e81798e40bcc6a05e658faf32a7d79943ebccb9e5e658f2f32a7979943cbccc1d5e668e2f33271799838bccc9b5e60d3ae3049d71804eb8c4a65c61932e30a9971844cb8c6255c62d2ae3149571894ab8c4255c63122e31691718948b8c7235c6351ae3188d719144b8c8225c63912e32a85719442b8c9a15c6490ae32e81719640b8caa05c65102e3347d71993eb8cd1e5c664f2e3387571844eb4c1a75a6093ad3029d698a4cb4c4a65a62132d30e9969864cb4c6255a62d2ad3149569894ab4c7245a63522d31691698a48b4c8235a63d1ad31c8d698d46b4c9225a64512d32089698f44b4cb215a6550ad32885699342b4cba05a65902d32a81699a3eb4cc9f5a66cf2d3347969993cb4c2285860d42c302a1618050b0c4275861d3ac30c9d61854eb0c227586093ac3029d618c4cb0c5a65862932c31299618e4ab0c6a5586312ac32091618f48b0c724586491ac3228d619046b0c7a35864d12c32489619144b0cba1586590ac32a85619442b0cc205865d02c3387d619b3eb0cd1f58670f2c33679618254acc0aa566114ab306a5598252acc0a9566014ab310a1598750acc3285661542b308a1598350acc1285662d3ab3149d59894eacc4275661d3ab31e99598e4cacc6a65663132b3249559914aacc8255663d2ab32691599248acc8a45664122b31e91599546acca235664d1ab3248d599744accb225665512b32889599942accc215666902b33281599d3eacce9e566214aa30ea5518652a8c2a9546114aa306a5518b50a8c5285462542a310a1518750a8c727546353aa3189d518b4ea8c5275464932a3229951904ca8c7a6546512aa3269551924aa8cb245465522a32891519348a8cba3546591aa32a8d519446a8cc22546690aa33285519c40a8cda05466902a33c7d518c50a4c5a852629429312a1498e4ea4c6a7526313a93269949924ca4c8a65264132931e9949964aa4caa5526512a932695499748a4cb245265522932891499348a4cba3526591a932a8d499944a4cc225266d0a933485499942a4cea05267102933681499e3ea4c927506453a83209d418f4ea0cb26506553283289941934ca0cba5506592a832a95419848a0cba4506592283328d419846a0cd225066512833a85419c42a0cda15067502832e9939964c9ccaa64e6652a7330953999489ccc244e66d1a73348d3999469cce224e66d12733a85399f409ccf204e6712a633695319a4a98ce244c66d22633a8d319c4698cf224c67512633e85319d4894ce244a6791a533e89299e4494d0214a67d1a433c8d219f4490cf22486810a434085198676835d20c7482dd20a74825d2087481dd20674815d2147284dca1272845ca107283dca0e72861c21770859c21570851c21b6e869ba196e861ba1d6c871b21b6c869b2196c87daa1e6a87da21e688859a20668899221648819223628898a216288d8222608997a255e8917a285c89d72285a89d6a2a588a562285889d622a568a55a28568a552066ac15ab046ac0dab026ac05ab006ac31a30b68c29a30968c21a30768c499b1166c419b0f66c59931564c51931364c5d8b1662c558b1960c61831760c6d7b1a5ec6d731a5cc716b1f58c79631d58c7d5b1e56c81531f54c79532152c91432350c953b244ec8d3b254ccdddb3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage108 (q : ℕ) (lo : 1169291126 ≤ q) (hi : q < 1173485430) :
    Reach weight (range 132) 7 q :=
  certificate 1169291126 4194304 617 input108 (by decide +kernel) (by decide +kernel) q lo hi

private def input109 : ℕ := 0x10517b610e994b41189543410c85731110897b01189d5b01069972f10a9572f1287d6af11a916ae1029d62e138855ae13c9142d112add90a54ec8f2474481536248a5b1195ad490ab6a4796b4248b1890412e8c1097461043a30619d18224e4c0117261483930641c9821ee4c48d726186b930e31c9802ce0c01570614a3830c4dc18a24e0c491706208b831839c18230dcc4176e61cbb731259b9872cdcc4156e6349b731849b99022dcc6916e63c8373046db18136d8c11a6c604d3630a65b18930d8c3986c614c363125db18d2cd8c5966c628ab631851b19026d8c7936c63c9363067da9813ed4c09e6a618eb531071a98d34d4c61a6a644c353245da9912ed4ca966a650ab532655a9853ed0c19f68618f3430a79a1833cd0c09e6862ceb431475a18b38d0c71b6862cdb432069a18d34d0c81968638cb432061a18f30d0ca9768650b343127d99873eccc51e66624f3331a75998c3accc81c6663ce3331c71998d38ccc91b66640db331e6d998e36ccc99a66640d3332865999332cccb9866654c3330885918342c8c2a06461103230681918240c8c69f64630fb23167d918e3cc8c69e64630f323247591913ac8c79d6464ce3232271919336c8c91b64654d3232869919632c8ca996460513131085898742c4c321626110b130685898940c4c4206261d03130c8189903ec4c79f62644f3132079898e3cc4ca1d62648eb132275899638c4cb9b62658db132a6d899436c4cc1a6265cd3133065898046c0c2226060d13030489818144c0c022606250b031085818742c0c520606250303108181913ec0c81f6063cfb032479818f3cc0cb1d60650eb032675819738c0cb1c60654e3032e6d819536c0cc1a60660cb03009979844abcc1255e6052af30095798448bcc1a45e60922f30291798946bcc4235e61d1af30a8d798446bcc5a25e62912f31289798844bcc3a25e6390af31a85798c42bcc8a05e64102f31e81798e40bcca1f5e65cf2f32a7979993abccc1d5e668e2f33271799838bccd1b5e664daf3089d71834eb8c1275c6053ae3149971894cb8c4265c61d32e30c9971854cb8c6255c62d2ae3149571894ab8c6245c62d22e31491719046b8c7a35c6391ae31a8d718c46b8c9225c64512e32089718f44b8caa15c64d0ae32e81719540b8ca205c668fae3327d719b3cb8cd1e5c664f2e33875719b3ab8c0285a6153ad3089d69834eb4c1275a6013ad31699698a4cb4c4a65a62132d30e99698c4ab4c5255a63522d31891698b48b4c8235a63d1ad31c8d698d46b4c9a25a64912d32289699044b4c7a25a65d0ad32c85699542b4ca215a65d02d32c81699540b4cd1f5a664fad33679699a3cb4ce1d5a61142c306a1618250b0c0a85860142c3109d61874eb0c2a7586113ac3069d618c4cb0c5a65862932c31e95618e4ab0c6a55864122c31e91618e48b0c6a45864d1ac3248d619146b0c8235863d1ac32a89619444b0c9a25864912c32e85619642b0caa15866102c3387d619b3eb0ce9e58670f2c33679618354acc12a5660552b300a9598452acc1a9566054ab300a5598950acc4285661d42b30ca1598550acc228566313ab3169d598a4eacc4a7566213ab32099598f4cacc7265663532b3249559914aacc8255663d2ab32691599248acc8a45664122b31e91599646accaa3566511ab3268d599744accb225665512b32889599942accc215666902b33281599d3eacce9e566254aa310a5518752a8c329546154aa308a5518c50a8c5a85462942a312a1518850a8c727546353aa3189d518b4ea8c9a65464932a3229951904ca8c7a6546552aa3289551934aa8c9255465922a32a91519448a8c9a45465d1aa32c8d519546a8cc225466d0aa33485519942a8ce205466d02a33c7d518c50a4c5a852629429312a149904ea4c7a7526393a931a9d498c4ea4c9a6526493293229949974aa4cb25526552a93289549934aa4cba45265922932a91499448a4cc235265d1a932c8d499944a4cc22526710a933685499a42a4cea05267102933681499e3ea4c927506453a83209d418f4ea0cba65065932832a9941944ca0c9a6506612a832e9541964aa0caa55066122832e91419a46a0cca3506611a833689419a44a0cca2506750a833885419b42a0cea05066132732e9939964c9ccca54e6612a7334913999489ccc244e66d1a73348d3999469ccea24e67112733689399e429ccea14e67d02733c81399c4a98cda54c6692a633891319b4898cea34c6711a633e89319e4498cfa14c67522533891299f4694cf234a67d12533c8929a04294cfa3486791a433e8921a04290d022466810a330eed033b40aed023b406ed013b402ed003b41ce906ba418e905ba414e904ba410e903ba40ce90ab9428e509b9424e508b9420e507b9430e10bb842ce10ab8428e10db7434dd0cb7430dd0eb6438d90db6434d90cb643ed50f3543ed10f34442cd1033444c910b2440c911b1444c510b1448c111b0444c1132f44abd122f450b913ae452b5142d44eb5152c452b1142c454ad14ab476a19ab056ac11ab036ac09ab016ac35a30c68c2da30a68c25a30868c499b1166c419b0f66c59931564c51931364c5d8b1662c65831860c6d7b1a5ec6d731a5cc756b1c5ac7d631e58c75632056c7d5b1e56c81531f54c79532252c854b2550c91432350c953b244ec8d3b254ccdddb3b57
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage109 (q : ℕ) (lo : 1173485430 ≤ q) (hi : q < 1177679734) :
    Reach weight (range 132) 7 q :=
  certificate 1173485430 4194304 647 input109 (by decide +kernel) (by decide +kernel) q lo hi

private def input110 : ℕ := 0xc315ba10e5d834110657b3126517b312a7d53210c8573110a8573111c9562f102a95ad1428952c1164221113708879b84458bc223089f90f52f4892e704755b7230bda91164d08fad684a55b020029d18610e8c0877460883931035c9871ae4c3167063083830469b98430dcc1186e620bb731459b9882cdcc3966e6408b731e41b98136d8c31a6c610d3630469b18732d8c3196c61cc3631c59b18c2cd8c5966c638ab631e4db18f24d8c01f6a610f3530479a9883ad4c39d6a618eb531471a98f32d4c6996a644c3532061a9942ed4c9976a650b3532655a9833ed0c11f68600fb430e79a1863cd0c29e6860cf3430279a18b3ad0c69c68630e3431671a18e36d0c69b6863cd3432661a1952ed0ca176864cbb432a59a1942ad0c59f66628fb33107d998c3cccc59e66628f3331079998e3accc69d66630eb332271999038ccc79c66638e3331a71999236ccca1a66650cb332665999232cccb9866658c3332861998342c8c0a16462103230e81918640c8c2a06461103230681918e3ec8c69f64630fb231e79918e3cc8c69e64648eb23227591903ac8c99c64648e3232271919636c8ca9b6465cd3232c69919534c8ca1a6465ccb230689898244c4c0a26260113131285898842c4c2216262903131281898840c4c71f62648f3132079898f3cc4ca1d6264ceb132475899738c4cb1c62654e3132871899736c4cb1b62660d3133065898046c0c1a26060913030289818044c0c521606250b031085818742c0c2a1606310303247d81913ec0c81f6063cfb03267981923cc0c81e60658eb032a7581943ac0c99d60654e3032e6d819834c0cc19606152af3089579824abcc0a55e6012af30a91798448bcc1a45e60922f3128d798846bcc3a35e6151af31889798b44bcc5225e6410af31e85798e42bcc6a15e64902f32081798f40bccb9f5e658faf32a7d79943ebccb9e5e654f2f3327579983abccd1c5e664e2f3346d799936bcc0285c6113ae3069d71824eb8c0a75c6013ae31699718a4cb8c4265c61d32e30c99718c4ab8c5a55c6292ae31a91718c48b8c5a45c62922e3208d718f46b8c7235c64912e32289718f44b8cb215c6550ae32885719342b8cba05c65502e3347d71993eb8cd9e5c668f2e33279719c3ab8c1285a60542d300a169864eb4c2a75a6113ad3069d69824eb4c0a75a6013ad3149969894cb4c4265a61d32d31c95698d4ab4c6255a63922d31a91698c48b4c8a35a6411ad31e8d698e46b4c6a35a64d12d32489699144b4c8225a65d0ad32c85699542b4ca215a65d02d32c81699b3eb4cd1f5a670f2d33679699a3cb4c0295861142c304a1618150b0c028586253ac3109d61874eb0c327586153ac3089d618e4cb0c6a65863132c31699618a4cb0c8255863d2ac31c95618d4ab0c8a45864122c31e91618e48b0c6a45864d1ac3248d619146b0c8235863d1ac32c89619544b0ca225864d12c33085619742b0cb215866502c33081619d3eb0ce1f5866cfac33a79619c3cb0cd9e5861152b306a9598254acc0aa5660152b30aa5598452acc1a9566094ab302a5598052acc4a85662142b30ea1598650acc228566313ab3169d598a4eacc4a75664132b31e99598e4cacc6a65664d2ab3249559914aacc8255663d2ab32691599248acc8a4566591ab32a8d599446acc9a35665d12b32c89599544accd21566650ab33085599a40accca056674fab33a79598952a8c4295461d4aa30ca5518552a8c6285462d42a314a1518950a8c727546353aa3189d51934ca8c9265464532a3209951964aa8caa5546512aa32695519748a8cb245465522a32891519846a8cba3546591aa32a8d519944a8cc225466d0aa33485519d40a8ce205466d02a33c7d518d50a4c6285262d429314a149904ea4c7a7526393a931a9d49944ca4c9a6526493293229949974aa4cb25526552a932895499748a4cb245265522932891499846a4cba35266912933289499844a4ce215266d0a933485499d40a4ce205266d02933c7d49934ea0c927506453a83209d418f4ea0cba65065932832a9941944ca0cc255065d2a833091419a46a0cca3506611a833689419a44a0cca2506750a833885419e40a0cea05066132732e99399a4a9ccca54e6612a7334913999489ccc244e6711a73368d399a469ccea24e67112733689399f429ccf214e67d02733c81399c4a98cda54c67522633891319b4898cea34c67d12633c89319d4894cfa34a6791a533e89299e4494d0214a67d1a433c8d21a04290d02246621da0776819da0576811da0376809da0176801da0e74835d20c7482dd20a74825d2087481dd21672855ca147284dca1272845ca107283dca1970861c21770859c21570851c21c6e86dba1a6e865ba186e875b21c6c86db21a6c865b21f6a879aa206887da21e688859a206688992216488d8a226289182236088982265e8957a245e8a172275c8a56a285a89d6a2a588a56228588a95a29568ed43b560cd582b5608d581b5604d586b4618d185b4614d184b4624cd88b3620cd8b3262ac98a32626c98bb162cc58cb0630c18daf634bd8dae634b98ead638b58fac63cb18eac640ad8fab63cad902a63ea99129642a592a8648a191a864a9d922764a999bbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage110 (q : ℕ) (lo : 1177679734 ≤ q) (hi : q < 1181874038) :
    Reach weight (range 132) 7 q :=
  certificate 1177679734 4194304 632 input110 (by decide +kernel) (by decide +kernel) q lo hi

private def input111 : ℕ := 0x19950e847135ed4461a5ad04f1f4cd0431d5acc421d60c84a1a5ac84ca34ec8429d60c44b9958c448a05ec04e2550bc4da7764594ba2389dd12054dc8faa6e4696b6236b9a91962c893aa644916b12000dd98002ecc20b7461843a3004dc98124e4c2917260483931431c9832ee0c4937063093831249c18d1ee0c68e70608cb730065b98630dcc2186e60cc3730e5db9892cdcc6156e63c93731c49b98d24dcc19b6c600db630e69b18434d8c4196c618cb630a65b18432d8c5986c628c3631c5db18d2ed8c5976c630b3632051b19226d8c8936c6409b631e4db19022d8c29f6a60cfb53027da9863cd4c21e6a60cf3531675a98a3ad4c71b6a634db531e69a98d34d4c8196a634cb532461a99130d4c8186a654bb53285da9952cd4ca156a614fb43067da1823ed0c09f68620f3430c79a18c3ad0c49d68638e3431a71a18b38d0c51c68638db431a6da19034d0c79a68648cb432265a18f32d0c91868644c343285da18042ccc1a06660503330081998b3eccc51f66620fb331879998b3cccc51e66624f3332075998f3accc71d66634eb332471999138ccc81c6663ce333246d998f36cccb1966654cb332865999332ccca9866650c3330089918342c8c0216462503231081918540c8c69f64630fb231e79918e3cc8c69e64648eb232075919538c8ca1c6464ce3232c6d919436c8cb1a64654d323008d898444c4c1a26260913130289898942c4c4216261d0b130c85898a40c4c4a0626210313247d89913ec4c79f62638fb132c7589953ac4ca1d6265ce3132a71899438c4cb9b62654db133069898246c0c0a3606011b030c89818544c0c2226060d13030489818144c0c0226062d0b031485818942c0c421606190b031881818b40c0c520606250303267d81913ec0c81f6063cfb03267981923cc0c89e60658eb032e71819638c0ca9c60660db032e6d819834c0cc196060532f3009979864abcc2a55e6112af3049579814abcc3a45e61922f30a91798448bcc1a45e60922f30291798a46bcc4a35e6211af30e8d798646bcc6225e62d12f31489799042bcc7a15e6390af31a85799240bcc8a05e64102f31e8179973ebccb1f5e654faf32e7979953cbccc9d5e660eaf33671799a38bccc9c5e668daf300a171854eb8c2275c60d3ae3049d71804eb8c5a65c62932e3129971884cb8c3a65c6352ae31895718b4ab8c5255c63922e31a91718b48b8c8235c63d1ae32689719244b8c8a25c63d12e32e85719642b8caa15c6510ae32e81719640b8caa05c66cfae3347d71993eb8ce1e5c66cf2e33479719c3ab8c1a85a60942d302a1698050b4c3a75a6193ad30a9d69844eb4c1a75a6093ad3029d698c4cb4c5265a62532d31099698e4ab4c6a55a6312ad31695698f48b4c7245a63522d31891699246b4c8a35a6411ad31e8d699344b4c9225a64512d32e85699642b4caa15a6510ad33081699740b4ce1f5a66cfad3347d699c3cb4cd9e5a60152c302a5618052b0c3285861542c308a1618350b0c1285860542c300a161894eb0c4275861d3ac30c9d61854eb0c7265863532c31899618b4cb0c8255863d2ac31c95618d4ab0c9245864522c32091618f48b0c7245864d1ac3248d619146b0cb225865512c32889619344b0cc215865d0ac33281619840b0ce9f58670fac3367d619d3cb0ce1e5861552b308a9598354acc12a5660552b30ca5598552acc2295660d4ab304a5598152acc0295662942b312a1598850acc3a85661942b3189d598b4eacc527566253ab3229959904cacc7a65663932b31a9959934aacc925566452ab32095599448acc9a45664922b32291599746accb23566551ab3288d599744accb22566690ab33285599842accda05666902b33281599e3eacce9f566294aa312a5518852a8c3a9546194aa30aa5518c50a8c5a85462942a312a151904ea8c7a7546393aa31a9d518c4ea8c9a65464932a3229951974aa8cb25546552aa3289551934aa8cba45465922a32a91519448a8cc235465d1aa33289519844a8ce215466d0aa33485519d40a8ce205466d02a33c7d518e50a4c6a852631429316a1498a50a4c8275263d3a931c9d498d4ea4ca265264d3293249949974aa4cb25526552a932895499748a4cb245265522932891499846a4cd225266512933089499c42a4cda15267502933881499e3ea4c9a7506493a83229d41904ea0cba65065932832a9941944ca0cc255065d2a833091419a46a0cca35067112833689419a44a0cea15067d02833c8141984c9ccba64e6692a73329539984a9ccd244e6652273388d399b469ccd234e67512733889399f429ccf214e67d02733c81399d4a98ce254c66d2a633a91319c4898cda44c6751a633e89319e4498cea44a67d1a533c8d299f4494d0214a67d1a433c8d21a04290d02246625da087681dda0676815da047680dda0276805da0076839d20d74831d20b74829d20974821d21772859ca1572851ca1372849ca1172841ca0f72869c21970861c21770859c21570871ba1b6e869ba196e861ba1d6c871b21b6c869b21f6a879aa206887da21e688859a206688d9222648859223628898a256089182236088982265e8957a245e8a572285c89d722a5a8a56a285a89d6a2a588a56228588a95a29568ed443560ed5833560ad58235606d586b4618d185b4614d184b4626cd8933622cd8b3262ac98a32630c58bb1632c18c30636bd8d2f636b98ead638b58fac63cb18eac640ad8fab63cad902a63ea99129642a592a8648a191a864a9d922764a999bbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage111 (q : ℕ) (lo : 1181874038 ≤ q) (hi : q < 1186068342) :
    Reach weight (range 132) 7 q :=
  certificate 1181874038 4194304 666 input111 (by decide +kernel) (by decide +kernel) q lo hi

private def input112 : ℕ := 0x327d23710a65834138813b41226d6b210c896321148d5b213a8143210e8573111679731108996b0118a1530140894b012a8d62f132756ae138a14ac13e9952b1144e210c350c87988645d1bf23691e90b56ec89aa744297b921cb5c92050e48a2e6e441935226c5a9195cd4912a6a49d4b5246b589000aecc1847660023b3040dd98214e8c2897461443a30a1dd18326e4c0937261093930449c98a1ae4c48d7262c63931431c98a16e4c09770620b3830c59c1842ce0c4157061cab830a55c18528e0c4137061c9b831649c18434dcc11a6e610cb731061b98430dcc4976e630b3731659b98e28dcc6936e6309b731e49b98e24dcc6926e608e3630271b18436d8c19b6c608db630e69b18932d8c3996c618cb630a65b18b30d8c5186c61cc3631c59b18d2cd8c7946c634a363244db19026d8c19f6a608fb53027da9803ed4c21e6a608f3530279a98b3ad4c51d6a620eb53166da99034d4c79a6a644cb532065a99130d4c8186a654bb53285da9952cd4ca166a650ab53107da1873ed0c31f68614fb43067da1893cd0c31e6862ceb431475a18e38d0c61c6862ce3431e6da18e36d0c81a6863cd3432465a19132d0c7996864cc3432461a19130d0ca97686010b330881998140ccc61f6662cfb33147d998c3cccc59e66628f333127999903accc79d66644e3332071998f38ccc99b66648db332a69999434ccc99a66658cb332a65999432cccb986660113230e85918442c8c1a16462503230e81918640c8c2a06463cfb231c7d918d3ec8c81e6463cf3231c79918d3cc8c99d64648eb232275919338c8cb9b64658db232a6d919436c8ca9a64660cb232e65918046c4c1a26260913130289898044c4c4a1626210b130e85898542c4c6206262903131281898840c4c89f62640fb131e7d89913cc4c81e62658eb132875899638c4ca9c62650e3133269899834c4cc196260d1b03048d818146c0c3226061513030689818144c0c4a16061d0b03188181923ec0c89f60640fb03267981923cc0c89e60658eb032a7581943ac0cc1c6065ce3032c71819836c0cb9b60664d303306981834cbcc1265e60532f3009979874abcc3255e6112af3069579824abcc0a55e62122f30e91798648bcc2a45e61122f30691798248bcc5a35e6291af3128d798846bcc3a35e6191af31a89798b44bcc8215e6390af32681799240bcc8a05e64102f31e8179973ebcca9f5e660f2f32e7979963cbccd1d5e664eaf33075799b38bccd1c5e664e2f3346d798150b8c0285c6193ae30a9d71844eb8c1a75c6093ae3029d71804eb8c5a65c62932e3129971884cb8c3a65c6392ae31a95718c4ab8c5a55c63922e31a91719146b8c8235c63d1ae31c8d719344b8c9225c64512e32089719742b8cb215c6550ae32885719740b8cb205c66cfae3347d719c3cb8cd9e5c668f2e308a1698350b4c1285a60542d300a169884eb4c3a75a6193ad30a9d69844eb4c1a75a6093ad31899698b4cb4c5265a62532d31c95698d4ab4c8245a63d22d31c91698d48b4c9235a6451ad3208d698f46b4ca225a64d12d32489699144b4cba15a6590ad32a85699840b4ce1f5a66cfad33879699b3cb4c02a5860d4ac304a5618152b0c0295861d42c30ca1618550b0c2285860d42c304a1618150b0c527586253ac3109d61874eb0c3275863932c31a99618c4cb0c8a5586412ac31e95618e4ab0c6a55864922c32291619048b0c7a4586511ac3268d619246b0c8a35865912c32a89619444b0c9a2586610ac32e85619a40b0cca05866102c33a7d619c3eb0cd9f58674f2c33879618654acc2aa5661152b306a9598254acc0aa5660152b30ea5598652acc2295660d4ab304a5598152acc5a85662942b312a1598850acc3a85661942b31a9d598c4eacc5a7566293ab3249959914cacc8265663d32b3269559924aacc8a55665122b32691599248accba3566591ab32a8d599446accc225665d12b33485599942accda05666902b33c7d598b52a8c529546254aa310a5518752a8c3295463942a31aa1518c50a8c5a85462942a3209d518f4ea8c727546353aa3289951934ca8c9265464532a32e9551964aa8caa5546512aa32e91519648a8caa45465122a3308d519746a8cd225466512a33089519c42a8cda15467502a33881519b40a8cf1f5463942931aa1498c50a4c5a8526453a93209d498f4ea4c727526353a932c9949954ca4ca265264d3293249949974aa4cb25526552a932895499748a4cb24526552293328d499846a4cd225266512933a85499c42a4cda1526750293388149934ea0c927506453a832e9941964ca0caa6506612a833291419848a0cd23506651a833889419b44a0cea15067d02833c8141984c9ccd254e6652a733691399a489ccca44e6711a73368d399d449cce224e67d0a733c85399f409ccf204e6752a633895319b4a98cea44c67122633c8d319d4698cfa24c67912633c91299d4894cfa34a6791a534085299f4690cf23486810a434089198976821da0776819da0576811da0376809da0176801da107483dd20e74835d20c7482dd20a74825d21772859ca1572851ca1372849ca1172869c21970861c21770859c21c6e86dba1a6e865ba1d6c871b21b6c869b2206a87daa1e6a881a21f688859a206688d92226488592246288d8a226289582246088d8222608997a255e8917a295c8a172275c8a96a295a8a16a275a8a96229588a1622a568a55a3b510d583b560cd582b5608d5873461ad18634616d18534612d189b3624cd8bb262cc98ab2632c58c3162ec58cb0630c18daf634bd8e2e636b98ead638b58fac63cb1902b63ead8f2b640a99129642a592a8648a192a764a999bbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage112 (q : ℕ) (lo : 1186068342 ≤ q) (hi : q < 1190262646) :
    Reach weight (range 132) 7 q :=
  certificate 1186068342 4194304 681 input112 (by decide +kernel) (by decide +kernel) q lo hi

private def input113 : ℕ := 0xd1a87023c92e6c264d296c2651236c22ca2e6a200fad682193aa642391aa642752266226ce2c6026d12a602393ac5e2653a95c24932c5a2893285826d42a562893a856281429542652bd23c91d91156e88ca97443173923ab1b12354d48f2e664658b2248b191225ec4922f604a162f20019d98516e8c18b746085ba30a25d1802ae4c2137261093930c45c98222e4c3107261483930c3dc9851ee4c58d7262c63930261c1872ee0c09770614ab830e51c18628e0c6127062893830469b98532dcc4986e61cc373125db98c2adcc6946e6409b731e49b98e24dcc8116e63c8b730075b18338d8c09c6c614db63086db18336d8c01b6c620d3630e69b18534d8c21a6c620cb630e65b18632d8c5986c628c363185db18f2cd8c6966c63cab631c55b19128d8c8146c634a363244db19126d8c8136c63c9b631079a9843cd4c59d6a628eb531075a98d38d4c51c6a638db531a6da99134d4c81a6a634d3532465a98f32d4c9986a654bb532a59a9942cd4ca156a620fb430e7da1863ed0c29f68624f3430a79a18c3ad0c51d68638e3431a71a18f36d0c71b68640d3431e69a19332d0c91968644cb432065a18f32d0c99868658bb432a59a18540ccc1a06660903330281998c3eccc59f66628fb331a79998c3cccc59e66628f3332075998f3accc71d66634eb332671999138ccc81c6663ce333266d999236ccc89b66654d3332869999334cccb9966654cb332865999630ccca986660913230289918044c8c3a1646150b230885918342c8c4a06462103230c8191903ec8c79f64638fb231a7d91913cc8c79e64638f3231a7991933ac8c91d64658e3232a71919438c8c99c6465cdb232c6d919536c8cc1a6465cd323048d898146c4c0236261513130889898344c4c1226260113131685898a42c4c4a16261d0b131881898b40c4c4a062648fb13227d89903ec4c79f6264cf313247989903cc4c79e6265ceb132c7589953ac4ca1d6265ce3132c71899538c4cb9b62660d3133065898446c0c1a3606051b03008d818744c0c3226061513030889818344c0c1226060513031885818b42c0c521606250b031085818e40c0c62060648fb03227d81943cc0c99e60648f3032e7581963ac0ca9d60660e3032e71819836c0cc9a60660d303089979824cbcc0a65e60132f3109579874abcc2a55e6112af3069579824abcc0a55e62522f31091798748bcc2a45e61122f3168d798946bcc4235e61d1af31c89798d44bcc6225e62d12f32485799142bcc8215e63d0af32681799240bcc8a05e64102f3307d79973ebccb9e5e668eaf33275799b38bccd1c5e60d42e304a1718150b8c0285c61d3ae30c9d71854eb8c2275c60d3ae3049d71814eb8c6265c62d32e3149971894cb8c7255c6352ae31895718f48b8c7245c63522e3248d719146b8c8235c63d1ae32689719244b8c8a25c65d0ae32c85719542b8ca215c66102e32e81719c3eb8cd9f5c668fae33879719b3cb8c0295a61142d306a1698250b4c0a85a60142d3109d69874eb4c3275a6153ad3089d698d4cb4c6265a62d32d3149969904ab4c7a55a6392ad31a95699048b4c7a45a63922d31a91699346b4c9235a6451ad3208d698f46b4ca225a64d12d32489699742b4cb215a6550ad33081699c3eb4cd9f5a674f2d33879699b3cb4c12a5860552c300a9618452b0c1a9586094ac302a5618052b0c4285861d42c30ca1618550b0c2285860d42c304a1618150b0c5a7586293ac3129d61884eb0c3a75863d32c31c99618d4cb0c626586492ac3229561904ab0c7a55864922c32291619048b0c7a4586511ac3268d619246b0cba25865912c32a89619444b0cc215866902c33281619840b0ce9f58670fac33a79618654acc2aa5661152b306a9598254acc0aa566214ab30ea5598652acc2a9566114ab306a5598252acc5a85662942b312a1598850acc3a8566393ab31a9d598c4eacc5a75664932b3229959904cacc7a6566512ab3269559924aaccaa45665122b32691599746accb23566551ab3288d599844accba2566690ab33285599c40accda05666902b33c7d598b52a8c529546254aa310a5518752a8c7285463542a318a1518b50a8c8a7546413aa31e9d518e4ea8c6a75465532a3289951934ca8c9265465d2aa32c9551954aa8ca255465d22a32c91519548a8cc235466912a33289519844a8ce215466d0aa33a81519c40a8c72852635429318a149924ea4c8a7526413a931e9d49964ca4caa6526513293269949974aa4cb25526552a933091499748a4cb24526651a93308d499a44a4cca2526750a933885499b42a4cea0526513a83269d41924ea0c8a75065d32832c9941954ca0cca5506612a833491419948a0cc245066d1a83348d419946a0ce225066d12833a85419f40a0cf205066532733099399a4a9ccca54e66d227334913999489ccea34e6711a73368d399d449ccfa14e6790a733a95319c4a98cda54c67522633891319f4698cf234c67d12633c8931a04298cfa44a67922533e8d299e4694d0214a67d1a43408521a1448cd02246629da0976821da0776819da0576811da0376809da0176801da107483dd20e74835d20c7482dd20a74825d21772859ca1572851ca1372849ca1172869c21970861c21770875ba1c6e86dba1a6e865ba1d6c871b21b6c881aa1f6a879aa20688859a206688d9222648859225628918a23628898a256089182236088982275e8997a255e8a972295c8a172275c8a96a295a8a16a2b588a96229588a1622a568a55a3b500d9843560ed5833560ad5823561ed1873461ad18634616d18a33626cd893362ec98b3262ac98cb1630c58bb1632c18c30636bd8e2e636b98f2d63ab58e2d640b18fac63cb1902b63ead902a644a590a964aa1922864c9d92a764a999bbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage113 (q : ℕ) (lo : 1190262646 ≤ q) (hi : q < 1194456950) :
    Reach weight (range 132) 7 q :=
  certificate 1190262646 4194304 693 input113 (by decide +kernel) (by decide +kernel) q lo hi

private def input114 : ℕ := 0x2cca37a258ca672220c2c6e251327682591a76821ccb16420d0af642092af602112ae602153ac6026d2a8602194ac5e264fad5c27d1a95c28d2275c20552b5a2712ab5828512b5827922a5828532a5627d32a562285c52126e190a470486297c46d13e23a91e91b48f489aa764415ba232b5b91560d892296c4756b522ac9991f60c882057660823b30831d18318e8c28b7460c5ba3042dd18812e8c38974608a3931045c98620e4c290726287b93123dc9851ee4c48e7262c6b931435c98032e0c1987061cbb83065dc1862ce0c41570628a3831051c18c26e0c4937063893831a49c18c24e0c6917062c8b831a41c18d1ee0c60f70614cb730865b98132dcc4986e61cc3730a61b9892edcc6966e638a3731851b99026dcc8926e63c93730275b1803ad8c29c6c60ce3630c6db18536d8c41a6c614d3631465b18832d8c3196c630c3631661b18a30d8c7976c638bb631a5db18c2ed8c8166c63cb3631c59b18f2ad8c7156c634ab632251b19028d8c7946c638a363244db19026d8c7936c618fb530e79a9853cd4c21e6a630eb531675a98a3ad4c61c6a644d3532069a98f34d4c8996a640cb531e65a99430d4c9986a644c3532c5da9942ed4ca966a624fb43107da1873ed0c31f68614fb431479a1893cd0c31e68638eb431a75a18c3ad0c71c68634e3431e6da19134d0c81a6863cd3432665a19232d0cb1868650c3432661a1952ed0c121666050b330a81998440ccc120666010333187d998b3eccc51f66638f3331a79998b3cccc91d66644eb331e75999338ccc91c66644e3332071999336ccc91b6665cd3332c69999534ccca1a6664cd3332e65999632ccca9966650cb332e61998344c8c0a2646210b230e85918642c8c2a1646110b230685918b40c8c3a064644fb23207d918f3ec8c71f64648f323227991903cc8c79e64638f3232a7591943ac8c99d64648eb232e71919638c8ca9c64650e3232c6d919536c8ca1b64660d3233065918246c4c0a36261913130a89898344c4c1226260513130089898b42c4c521626250b131085898742c4c6a0626310313267d89923ec4c89f6263cfb13267989923cc4cb9d62658eb132a7589943ac4cb9b62664d3133069898048c0c2236060d1b03008d818744c0c3226061113030689818c42c0c521606250b031c81818c40c0c5a060644fb03287981923cc0cb1d60654eb033071819936c0cc1b60664d303069979824cbcc0265e6212af30e9579864abcc2a55e6112af30695798948bcc4245e61d22f30c91798548bcc6235e62d1af3148d798946bcc4235e63912f31a89798c44bcc9215e6450af32085799340bcc9205e64502f3307d79973ebccc1e5e668eaf33275799b38bccd1c5e61142e306a1718250b8c0a85c60142e3109d71874eb8c2a75c6113ae3069d718c4cb8c5a65c62932e31299718e4ab8c6a55c6312ae32091718f48b8c7245c63522e3248d719146b8c8235c63d1ae32889719344b8c9225c64512e32e85719642b8caa15c66102e3387d719b3eb8ce1e5c66cf2e300a5698550b4c2285a60d42d304a1698150b4c0285a6253ad3109d69874eb4c3275a6153ad3089d698e4cb4c6a65a63132d31699698a4cb4c8255a63d2ad31c95699148b4c8245a63d22d31c91698d48b4c9a35a6491ad3228d699046b4cb225a65512d32889699344b4cc215a65d0ad32c85699940b4cc205a674fad3387d699d3cb4ce1e5a66cf2d306a9618254b0c0aa5860152c308a5618352b0c129586054ac300a5618850b0c3a85861942c30aa1618450b0c1a85862d3ac3149d61894eb0c4275861d3ac32099618f4cb0c7265863532c3249561914ab0c8255863d2ac32691619248b0c8a45864122c31e91619546b0ca235864d1ac32e89619644b0caa25865112c33285619842b0cd205866502c33a7d619d3cb0c3aa5661952b30aa9598454acc1aa5660952b302a9598952acc4295661d4ab30ca5598552acc2295660d4ab318a1598b50acc5285662542b310a1598e4eacc6a7566313ab3169d59934cacc9265664532b32099598f4caccaa5566512ab3269559924aaccb245665522b32891599348accba3566591ab32a8d599844accda1566690ab33285599c40accda056678fab318a5518b52a8c529546254aa310a5518e50a8c6a85463142a3229d51904ea8c7a7546393aa32c9951954ca8ca265464d32a32e9551964aa8caa5546512aa32e91519648a8caa4546651aa3308d519a44a8cca2546750aa33885519b42a8cea05467102a320a1498f50a4c72852635429318a149924ea4c8a7526413a931e9d49974ca4cb26526553293289949934ca4cba5526592a932a95499848a4cba4526691a93328d499846a4cda25266912933289499d42a4ce215266d0a933a8149954ea0ca275064d3a83249d41984ca0cba6506593283329541984aa0cd245066522833091419b46a0cd23506651a833a89419c44a0cda2506790a833a85419f40a0cf205066532733099399b4a9ccd254e6652a733891399b489ccd244e6751a73388d399b469ccea24e67d0a733c85399d4a98ce254c67522633e8d319e4698cfa24c67912634085319f4894cf244a67d1a533c8d29a04294d0224868512334089198b76829da0976821da0776819da0576811da0376809da0176801da1174841d20f74839d20d74831d20b74829d21772859ca1572851ca1372849ca1a70865c2187085dc21d6e871ba1b6e869ba196e875b21c6c86db2206a87daa2168881a222668859a206688d9222648958a246288d8a226289582246088d82275e8997a2a5c8a572285c89d722a5a8a56a285a8ad622a588a5622a568ed4036612d5843560ed5833560ad5883461ed1873461ad18634616d18a33626cd893362ec98b3262ac98cb1630c58cb0630c18e2f636bd8e2e636b98f2d63ab58e2d640b18fac63cb1902b642a9902a646a5912964aa1932764a9d9bbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage114 (q : ℕ) (lo : 1194456950 ≤ q) (hi : q < 1198651254) :
    Reach weight (range 132) 7 q :=
  certificate 1194456950 4194304 705 input114 (by decide +kernel) (by decide +kernel) q lo hi

private def input115 : ℕ := 0x4716b61308d23611479634118915b21008d73112e914b1124797b01408d4b0142993af12a9d52e1469542c1409d52b11a6e190f3f08889e8445cf40218a1f9194cf489ab7443d739218b9c9115ae492267248553822eb9b91e58d88d2f6a48d633246b989265ec080827660c6ba31029d18614e8c30974604ab930451c98626e4c2937261c8b930a45c98a20e4c40f7261c7b931631c98032e0c11870624bb830e5dc1862ee0c4967061cb3830e55c18728e0c712706388b831c41c18138dcc2196e60ccb731461b98930dcc3986e630bb73145db98d2cdcc6166e62cb3731a55b98f28dcc8936e6389b732049b98f24dcc8116e60ceb630a71b18138d8c19b6c620d3631665b18932d8c3996c630c3631661b1902ed8c6976c644b3631e59b18e2cd8c8956c640ab631e55b19128d8c8146c63ca363244db1883ed4c39f6a618fb530a7da9833ed4c49e6a61cf3531875a98b3ad4c51d6a638e3531871a98f36d4c71b6a648d3532269a98f34d4c9996a640cb532861a99330d4ca176a6010343127da1873ed0c31f6862cf3431479a1893cd0c31e68638eb431a75a18c3ad0c59d68640e3431e71a18e38d0c69c68640db431c6da19334d0c89a6864ccb432a61a19330d0c2216660d0b330285998042ccc3a06661903330a81998440ccc1a066638fb331a7d998c3eccc59f66628fb331c79998d3cccc61e6662cf3332275998f3accc99c66644e333266d999236cccb9a66658d3332a69999434cccb9966658cb332a65999730ccc2226460d13230489918144c8c022646250b231085918742c8c3216462d03231481918940c8c42064648fb23227d91903ec8c79f64648f3232279918f3cc8cb1d64654eb232675919638c8ca9c64650e3232e6d919636c8cc19646012313088d898346c4c123626011b130e89898644c4c2a26260d13130489898144c4c621626290b131285898842c4c3a16263903131a81898c40c4c5a0626290313247d89913ec4c99e62648f313227989973ac4ca9d62650eb133071899738c4cc1b62664d313306989804ac0c1246060523030091818546c0c2236060d1b03048d818146c0c0236062513031089818744c0c3226061513031885818a42c0c4a1606390303287d81933ec0c91f60658f3032a7981933cc0cb1d60660e303326d819836c0cc9a6061532f3089979834cbcc1265e60532f3009979894abcc4255e6192af30895798a48bcc4a45e62122f30e91798648bcc2a45e6311af3168d798a46bcc4a35e63912f31a89798c44bcc9215e6450af32085799440bcc9205e64502f3307d79993cbccc1e5e66ceaf3347579993abccd9c5e6014ae308a1718350b8c1285c60542e300a171894eb8c3a75c6193ae30a9d71844eb8c6a65c63132e31699718a4cb8c8255c63d2ae31c95718d4ab8c8245c63d22e31c91718d48b8c9a35c6491ae3208d718f46b8ca225c64d12e32489719742b8cb215c6550ae33081719c3eb8cd9f5c674f2e33879719b3cb8c1295a6054ad300a5698650b4c2a85a61142d306a1698250b4c0a85a60142d3149d69894eb4c4275a61d3ad30c9d69854eb4c7265a63532d31899698b4cb4c8a55a6412ad31e95698e4ab4c6a55a64922d32291699048b4c7a45a63922d3268d699246b4c8a35a65912d32a89699444b4c9a25a6610ad32e85699940b4cc205a674fad3387d699c3cb4c22a5860d52c304a9618154b0c02a586154ac308a5618352b0c129586054ac300a5618950b0c4285861d42c30ca1618550b0c228586313ac3169d618a4eb0c4a7586213ac32099618f4cb0c7265863532c3269561924ab0c8255863d2ac32691619148b0c824586591ac32a8d619446b0c9a35865d12c32c89619544b0ca22586650ac33085619a40b0cca058674fac33a79618854acc3aa5661952b30aa9598454acc1aa566254ab310a5598752acc329566154ab308a5598c50acc5a85662942b312a1598e4eacc6a7566313ab3269959924cacc8a65664132b32c9559954aacca255664d2ab32e91599648accaa45665122b32e8d599646accaa35666512b33089599b42accd21566650ab33881599b40accf1f566314aa316a5518a52a8c4a95463d42a31ca1518d50a8c628546493aa3229d51904ea8c7a75465932a32a9951944ca8c9a65465d2aa32c9551954aa8cc245465d22a3328d519846a8cd225466512a33a85519c42a8cda15467502a320a1498f50a4c728526354293269d49924ea4c8a7526413a931e9d49974ca4cb26526553293289949984aa4cba55266122932e91499a46a4cca3526611a933689499a44a4cca2526750a933885499e40a4cea0526593a832a9d41944ea0c9a75066132832e99419a4aa0cca5506612a833491419948a0cc24506711a83368d419a46a0cea25067112833689419f42a0cf215067d02833c81419a4c9ccca64e66132733695399a4a9ccca54e67122733691399a489ccea34e6711a73368d399e449ccea24e67d0a733c85399d4a98ce254c67522633e8d319e4698cfa24c6810a633e91299e4894cfa34a6811253408529a04490d0a246681123316ed053b412ed043b40eed033b40aed023b406ed013b402ed08ba420e907ba41ce906ba418e905ba414e90bb942ce50ab9428e509b9424e50db8434e10cb8430e10eb7438dd0db7434dd0cb743cd90eb6438d90db6440d510b4440d11133442cd1033446c9113244ac51231446c5113144cc112b0448c111b044ebd132f454b914ae450b9152d452b5142d456b1152c452b1152b476a05b3006cc29ab096ac21ab076ac19ab1068c3da30e68c35a30c68c519b1366c499b1764c59931564c658b1862c65831860c717b1b5ec71731f5ac796b1d5ac81631f58c79632056c85532054c8d4b2252c99432550c993b254ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage115 (q : ℕ) (lo : 1198651254 ≤ q) (hi : q < 1202845558) :
    Reach weight (range 132) 7 q :=
  certificate 1198651254 4194304 694 input115 (by decide +kernel) (by decide +kernel) q lo hi

private def input116 : ℕ := 0x54295d88032b9b09142ada0874ea1a08b38bd90913eb9889c48a1889544b1809840b1809642b578a048a578a14c9d788f271085248245d04023891e91e46f08c29764397b9210bdc9244ce489326a461835240b5a9295ab881057660463a30e25d18710e8c1157260ca3930451c98626e4c1137261c93930c49c98522e4c490726208393163dc9881ee4c60d7262c6b931435c9892ee0c39570618ab831a4dc18c24e0c6917063c83831c41c18138dcc21b6e610d3730469b98432dcc4986e61cc373185db98b2edcc7166e634b3731859b98e2adcc6946e64493731e49b9813ad8c29c6c60ce3630271b18536d8c6196c628cb631065b18e30d8c6986c630c3631661b1902ed8c7966c638b3632455b1912ad8c8156c63cab632451b19128d8c41f6a61cfb531079a98d3ad4c61d6a62ceb531475a98e38d4c61c6a638db531a6da99134d4c81a6a63cd3532665a99530d4ca186a64cc3532461a9952ed4c12068628fb431679a1893cd0c69d68630eb431e71a18e38d0c69c68644db432669a19134d0ca1968648cb432e61a18442ccc1a16661503330881998340ccc71f66634fb33187d998b3eccc99d66644eb331e75999338ccc89c66654db33246d999734cccb1a66654d3332869999732ccca996661113230689918244c8c0a26460113231085918742c8c3216463103231681918940c8c91f64644fb231e7d91923cc8c81e64658eb232a7591943ac8ca9c64650e3232c6d919934c8cc1a64660cb23088d898346c4c123626051b13008d898844c4c3a26261913130a89898c42c4c521626250b131c81898c40c4ca1f6264cfb13247d89913ec4ca1e62648f3132a75899838c4cb9c62664db13326989804ac0c1a46060923030291818646c0c2a3606111b03068d818246c0c0a3606011b031289818844c0c3a26061913030a89818f40c0c72060654fb03287d81933ec0cb1e60654f303287981933cc0cc1d60664e3033071819936c0cc9a6061932f30a9979844cbcc1a65e60932f3009979894abcc4255e61d2af30c9579854abcc5a45e62922f31291798848bcc3a45e61922f3168d798a46bcc7a25e63912f31a89798c44bcc9a15e6490af32285799042bcc7a15e65502f32881799340bcc9205e664f2f33079799c3abccd9d5e668eaf33671798052b8c2a85c61142e306a1718250b8c0a85c60142e3129d71884eb8c3a75c6193ae30a9d71844eb8c7265c63532e31899718b4cb8c5265c6412ae31e95718e4ab8c6a55c64522e32091718f48b8c7245c63522e3268d719246b8c8a35c65912e32a89719444b8cc215c65d0ae32c85719940b8cc205c674fae3387d719b3eb8ce9e5c670f2e33679718054b4c1a95a6054ad300a5698750b4c3285a61142d304a1698a4eb4c4a75a6213ad30e9d69864eb4c7265a63132d3229569904ab4c7a55a6392ad32491699148b4c8245a63d22d3288d699346b4c9235a6451ad32c89699544b4ca225a6610ad33481699940b4cc205a674fad33a79699c3cb4c22a5860d52c304a9618154b0c02a586194ac30aa5618452b0c1a9586094ac302a5618052b0c4a85861d42c30ca1618550b0c6275862d3ac3149d61894eb0c8a65864132c31e99618e4cb0c6a65864d2ac3249561914ab0c8255865122c32691619248b0c8a45865d1ac32c8d619546b0ca235864d1ac32e89619644b0caa2586690ac33085619b40b0cd205866502c33a7d618854acc3aa5661952b30aa9598454acc529566254ab310a5598752acc329566154ab318a1598b50acc5285662542b31e9d598e4eacc6a7566313ab3269959924cacc8a65665d2ab32c9559954aacca255664d2ab32e91599648accaa45665122b3308d599746accb235666512b33089599c42accda1566690ab33a81599c40accda056678fab318a5518b52a8c529546254aa320a1518f50a8c7285463542a318a151924ea8c8a7546413aa31e9d51974ca8cb265465532a3289951984aa8cba5546592aa33091519748a8cd23546651aa3308d519b44a8cd225466512a33a85519c42a8cea054645429320a1498f50a4c728526354293269d49924ea4c8a7526413a932e9949964ca4caa6526513293309549974aa4cc24526691a93328d499c44a4cda25266912933a85499c42a4cfa05267902932c9d41954ea0ca275064d3a833099419a4aa0cca5506612a833491419948a0ce235066d1a83348d419d44a0ce225067d0a833c85419f40a0cf20506693273329939984c9cce254e66d2a733495399c489ccda44e6751a73388d399e449ccea24e67d0a733a95319e4898cea44c67d1a633c8d31a04298cfa44a6792253408929a04490d0a246681123318ed05bb414ed04bb410ed03bb40ced02bb408ed01bb404ed00bb424e908ba420e907ba41ce906ba418e905ba430e50bb942ce50ab9428e509b9436e10d38432e10c3843add0e37436dd0d3743ed90f3643ad90e36442d51035442d11034444cd10b3440cd1232446c9113244ac51231446c5113144cc112b0448c111b044ebd132f454b914ae450b915ad454b514ad450b515ac454b114ac476a09b3016cc01b30a6ac25ab086ac1dab066ac45a31068c3da30e68c35a30c68c519b1366c499b1764c59931962c618b1960c717b1b5ec75731c5cc7d6b1e5ac756b2058c7d631e58c855b2056c85532452c8d4b2252c99432550c993b254ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage116 (q : ℕ) (lo : 1202845558 ≤ q) (hi : q < 1207039862) :
    Reach weight (range 132) 7 q :=
  certificate 1202845558 4194304 649 input116 (by decide +kernel) (by decide +kernel) q lo hi

private def input117 : ℕ := 0xa16c5b0881cc9a08b32b5a0923ead989b40a1989b38ad90934aa9889448a9889e3ea588964ca9809e40a980a04c9d80904eb1789950a578934eb1689c48ad68a04ea5609041088a9b8445114022a99f11062dc85b46a44d9b4242b999235cc4932f6040c3bb30619d98020e8c18c74608ab930a51c98228e4c3137260c9b930a49c98522e4c590726306b931635c98432e0c51770618bb831851c18a28e0c69070608e373026db98834dcc39a6e610d3731265b98632dcc5186e638bb730a75b1813ad8c31c6c604e363106db18a34d8c6196c628cb631a61b18c30d8c8976c648b3632059b18f2cd8c9156c640ab632051b18f28d8c0206a61cfb530c7da98a3cd4c49e6a620f3530c79a98c3ad4c59d6a640e3531a71a98f36d4c99a6a648d3532269a99034d4cb186a650c3530681a18140d0c59f68624fb430e7da18c3cd0c51e68620f3431c75a18d3ad0c61d68644e3431e71a19236d0ca1a68648d3432269a19532d0ca196865cc3432a61a19430d0c2a16660d0b330085998940ccc3a06661103331c7d998d3eccc71e66634f333187999933accc91d66644eb332871999238cccb1b66650db33266d999734ccca9a66650d3332e65999632ccca996661513230489918144c8c022646250b230e85918642c8c5a0646250323247d91913ec8c79f6464cf3231e7991963ac8cb9c64654e323306d919736c8cb1b64660d323306591804ac4c0a46260123130a8d898246c4c0236262513131089898744c4c322626310b131485898c40c4c99f62648fb13267989923cc4cb9d62660e313326d899934c4c125606052b030891818348c0c1246060523030091818746c0c323606111b03068d818246c0c5226062113030e89818644c0c721606310b032081818f40c0c72060658fb03287d81933ec0cb9e60658f3032a7981983ac0cc9c60660e303346d819936c0cc1b60664d303009d79864cbcc2a65e61132f3069979824cbcc0a65e6292af3129579884abcc3a55e6192af31691798a48bcc4a45e62122f30e91798e46bcc6a35e6311af3168d798a46bcc8225e63d12f31c89798d44bcc9a15e6490af32285799042bccaa05e65102f3268179993ebccc1f5e668f2f3327979983cbcce1d5e66ceaf33475799b38bcc02a5c6054ae300a5718650b8c2a85c61142e306a1718250b8c0a85c6293ae3129d71884eb8c3a75c6193ae30a9d718e4cb8c6a65c63132e3169971914ab8c8255c63d2ae31c95718d4ab8c8a45c64d1ae3248d719146b8cb225c65512e32889719344b8cc215c65d0ae33481719940b8cc205c674fae3387d719b3eb8ce9e5c670f2e304a9698154b4c02a5a6114ad306a5698252b4c0a95a6014ad30ea1698650b4c2a85a61142d306a1698250b4c5a75a6293ad3129d69884eb4c3a75a63d32d31c99698d4cb4c6265a6492ad3229569904ab4c7a55a64d22d32491699148b4c8245a63d22d32a8d699446b4c9a35a6491ad32e89699644b4caa25a65112d33085699a40b4cca05a66102d33a7d699c3eb4ce9e5a6015ac30aa9618454b0c1aa5860952c302a9618054b0c329586154ac308a5618352b0c129586054ac314a1618950b0c4285861d42c30ca1618c4eb0c5a7586293ac3249961914cb0c8265863d32c31c9961934ab0c925586452ac32891619348b0c9245865d1ac32a8d619446b0cc225865d12c32c89619a42b0cca1586610ac33681619a40b0cca058678fac33a7d618954acc42a5661d52b30ca9598554acc529566254ab310a5598752acc3295663542b318a1598b50acc528566413ab31e9d598d4eacca265664d32b3249959914caccba5566592ab32a9559944aaccba45665922b32a91599448accc235665d1ab33489599944accc22566710ab33685599a42accea05667102b33681599e3eacc729546354aa318a5518b52a8c5295464142a31ea1518e50a8c6a85464d3aa3249d51914ea8c8275463d3aa32e9951964ca8caa65465132a3309551974aa8cc24546691aa3328d519846a8cda25466912a33a85519c42a8cf205467502a322a1499050a4c7a85263942931aa149934ea4c927526453a932e9949964ca4caa6526612a933291499848a4cd23526651a933889499b44a4cea15267d02933c8149974ea0cb27506553a83289d41984ca0cd25506652a833691419a48a0cca4506711a83368d419d44a0ce225067d0a833c85419f40a0cd264e66532733895399b4a9ccea44e67122733691399d469cce234e67d12733c89399d4a98cfa44c67922633e8d319e4698d0214c67d22533c9129a04494d0a24868112434289198c7682dda0a76825da087681dda0676815da047680dda1274845d2107483dd20e74835d20c74861ca1772859ca1572851ca1372871c21b70869c21970861c21d6e871ba1b6e87db21e6c875b21c6c885aa206a885a220688899a216689592246488d9222648998a25628918a236289982256089182236089d7a265e8a972295c8a1722b5a8a96a295a8a16a2b588a962295880db3026cc05b3006cc2dab0a6ac25ab086ac1dab1168c41a30f68c39a30d68c559b1466c4d9b1764c59931962c618b1c5ec75731c5cc7d6b1e5ac756b2058c7d632156c815b2154c914b2352c894b2650c9543264ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage117 (q : ℕ) (lo : 1207039862 ≤ q) (hi : q < 1211234166) :
    Reach weight (range 132) 7 q :=
  certificate 1207039862 4194304 631 input117 (by decide +kernel) (by decide +kernel) q lo hi

private def input118 : ℕ := 0x226d23b1307543710e499b411e5d8341127973410c7d7b310c9d53212a994b2136815b11448d23110a997b0120897b01249d62f12c9d5af126a152e1449552b11c8a091247008d247e4554bd23c99e1095ae88baf7046d6b7230c1b11066d48f2f684a1532248b9890016ecc1877660c33b30241d18718e8c28c7462053a3025dc9842ce4c01572608a3930e4dc98a22e4c3917262c83931441c98920e4c410726307b93163dc98a1ee4c48f72608d3830069c18730e0c31870610c3830661c18230e0c51770624bb831259c18c2ae0c514706349b832049c18f24e0c81170618db730c65b98930dcc6976e630bb732055b99128dcc01d6c61ce3630c71b18538d8c19c6c624db630e6db18536d8c61a6c62cd3631469b18934d8c41a6c630cb631665b18c30d8c7976c648b3632259b1902ad8c9946c648a3630481a98140d4c51f6a620fb530c7da98b3cd4c49e6a620f3530e79a98c3ad4c91b6a644db53206da98e36d4c99a6a650cb532665a99530d4c0a0686010343187da18b3ed0c51f68620fb431679a18a3cd0c49e68640eb431e75a18d3ad0c79c6864cdb43206da19632d0ca9968650cb432665a19630d0ca98686190b330a85998442ccc1a1666090b331281998640ccc69f6663cf3331c7999933accc91d66654e3332871999636ccca1b6664cdb332e69999634ccca9a6665ccb33068d918246c8c0a36461913230a89918344c8c0a2646011323148591933ec8c91f64644fb23207d91923cc8cb9d64658eb232a7591943ac8cb9b64664d3230491898148c4c024626191b130a8d898446c4c1a3626091b13028d898046c4c4a26262113130e89898644c4c621626290b131e81898e40c4c62062654fb13267d89963cc4ca9e62650f313267989983ac4cb9d62664e3133071899a36c4cc9a6260d2b03049581814ac0c0256060d23030491818148c0c024606211b030e8d818546c0c5a26062913030e89818644c0c721606350b031885818b42c0c8206063d03031c8181963ec0ca9f6064cfb032c7981953cc0ca1e60660eb033471819938c0cc1c60668db03326d81884cbcc3a65e61932f30a9979844cbcc1a65e62d2af3149579894abcc4255e61d2af30c95798b48bcc5245e62122f31c8d798d46bcc6235e62d1af32089798f44bcc6a25e64d0af32485799142bccb205e65502f32681799a3ebccc9f5e660faf3347979993cbccc1e5e670eaf33675799b38bcc1a95c6094ae302a5718052b8c3285c61542e308a1718350b8c1285c60542e3149d71894eb8c4275c61d3ae31c99718d4cb8c6265c6452ae32095718f4ab8c7255c64922e32291719048b8c7a45c6511ae3268d719246b8c8a35c65d12e32c89719544b8cd205c66502e33081719d3eb8ce9e5c670f2e306a9698254b4c0aa5a60152d308a5698352b4c0a95a6014ad312a1698850b4c3285a61142d3169d698a4eb4c4a75a6213ad30e9d69904cb4c7a65a63932d3249569914ab4c8255a63d2ad32691699248b4c8a45a64122d31e91699646b4caa35a6511ad3268d699744b4cb225a65512d32889699942b4cc215a66902d33281699d3eb4ce9e5a6055ac300ad618654b0c2aa5861152c306a9618254b0c0aa5860152c30ea5618652b0c2a9586114ac306a5618252b0c0a95862d42c314a1618950b0c4285861d42c30ca1618e4eb0c6a7586313ac3169d618a4eb0c9265864532c32099618f4cb0ca255864d2ac3249561914ab0caa45865122c32691619248b0cba3586591ac32a8d619446b0cc225865d12c33485619942b0ce205866d02c33481619e3eb0c52a5662552b310a9598754acc32a5661552b316a5598a52acc4a9566214ab30ea5598e50acc6a85663142b316a1598a50acc8a7566413ab31e9d598e4eacc6a75665132b3269959924caccba5566592ab32a9559944aaccba45665922b32a91599846accd225666512b33089599c42accda15667502b33881598e52a8c6a9546314aa316a5519150a8c8285463d42a31ca1518d50a8c9a7546493aa3229d51904ea8cba65465932a32a9951944ca8cc255465d2aa33291519848a8cd23546651aa33889519b44a8cd22546750aa33e81519e40a8c92852645429320a1498f50a4ca275264d3a93249d49914ea4cba65265932932a9949994aa4cc255266522933091499b46a4cd23526651a933889499b44a4cea15267d02933c8149974ea0cb27506553a83289d41994ca0cc26506692a833295419b48a0cd245066522833a8d419c46a0cda35067512833e85419e42a0cda64e66932733299399c4a9ccda54e67522733891399b489ccea34e67d12733c89399e4a98cea54c67d22633c91319f4698cf234c6810a633e91299e4894d0224a6811a43428921a04490d0a246631da0b76829da0976821da0776819da0576811da1374849d21174841d20f74839d20d74831d2187285dca1672855ca1472871c21b70869c21970861c21d6e871ba1b6e87db21e6c875b2216a881aa2168881a223668899a216689592246488d9222648998a25628918a23628998225608918223608a17a275e8997a2b5c8a972295c8a1722b5a8a96a295a8ad622a588a562036cc09b3016cc01b30c6ac2dab0a6ac25ab086ac1dab1168c41a30f68c39a30d68c559b1466c4d9b1864c5d931962c618b1a60c757b1c5ec75731c5cc7d6b1e5ac756b2058c855b2154c914b2352c894b2650c9543264ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage118 (q : ℕ) (lo : 1211234166 ≤ q) (hi : q < 1215428470) :
    Reach weight (range 132) 7 q :=
  certificate 1211234166 4194304 650 input118 (by decide +kernel) (by decide +kernel) q lo hi

private def input119 : ℕ := 0x734bdb08738c1a08348b1a08d42b1a09438b5988852b5788154ad78904cb5709548b1709452a9709650ad68a44aa160942f0c8b2082439240210a9e90f56f08baf704855b8244a9b91764d08e316440053b30225d9820eecc2867660483a30639d18618e8c48b746145ba30c29d1822ee4c1967260cab930455c98128e4c313726149b931249c98824e4c5917262483930e61c18530e0c19870608c383165dc1892ee0c39770630b3831659c18c2ae0c59570628ab831451c18f22e0c79070614e3730e6db98636dcc49a6e61cd3730c65b98c30dcc4986e63cbb732059b98e2cdcc6966e640a3731e51b9843ad8c11d6c624e3630c71b18a36d8c59a6c630cb631665b18a32d8c6986c648bb632459b1912cd8c8956c64ca3632251b18240d4c0206a62cfb53107da98a3cd4c49e6a638eb531875a98f38d4c71c6a634e353226da99036d4c99a6a648d3532a65a99232d4cb986a654c3532861a98042d0c2206860d03430281a18040d0c61f6862cfb43147da1903ad0c69d68648e3431e71a19336d0c89b68640db432869a19334d0cb196864ccb430089998742ccc3216660d0b330285998740ccc81f6663cfb331c7d99903cccc79e66638f333287599933accc91d66644eb332c71999538ccc99c66658db33286d999832cccb996660d1b23028d918644c8c2a26461113230689918144c8c4a1646210b23188191933ec8c91f64644fb23267991923cc8c89e64658eb232875919838c8cb9c64660db233269919834c8c0a5626012b130491898048c4c3a3626191b130a8d898446c4c1a3626091b131089898744c4c3226261513131a85898c42c4c8206263903131a8189963ec4ca9f62650fb13267d89973cc4ca9e62660eb133271899838c4cd1b62664db13089581814ac0c0256061523030891818348c0c1246060523030091818946c0c4236061d1b030a8d818446c0c5226062513031089818744c0c721606350b031885819140c0c8206063d03031c8181963ec0ca9f60650fb032e7981963cc0ca9e60664eb033075819a38c0cc9c60660e303346d819936c0c1275e6053af3009d79884cbcc3a65e62d2af3149579894abcc4255e61d2af31891798b48bcc5245e62522f31c8d798d46bcc6235e64512f32089798f44bcc7225e6510af32485799740bccb205e65502f32881799a3ebccc9f5e660faf3347979993cbcce1d5e66ceaf304a9718154b8c02a5c6114ae306a5718252b8c0a95c6014ae310a1718750b8c3285c61542e308a1718350b8c1285c62d3ae3149d71894eb8c4275c61d3ae31e99718e4cb8c6a65c63132e3249571904ab8c7a55c64922e32291719048b8c7a45c6511ae3268d719246b8cba25c65912e32a89719444b8cc215c66902e33281719d3eb8ce1f5c674f2e308a9698354b4c12a5a60552d300a9698552b4c2295a60d4ad304a5698152b4c0295a62542d310a1698750b4c3285a61542d308a1698c4eb4c5a75a6293ad3129d69884eb4c8265a63d32d31c99698d4cb4c9a55a6492ad3229569904ab4c7a55a64d22d32491699148b4cb235a6551ad3288d699346b4cba25a65912d32a89699a42b4cca15a6610ad33481699940b4ce9f5a674f2d306ad618256b0c0ab5861d52c30ca9618554b0c22a5860d52c304a9618154b0c4295861d4ac30ca5618552b0c2295860d4ac316a1618a50b0c4a85862142c30ea1618e4eb0c6a7586313ac3169d61924cb0c8a65864132c31e9961954ab0ca255864d2ac32495619648b0caa45865122c32691619746b0cb23586551ac3288d619844b0cd21586650ac33881619b40b0cf1f5862d52b314a9598954acc42a5661d52b30ca9598c52acc5a9566294ab312a5598852acc7285663542b318a159914eacc8275663d3ab31c9d598d4eaccb265665532b3289959934caccba5566592ab32a9559944aaccba45665922b32a91599946accc235666912b33289599d42acce215666d0ab33a81599c40acc729546354aa318a5519250a8c8a85464142a31ea1518e50a8c9a7546493aa3229d51974ca8cb265465532a33095519948a8cc24546691aa3328d519c44a8cda2546750aa33e81519e40a8c92852645429320a1498f50a4caa7526513a93269d49924ea4cc265265d32932c9949994aa4cc255266922933291499848a4cda3526691a93328d499d44a4ce225266d12933c85499d42a4cfa05267902932e9d41964ea0caa7506513a83349941994ca0cc265066d2a83349541994aa0ce245066d22833491419d46a0ce235066d1a833a89419f42a0cf215066d3273349939994c9ccea54e6712a733695399d489cce244e66d22733a8d399f449ccf224e67d2a633c95319f4898cf244c67d1a634085319f4894d0234a6851253408929a04690d0a24868112434289198d76831da0b76829da0976821da0776819da057684dd21274845d2107483dd20e74835d2187285dca1672855ca1472871c21b70869c21970861c21e6e875ba1c6e86dba1f6c879b21d6c885aa206a885a2206888d9a22668859a25648919223648899226628958a246288d8a26608958224608a17a275e8ad722a5c8a572285c8ad6a2a5a8a56a2b588a962046cc0db3026cc05b3006cc31ab0b6ac29ab096ac21ab076ac45a31068c3da30e68c599b1566c519b1366c65931864c5d931962c618b1a60c757b1c5ec75731c5cc816b1f5ac796b2058c855b2254c85532452c8d4b2750c9943264ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage119 (q : ℕ) (lo : 1215428470 ≤ q) (hi : q < 1219622774) :
    Reach weight (range 132) 7 q :=
  certificate 1215428470 4194304 654 input119 (by decide +kernel) (by decide +kernel) q lo hi

private def input120 : ℕ := 0x4a056dc4a2452d04a2352d0499560cc471d60c849a354c84c2550c84a1a5cc4502550c04f2550c049235ab8452a56b8402a56b84a1e8445cdc2222a5f91b48fc8d247e46933d232a5e11d52ec92a970439937224c5b91960d88fad6c40c53b30821d98310ecc2877660083a30e39d1841ce8c18e7460473a30e35d1831ae8c30c746185ba31029d18828e4c2147260ca3931649c98922e4c6107262c8393163dc98d1ce4c11a7061cc383145dc18b2ae0c8127063893830275b9803adcc11c6e61cdb730c6db98436dcc49a6e61cd3732059b9902adcc01f6c61ceb630c75b1843ad8c49c6c620e3630c71b18b36d8c51b6c618db631669b18d32d8c5996c64cbb630881a98340d4c39f6a63ceb532271a99038d4c79c6a648db53206da99434d4c91a6a644d3532865a99730d4ca986a650c3530285a18042d0c61f6862cfb431679a1913ad0c81d68634eb432671a19238d0c79c6864cdb43226da19534d0ca1a6865ccb432865a19730d0c1226660513330e85998b40ccc4206661d0333207d998f3eccc69f66640f3331c7999943accc99d66658e3332871999338cccb9b66658db33286d999734cccc196660d1b23028d918046c8c3a26461913230689918e40c8c6a0646310323168191923ec8c89f64650f323247991973ac8cb1d64654eb23326d919934c8c0a5626012b130691898248c4c024626211b130e8d898546c4c223626091b131689898944c4c721626350b132081898e40c4ca1f6264cfb132c7989943cc4cc1d62668e3133071899a36c4cc9b6260133030a9581834ac0c125606052b030095818548c0c2246060d23030491818148c0c4a3606211b030e8d818546c0c6226062d13031289818844c0c7a1606390b031885819240c0c8a06064103031e8181973ec0cb1f60654fb03287d81963cc0ca9e60650f303327581983ac0cd1c60664e303069d79824ebcc0a75e6013af3129979884cbcc3a65e61932f31895798b4abcc5255e6252af31891798b48bcc5245e62522f31e8d798e46bcc6a35e6311af32289799044bcc7a25e6550af32885799342bccba05e65902f32a81799440bccd1f5e664faf33875798354b8c12a5c60552e308a5718352b8c1295c6054ae312a1718850b8c3a85c61942e30aa1718450b8c5a75c6293ae3129d71884eb8c8265c63d32e31c99718d4cb8c9255c6452ae32095718f4ab8c9a45c64922e32291719048b8c7a45c6591ae32a8d719446b8c9a35c65d12e32c89719444b8cca15c6610ae33481719940b8ce9f5c674f2e300ad698554b4c22a5a60d52d304a9698154b4c02a5a6194ad30aa5698452b4c1a95a6094ad302a5698052b4c5285a62542d310a1698750b4c3285a61542d3189d698b4eb4c5275a6253ad3229969904cb4c7a65a63932d31a9969934ab4c9255a6452ad32095699448b4c9a45a64522d32e8d699646b4caa35a6511ad32e89699644b4caa25a6690ad33285699842b4cda05a66902d33281699e3eb4ce9f5a60d5ac304ad618156b0c02b5862152c30ea9618654b0c2aa5861152c306a9618254b0c0aa586254ac310a5618752b0c329586154ac308a5618c50b0c5a85862942c312a1618e4eb0c6a7586313ac3269961924cb0c8a65864132c31e9961954ab0ca255864d2ac32e91619648b0caa45865122c32691619746b0cb23586551ac33089619b42b0cd21586650ac33881619b40b0cf1f5862d52b314a9598954acc42a5661d52b318a5598b52acc529566254ab31ca1598d50acc628566493ab3229d59904eacc7a75665932b32a9959944cacc9a65665d2ab32c9559954aaccc245665d22b32c91599946accc235666912b33289599d42acce215666d0ab33a81598e52a8c6a9546314aa324a1519150a8c8285463d42a3289d51934ea8c927546453aa32e9951964ca8caa6546652aa33095519a48a8cca45466122a3368d519a46a8cca35467112a33689519e42a8cea15467d02a33c81519350a4c92852645429320a1498f50a4cb27526553a93289d49934ea4cc265265d3293349549994aa4cc255266922933291499848a4ce235266d1a93348d499d44a4ce225266d12933e85499e42a4cfa05267902932e9d41964ea0caa7506693283329941984ca0cda5506692a833295419c48a0cda45066922833a8d419c46a0cf225067512833e85419e42a0ce264e66d32733499399d4a9cce254e66d2a733a91399c489ccf234e6751a733e89399e449ccfa54c6792a633e91319e4898cfa34c6811263408d29a14494d0224a6811a43428921a04490d0a246639da0d76831da0b76829da0976821da0776819da1374849d21174841d20f74839d20d74865ca187285dca1672855ca1472875c21c7086dc21a70865c21e6e875ba1c6e86dba1f6c879b21d6c885aa206a885a2206888d9a22668859a25648919223648899226628958a246288d8a26608958224608a17a275e8ad722a5c8a5722b5a8a96a295a8ad622a58815b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab086ac45a31068c3da30e68c599b1566c519b1366c65931864c5d931962c69831d5ec717b1e5cc75731c5cc816b1f5ac796b2058c855b2254c85532452c8d4b2750c9943264ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage120 (q : ℕ) (lo : 1219622774 ≤ q) (hi : q < 1223817078) :
    Reach weight (range 132) 7 q :=
  certificate 1219622774 4194304 629 input120 (by decide +kernel) (by decide +kernel) q lo hi

private def input121 : ℕ := 0x124d53a11e953b811e717b411e816341146d833128815b3130755b311e4d8b210aa56301368163012a9962e146993ae1245e190d450886278046cfc023691f11750f488ac7648d23b222b9c92252e486346c47d6b6242b1b12756cc8289766104bb30221d98322e8c30e746086ba30c31d18814e8c11772614b3930a55c9822ae4c29472610a393144dc98626e4c592726288b931245c98e20e4c60e72600e3830469c18132e0c41870618c3831459c18d28e0c614706409b831c4dc19022e0c21d6e60ceb73106db98436dcc5196e630c3732459b98e2cdcc9156e640ab73027db1833ad8c51c6c61ce3630a71b18b36d8c51b6c624db631c69b18d34d8c59a6c628d3631a65b18f30d8c9976c648bb632259b1942ad8c9956c644ab632651b18042d4c2206a60903530281a98040d4c59f6a624f3532075a99038d4c79b6a654d3532669a99532d4ca196a64ccb532e61a99530d4c1a16861903430881a18340d0c0a068630fb43167da18a3ed0c71e68634f3431879a18b3cd0c79d68638eb432471a19634d0c1a26660913330e85998542ccc520666250333227d998f3eccc71f66648f3332a7599933acccb9c66658e3332871999736cccb1b66654db333069999734cccc19666012b230a8d918146c8c0236462113230e89918644c8c2a2646310b231685918e40c8c6a0646310323287d91933ec8c91f6464cf323247991973ac8cb1d64654eb233071919936c8cc1b646112b13069589824ac4c0a5626012b130891898348c4c1246260523130091898846c4c3a3626191b130a8d898446c4c5a26261d13131a85898c42c4c8206265cfb132c7d89953ec4ca1f6265cf3132a7989943cc4cc9d62660eb133471899938c4cc1c62664db13029981804cc0c125606012b030e91818648c0c2246060d23030491818148c0c4a3606211b030e8d818646c0c2a36063113031289819042c0c7a1606390b031a85819240c0c8a06064103031e8181973ec0cb1f60654fb032e7981963cc0ca9e60668eb03327581983ac0cc9c60668db03089d79834ebcc1275e6053af3009d798a4cbcc4a65e62132f30e9979864cbcc2a65e6312af3149579894abcc6a45e62d22f31491799046bcc7a35e6391af31a8d799244bcc8a25e64112f31e89799642bccaa15e6510af32685799740bccb205e65502f32881799a3ebccc9f5e66cf2f3347979993cbcce1d5e66ceaf308a9718354b8c12a5c60552e300a9718552b8c2295c60d4ae304a5718152b8c0295c62542e310a1718750b8c3285c61542e3189d718b4eb8c5275c6253ae32099718f4cb8c7265c63532e3269571924ab8c8a55c6412ae31e95719348b8c9245c64522e32c8d719546b8ca235c64d1ae32e89719644b8cd215c6650ae33085719a40b8cca05c674fae33a79718056b4c2aa5a61152d306a9698254b4c0aa5a60152d30ea5698652b4c2a95a6114ad306a5698252b4c0a95a62d42d314a1698950b4c4285a61d42d30ca1698c4eb4c5a75a6293ad3249969914cb4c8265a63d32d3269569924ab4ca245a64922d32e8d699646b4caa35a6511ad33089699744b4cd215a6650ad33881699b40b4cd205a678fad308ad618356b0c12b586055ac300ad618954b0c42a5861d52c30ca9618554b0c22a586254ac310a5618752b0c329586154ac318a1618b50b0c5285862542c31e9d618e4eb0c6a7586313ac3269961924cb0c8a6586592ac32a9561944ab0c9a55865d22c32c91619548b0ca24586611ac32e8d619944b0cc225866d0ac33485619d40b0ce205866d02c33c7d618c54acc5aa5662952b312a9598854acc6295662d4ab314a5598952acc8285663d42b31ca1598d50acc628566493ab3229d59904eacc7a75665d32b32c9959954cacca265665d2ab32c9559954aaccc245665d22b3348d599946accc235666d12b33489599944accea1566710ab33685599d40acc8295463d4aa31ca5518d52a8c9285464542a320a1518f50a8caa7546513aa3269d51924ea8cc265465d32a32c9951994aa8cc255466922a33291519848a8cda3546691aa3328d519d44a8ce225466d12a33c85519f40a8cf205464d429324a1499150a4c828526593a932a9d49944ea4c9a75266132932e99499a4aa4cca5526612a933491499948a4ce235266d1a93348d499d44a4ce225267d0a933c85499f40a4cf205265d3a832c9d41954ea0cd265066532833895419b4aa0cd255067122833691419d46a0ce235067912833e85419c4c9ccda64e66932733a95399c4a9ccea44e67122733e8d399e469ccfa24e67912734085399f4a98cf254c67d22633c9131a04498d0234a6851253408929a04690d0a248639da0d76831da0b76829da0976821da0776851d21374849d21174841d20f74839d20d74865ca187285dca1672855ca1d70871c21b70869c2197087dba1e6e875ba1c6e87db21e6c875b2216a881aa2268885a2206888d9a226689592246488d9226628958a246289982256089182285e89d7a2b5c8a972295c8ad6a2a5a8a56a2b58815b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab1268c45a31068c3da30e68c599b1566c519b1964c61931962c6d831a60c757b1c5ec79731d5cc7173205ac7d6b1e5ac85632058c895b2156c89532154c954b2452c8d4b2750c9943264ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage121 (q : ℕ) (lo : 1223817078 ≤ q) (hi : q < 1228011382) :
    Reach weight (range 132) 7 q :=
  certificate 1223817078 4194304 640 input121 (by decide +kernel) (by decide +kernel) q lo hi

private def input122 : ℕ := 0x224ade095469db09e4295b08b32b9a89c3ea5a88e26c9a0883ac1a09632b5a0a04695a08e3cb9989d469598824cb5909148ad90884ebd80a24c9d80a04ca178a34a99789c4ead608631108721844411c121e9a0114490090277843d63b224c5c11960d8912d6a48183320829d98114ecc1077660493a30049d18022e8c38e7460c73a30c35d18718e8c0177260cb3931251c98828e4c5937261c9b931649c98c22e4c5117263883931841c98136e0c19970604cb831061c18730e0c59770628bb831c55c18c2ae0c714706408b830471b98836dcc31b6e624d3730e69b98e30dcc8976e640bb732059b98f2cdcc9156e6489b73067db1823ed8c21e6c60cf3630079b1883ad8c31d6c614eb631671b18a38d8c31c6c62cdb63126db18d34d8c61a6c634cb631865b19130d8c9176c64cb3632459b1942ad8c9946c6050b530085a98540d4c2206a6010353187da98b3ed4c51f6a624fb532275a98f3ad4c99b6a644db532c69a99434d4cb996a658cb532a65a99730d4cb186a654c3530685a18042d0c0a068638fb43187da18b3ed0c71e68634f3431879a1923ad0c89d6863ceb432671a19238d0c89c68650db432869a19732d0cb196860913330289998044ccc4a16661d0b33108199913eccc81f6663cfb332479998f3ccccb1d66650eb332675999638ccca9c66650e3332e6d999636ccca9b66660d3330095918348c8c1246460523230091918646c8c2236460d1b23028d918944c8c4226461d13230c89918544c8c5a16463d03231c8191953ec8ca1f6464cfb23247d91963cc8ca9e64650f323267991983ac8cb9d64660e323346d919836c8cc9a6460133130a9589844ac4c1a5626092b130295898648c4c1a46260923130291898048c4c4a3626211b130e8d898c44c4c5a26262913131289898e42c4c9206264503132e7d89963ec4ca9f62650fb132e7989983ac4cd1c62664db13069981814cc0c026606192b030a9581824ac0c4246061d23030c91818348c0c124606291b03108d818746c0c3236062d13031489819142c0c821606390b031a85819340c0c9206064503032081818f40c0cb9f60658fb032a7d81973cc0cc9d60660eb033671819938c0c0285e6153af3089d79834ebcc1275e6053af31699798a4cbcc4a65e6312af31695798a4abcc6a45e63122f31691798a48bcc8235e63d1af31a8d799244bcc8a25e64112f31e89799642bccaa15e6510af32685799740bccb205e65502f3347d79993ebccd9e5e668f2f33279799c3abcc02b5c61552e308a9718354b8c12a5c60552e300a9718652b8c2a95c6114ae306a5718252b8c0a95c6014ae314a1718950b8c4285c61d42e30ca1718550b8c6275c62d3ae3149d71894eb8c8a65c64132e31e99718e4cb8c6a65c64d2ae3249571914ab8ca245c64d22e32491719746b8cb235c6551ae3288d719744b8cb225c6690ae33285719842b8cda05c66902e33281719e3eb8ce9f5c6055ad300ad698654b4c2aa5a61152d306a9698254b4c0aa5a6214ad30ea5698652b4c2295a60d4ad302a5698b50b4c5285a62542d310a1698750b4c7275a6353ad3189d698b4eb4c9265a64532d32099698f4cb4ca255a64d2ad3249569914ab4caa45a65122d32691699248b4cba35a6591ad32a8d699446b4cc225a65d12d33485699942b4ce205a66902d33c7d698456b0c1ab586095ac302ad618056b0c4aa5862152c30ea9618654b0c2aa586294ac312a5618852b0c3a9586194ac318a1618b50b0c528586413ac31e9d618e4eb0c6a75864d32c3249961914cb0cba5586592ac32a9561944ab0cba45865922c32a91619448b0cc235865d1ac33489619944b0cc22586710ac33685619a42b0cea05867102c33681619e3eb0c62a5662d52b314a9598954acc6a9566314ab316a5598a52acc8285663d42b31ca1598d50acc9a7566493ab3229d59904eacc7a75665d32b32c9959954cacca26566612ab32e95599848accba4566691ab3328d599846accda25666912b33289599d42acce215667902b33a81599052a8c7a9546394aa31aa5519350a8c9285464542a320a1518f50a8cb27546553aa3289d51934ea8cc265465d32a3349551994aa8cc255466922a33291519c46a8cda3546691aa33a89519c44a8cda25467d0aa33c85519f40a8cf205464d429324a1499150a4cba7526593a932a9d49944ea4c9a7526613293349549994aa4cda45266922933291499c46a4cda35267512933889499f42a4cf215267d0293309d41974ea0cb275066932833299419c4aa0cda55067122833691419d46a0cfa25067912833899399b4c9ccea54e6712a733a91399f469ccf234e67d12733c8939a0429ccfa54c6792a633e91319e4898d0224c6811a53428929a04494d0a3486811a434289218678839da0d76831da0b76829da0976821da0776855d2147484dd21274845d2107483dd21a72865ca187285dca1672875c21c7086dc21a70865c21f6e879ba1d6e871ba1f6c879b2216a881aa2268885a220688919a23668899a266489592246488d9226628958a246289982256089182285e89d7a2b5c8a972295c8b16a2b5a8a96a295a8ad62066cc15b3046cc0db3026cc05b3006cc35ab0c6ac2dab0a6ac25ab1268c45a31068c3da31766c599b1566c519b1964c61931b60c69831e5ec757b1c5ec7d731e5cc7573205ac7d6b1e5ac85632058c895b2156c89532154c954b2452c8d4b2750c9943264ece1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage122 (q : ℕ) (lo : 1228011382 ≤ q) (hi : q < 1232205686) :
    Reach weight (range 132) 7 q :=
  certificate 1228011382 4194304 654 input122 (by decide +kernel) (by decide +kernel) q lo hi

set_option maxHeartbeats 3000000 in
private theorem group0 (q : ℕ) (lo : 1047656310 ≤ q) (hi : q < 1097987958) :
    Reach weight (range 132) 7 q := by
  by_cases h79 : q < 1051850614
  · exact coverage79 q (by omega) h79
  by_cases h80 : q < 1056044918
  · exact coverage80 q (by omega) h80
  by_cases h81 : q < 1060239222
  · exact coverage81 q (by omega) h81
  by_cases h82 : q < 1064433526
  · exact coverage82 q (by omega) h82
  by_cases h83 : q < 1068627830
  · exact coverage83 q (by omega) h83
  by_cases h84 : q < 1072822134
  · exact coverage84 q (by omega) h84
  by_cases h85 : q < 1077016438
  · exact coverage85 q (by omega) h85
  by_cases h86 : q < 1081210742
  · exact coverage86 q (by omega) h86
  by_cases h87 : q < 1085405046
  · exact coverage87 q (by omega) h87
  by_cases h88 : q < 1089599350
  · exact coverage88 q (by omega) h88
  by_cases h89 : q < 1093793654
  · exact coverage89 q (by omega) h89
  exact coverage90 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group1 (q : ℕ) (lo : 1097987958 ≤ q) (hi : q < 1148319606) :
    Reach weight (range 132) 7 q := by
  by_cases h91 : q < 1102182262
  · exact coverage91 q (by omega) h91
  by_cases h92 : q < 1106376566
  · exact coverage92 q (by omega) h92
  by_cases h93 : q < 1110570870
  · exact coverage93 q (by omega) h93
  by_cases h94 : q < 1114765174
  · exact coverage94 q (by omega) h94
  by_cases h95 : q < 1118959478
  · exact coverage95 q (by omega) h95
  by_cases h96 : q < 1123153782
  · exact coverage96 q (by omega) h96
  by_cases h97 : q < 1127348086
  · exact coverage97 q (by omega) h97
  by_cases h98 : q < 1131542390
  · exact coverage98 q (by omega) h98
  by_cases h99 : q < 1135736694
  · exact coverage99 q (by omega) h99
  by_cases h100 : q < 1139930998
  · exact coverage100 q (by omega) h100
  by_cases h101 : q < 1144125302
  · exact coverage101 q (by omega) h101
  exact coverage102 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group2 (q : ℕ) (lo : 1148319606 ≤ q) (hi : q < 1198651254) :
    Reach weight (range 132) 7 q := by
  by_cases h103 : q < 1152513910
  · exact coverage103 q (by omega) h103
  by_cases h104 : q < 1156708214
  · exact coverage104 q (by omega) h104
  by_cases h105 : q < 1160902518
  · exact coverage105 q (by omega) h105
  by_cases h106 : q < 1165096822
  · exact coverage106 q (by omega) h106
  by_cases h107 : q < 1169291126
  · exact coverage107 q (by omega) h107
  by_cases h108 : q < 1173485430
  · exact coverage108 q (by omega) h108
  by_cases h109 : q < 1177679734
  · exact coverage109 q (by omega) h109
  by_cases h110 : q < 1181874038
  · exact coverage110 q (by omega) h110
  by_cases h111 : q < 1186068342
  · exact coverage111 q (by omega) h111
  by_cases h112 : q < 1190262646
  · exact coverage112 q (by omega) h112
  by_cases h113 : q < 1194456950
  · exact coverage113 q (by omega) h113
  exact coverage114 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group3 (q : ℕ) (lo : 1198651254 ≤ q) (hi : q < 1232205686) :
    Reach weight (range 132) 7 q := by
  by_cases h115 : q < 1202845558
  · exact coverage115 q (by omega) h115
  by_cases h116 : q < 1207039862
  · exact coverage116 q (by omega) h116
  by_cases h117 : q < 1211234166
  · exact coverage117 q (by omega) h117
  by_cases h118 : q < 1215428470
  · exact coverage118 q (by omega) h118
  by_cases h119 : q < 1219622774
  · exact coverage119 q (by omega) h119
  by_cases h120 : q < 1223817078
  · exact coverage120 q (by omega) h120
  by_cases h121 : q < 1228011382
  · exact coverage121 q (by omega) h121
  exact coverage122 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem covered (q : ℕ) (lo : 1047656310 ≤ q) (hi : q < 1232205686) :
    Reach weight (range 132) 7 q := by
  by_cases h0 : q < 1097987958
  · exact group0 q (by omega) h0
  by_cases h1 : q < 1148319606
  · exact group1 q (by omega) h1
  by_cases h2 : q < 1198651254
  · exact group2 q (by omega) h2
  exact group3 q (by omega) hi

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
