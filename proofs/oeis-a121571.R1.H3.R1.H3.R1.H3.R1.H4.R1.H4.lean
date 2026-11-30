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
private def input123 : ℕ := 0x3975ce043a254e046195adc462550d8479362d444a358d04c1c58cc4ea150cc41235ec844a35ac84e2058c04c2656c04f2454b844aa56b4512552b451a550b045198844134023882010954f890247a48d439226c5c11e5ad88d3268485834246b5a1245ec8818c7660463b3081dd9861ee8c28f746107ba31039d1851ce8c48d746146ba30461c9822ee4c41672610b3931055c9862ae4c39472618a393164dc98a26e4c68e72610db83006dc18532e0c5987061cc3831c59c18f28e0c7937064493830475b9803adcc31c6e624db73106db98636dcc59a6e620d3731465b98e30dcc6986e644bb732059b9932adcc9156e648a3732251b9823ed8c21e6c60cf3630279b1863ad8c29d6c62ce3631471b18a36d8c49b6c63ccb631c65b19030d8ca176c64cbb632a59b1942cd8c1a16a6010b530481a98c3cd4c91d6a640eb532671a99238d4c89c6a640e353286da99236d4c89b6a65cd3532a69a99434d4cb996a654cb532865a99730d4c2216860d0b430085a18840d0c3a06861503430681a18e3ed0c69f6862cfb431c79a1923ad0c89d68650e3432671a19436d0cb1a68650d3432e65a18544ccc2226660d13330489998144ccc4a16661d0b330c85998542ccc5a0666250333247d99913eccc79f6664cf3332e7599953accc99d66658e3332a71999438cccc1b6665cdb332c6d999934cccc1a66660cb33049591814ac8c0256460d23230491918048c8c3a3646191b23048d918146c8c5226462513231089918744c8c322646390b231a85918c42c8c7a06463903231a8191963ec8ca9f64650fb23267d91963cc8ca1e6464cf323307591973ac8cc9c64660e323326d91814cc4c026626152b13089589834ac4c125626052b130095898748c4c3246261123130491898148c4c4236261d1b130c8d898c44c4c5a26262913132085898e42c4c6a16264903132281899040c4c7a06265cf3132c79899a3ac4cc1d62668e313327189844cc0c0a66060133030e9581864ac0c2256060d2b03049581814ac0c4246061d23030a91818448c0c523606251b03108d818746c0c6a26063113031689818a44c0c8a1606410b032681819140c0c82060660fb03307981973cc0cd1d60664eb033471818050bcc2a75e6113af3069d79824ebcc0a75e6013af31699798a4cbcc4a65e62132f31a95798c4abcc5a55e6292af31c91798d48bcc6245e6451af3208d798f46bcc7235e6351af32689799144bcc8225e63d12f32e85799542bcca215e65d02f32c81799540bccd9f5e668faf3327d799c3cbccd9e5e668f2f33875798056b8c32a5c61552e308a9718354b8c12a5c60552e30ea5718652b8c2a95c6114ae306a5718252b8c0a95c62d42e314a1718950b8c4285c61d42e30ca1718c4eb8c5a75c6293ae3249971914cb8c8265c63d32e3269571924ab8c8a55c65122e32691719248b8cba35c6591ae32a8d719844b8cba25c6690ae33285719c40b8cda05c66902e33c7d718356b4c12b5a6055ad300ad698754b4c32a5a61552d308a9698354b4c12a5a60552d312a5698852b4c3a95a6194ad308a5698352b4c6285a62d42d314a1698950b4c4285a6393ad31a9d698c4eb4c5a75a64d32d3249969914cb4c8265a63d32d32a9569944ab4c9a55a6492ad32c91699548b4ca245a64d22d32e8d699646b4caa35a66112d33685699a42b4cca15a67102d33681699e3eb4c32b586155ac308ad618356b0c12b586055ac300ad618a54b0c4aa5862152c30ea9618654b0c2aa5862d4ac314a5618952b0c4295861d4ac31ca1618d50b0c6285862d42c314a161904eb0c7a7586393ac31a9d61944cb0c9a65864932c3229961974ab0cb25586552ac32895619748b0cb245865522c32891619846b0cd225866512c33089619c42b0cda15867502c33881619e3eb0c62a5662d52b314a9598e52acc6a9566314ab316a5598a52acc8a85664142b31ea1598e50acc6a85664d3ab3249d59914eacc8275665d32b32c9959954cacca26566612ab32e95599848accd23566651ab33889599b44accd22566750ab33e81599e40acc8a9546414aa31ea5518e52a8c6a95464d42a324a1519150a8c828546593aa32a9d51944ea8c9a75466132a3349551994aa8cc255466922a33291519c46a8cda35467512a33889519f42a8cf215467d02a33c81519450a4c9a852649429322a149974ea4cb27526553a93289d49994ca4cc26526692a933295499b48a4cd245266522933a8d499c46a4cda35267512933e85499e42a4cfa0526613a832e9d419b4ca0cd265066532833895419b4aa0cea45067122833691419d46a0cfa25067912833a99399c4c9ccda64e6752a733a91399f469ccf234e67d12734085399f4a98cf254c67d22633c9131a14498d0224c6851a53408d29a14494d0a3486811a43428921867883dda0e76835da0c7682dda0a76825da1674855d2147484dd21274845d2107483dd21a72865ca187285dca1d70871c21b70869c21f6e879ba1d6e87db21e6c889aa216a881aa2268885a220688919a23668899a266489592246488d9226628958a246289d82266089582295e8a17a275e8ad722a5c8a5722c5a8ad6a2a5a8ad62066cc15b3046cc0db3026cc05b30e6ac35ab0c6ac2dab0a6ac25ab1268c45a31068c5d9b1666c559b1964c61931a62c6d831a60c797b1d5ec717b1f5cc79731d5cc816b1f5ac85632256c855b2254c85532552c914b2352c9d432650ce1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage123 (q : ℕ) (lo : 1232205686 ≤ q) (hi : q < 1236399990) :
    Reach weight (range 132) 7 q :=
  certificate 1232205686 4194304 653 input123 (by decide +kernel) (by decide +kernel) q lo hi

private def input124 : ℕ := 0x1c409db08828c9a8864ca9a89944a5a88544b1a09836b198914aa998923ebd90933ab9909a3abd80a14ea1789a48b168a44ea5608d2514881688468dc22347a01194ef88f247c48143b222b5d11854e891a57444d8b8214d5b10f68d888336c46183623cb9b12162c88004786081bc3000de18418ecc00c766145bb30429d98712ecc1897661443b30a1dd98026e8c1127460093a30445d18122e8c0117460483a30e39d1861ce8c40d7462863a30065c98230e4c2177260cbb93045dc9852ce4c4957261cab930c55c98628e4c593726289b931a49c9803ae0c19c70608e3830271c18136e0c31a70614d3830669c18932e0c39970628c3830e61c18e2ee0c59770630b3831a51c1803cdcc29d6e60ceb731271b98738dcc31c6e610e3730c6db98b34dcc49a6e63cc3731c61b98d30dcc6186e648bb73225db9922cdcc8966e64cab732251b9813ed8c01f6c614f3630279b18a3ad8c29d6c630e3631671b18a38d8c41c6c62cdb631a69b18c34d8c8196c63ccb631c65b19130d8c8186c63cc363285db1932ed8c9176c64cb3632855b18442d4c1a16a60d03530481a98d3ed4c61f6a634f3531879a9923ad4c89d6a640eb532271a99436d4cb9a6a654d3532869a99532d4ca196a6110b430685a18042d0c32068634fb43187da1903cd0c71e68630f3432675a1923ad0c89d6863ceb432871a19338d0c91c68658db432a6da19632d0c1236661913330a89998344ccc1226660513330089998b42ccc4a16661d0b331881998940ccc99f66648fb33227d998f3eccc99e66648f333207999973acccb1d66654eb332e71999538cccc1b6665cdb333269999834cccc196660d2b23049591814ac8c0256461123230691918248c8c0a4646012323108d918746c8c323646151b23088d918146c8c5a26462913231289918644c8c721646350b231685918f40c8c6a06465cfb232c7d91953ec8ca1f6464cfb232e7991963cc8cc1d64668e3233271919838c8cc9b6460d3313049989814cc4c026626192b130a9589804ac4c4246261d23130c91898548c4c2246260d23130491898148c4c5a3626291b13128d898846c4c3a36263113131689898a44c4c8a1626410b131c85898d42c4c9a06264903132281899040c4c7a06265cfb132c7d89953ec4cc1e6265cf3132c79899a3ac4cc1d6266ce3133471899938c4cd1b626113303069981824cc0c0a6606013303109581874ac0c325606112b031291818848c0c3a4606311b03168d818a46c0c4a36063913031a89818c44c0c5a2606490b032285819042c0c7a16064d03032481819140c0cc1f6065cfb03347581993ac0cd9c60668e30306a1798250bcc0a85e60142f30c9d79854ebcc2275e60d3af3049d79814ebcc6265e62d32f3149979894cbcc4265e6392af31a95798c4abcc7245e63522f31891799246bcc8a35e6411af31e8d798e46bcc9a25e64912f32289799742bccb215e6550af32885799840bccba05e670faf3367d799a3ebcce1e5e66cf2f33479798156b8c32a5c61552e308a9718354b8c12a5c60552e310a5718752b8c3295c6154ae308a5718352b8c1295c62d42e314a1718950b8c4285c61d42e31c9d718d4eb8c6275c62d3ae3249971914cb8c8265c63d32e3289571934ab8c9255c6452ae32c91719548b8ca245c64d22e32491719746b8cb235c6551ae3288d719844b8cba25c6690ae33285719c40b8cda05c66902e33c7d718456b4c1ab5a6095ad302ad698056b4c42a5a61d52d30ca9698554b4c22a5a60d52d312a5698852b4c3a95a6194ad30aa5698452b4c6285a62d42d314a1698950b4c7275a6353ad3189d69934cb4c9265a64532d3209969964ab4caa55a6512ad32695699748b4cb245a65522d32891699348b4cba35a6591ad32a8d699944b4cc225a66d0ad33485699942b4ce205a66d02d33c7d698756b0c32b586155ac308ad618356b0c12b586055ac316a9618a54b0c4aa5862152c30ea9618654b0c5a9586294ac312a5618852b0c3a95863942c31aa1618c50b0c5a8586453ac3209d618f4eb0c727586353ac32a9961944cb0c9a65864932c32e9561964ab0caa5586512ac32e91619648b0caa4586611ac33489619944b0ce215866d0ac33a81619c40b0c6aa5663152b316a9598a54acc729566354ab318a5598b52acc8a85664142b31ea1598e50acc6a85664d3ab3249d59914eaccba65665932b32a9959944caccc255666522b33091599a46accca35667112b33689599d42accfa05667902b324a5519152a8c8295463d4aa31ca5519350a8c9285464542a32e9d51964ea8caa7546513aa3329951984ca8cd25546652aa33691519a48a8cca4546711aa3368d519d44a8ce225467d0aa33c85519f40a8caa852651429326a1499250a4cba7526593a932a9d49944ea4cd265266532933099499b4aa4cd25526652a933891499b48a4cd24526751a93388d499b46a4cea25267d0a933c8549984ea0cda65066932833299419d4aa0ce255066d2a833a91419c48a0cda4506751a833e89419e44a0cea64e67132733699399d4a9ccf244e67522733e8d399e469cd0214e67d2a633c95319f4898d0234c6851263408931a04894d0a34a6811a53428929a14690d02348685124310f103bc40cf102bc408f101bc404f100bc400f1083b41eed073b41aed063b416ed053b412ed0b3a42ae90a3a426e9093a422e9083a41ee90d39432e50c3942ee50eb8438e10db8434e10fb743cdd0eb743ed90f36444d510b5440d51134442d112b3448cd11b3444cd133244ac91232446c9133144ac5123144ec11330452bd142f44ebd162e456b9152e452b9162d456b5152d456b11e2866cc15b3046cc0db3026cc05b30e6ac35ab0c6ac2dab0a6ac4da31268c45a31766c599b1566c65931864c698b1b60c69831f5ec797b1d5ec7d731e5cc7573205ac7d6b2158c895b2156c8d532254c954b2452c9d432650ce1dbbb67
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage124 (q : ℕ) (lo : 1236399990 ≤ q) (hi : q < 1240594294) :
    Reach weight (range 132) 7 q :=
  certificate 1236399990 4194304 710 input124 (by decide +kernel) (by decide +kernel) q lo hi

private def input125 : ℕ := 0x14458b7112498b61184d9b41227d6b4130954341127d83312669833116995b31269153310a8d7b2104956b2132914b2142912b21346d73111e9963113a816b0116a16af1469542f132916ae12a9d62e13c955ad1409d52c118861915370c862484459240214a9f91e46fc8fa27e4554be23a95f11952f4892c764416ba22cb9c91362e08e2f7048d53821ad1b91264dc8c326a469934242c5912062c880047860473b30039d9811aecc20c766145bb3042dd98612ecc2127462083a30841d18320e8c50d746246ba31631d18330e4c41772610bb931259c98a2ae4c51472620a393184dc98b24e4c70f726347b930071c18436e0c19b70600db831069c18534e0c49970630c3831661c18c2ee0c71670634b3831a51c1803edcc41d6e608eb73146db98936dcc7196e630cb73245db9912edcc9966e648b3730a7db1823ed8c01f6c618f3630a79b1843cd8c09e6c62ceb631475b18b38d8c51c6c638db63166db19034d8c71a6c640cb631e65b18e32d8c6996c64cc3632061b1952ed8ca176c64cbb632659b18442d4c0216a62103530e81a98440d4c1206a634fb531c79a9923ad4c81d6a63ceb532671a99238d4ca1b6a65cd3532a69a99434d4ca996a60113430c85a18442d0c1a1686090b431281a18740d0c3206863cfb431a7da18c3ed0c81e6863cf3431c79a18d3cd0c99d68648eb432275a19638d0ca9c68650e3432671a19636d0ca9b68650db432e69a19634d0ca9a68660cb43068d998246ccc0a3666011b330e89998644ccc2a26661113330689998244ccc0a2666290b331285998742ccc5a06664cfb33247d998f3eccc99e66648f3332e7599963acccc1c66664d333069591824ac8c0256461523230891918348c8c1246460523230091918946c8c423646191b230a8d918b44c8c5226462513231089918744c8c721646350b231885919140c8c8206463d03231c81918d40c8cb9f64658fb232a7d91943ec8cb9e64658f323327591983ac8cd1c64664e3233071919a36c8cc9b6460d3313009989864ac4c2256260d2b130295898748c4c3246261523130891898a46c4c4a3626211b130e8d898d44c4c6226262d13131489899142c4c821626390b131a85899340c4c920626450313208189983ec4cb1f62660f3132e79899a3ac4cc9d6266ce313347189854cc0c2266060d3303049981814cc0c026606252b03109581864ac0c5246062123030e91818648c0c2a4606291b03128d818e44c0c6a26063113032485819142c0c8216063d0b032881819340c0c920606450303307d81983cc0cd9d60668eb033275819b38c0c1a85e60942f302a1798050bcc3a75e6193af30a9d79844ebcc1a75e6093af3029d798c4cbcc5a65e62932f31299798e4abcc6a55e6312af31e91798e48bcc6a45e63122f3248d799146bcc8235e63d1af32889799344bcc9225e64512f32e85799642bccaa15e6510af33081799740bcce1f5e66cfaf3347d799c3cbccd9e5e60d5ae304ad718156b8c02b5c61d52e30ca9718554b8c22a5c60d52e304a9718154b8c4a95c6214ae30ea5718652b8c2a95c6114ae318a1718b50b8c5285c62542e310a1718e4eb8c6a75c6313ae3169d71934cb8c9265c64532e32099718f4cb8caa55c6512ae3269571924ab8cb245c65522e32891719348b8cba35c6591ae32a8d719844b8cd215c6650ae33881719b40b8cf1f5c6115ad306ad698256b4c0ab5a6015ad312a9698854b4c3aa5a61952d30aa9698454b4c5295a6254ad310a5698752b4c3295a6154ad318a1698b50b4c5285a62542d31e9d698e4eb4c6a75a6313ad3269969924cb4c8a65a6592ad32a9569944ab4c9a55a65d22d32c91699548b4ca245a6611ad32e8d699646b4cca25a66112d33885699b42b4cd215a67502d33881699b40b4cf1f5a6215ac30ead618656b0c2ab586115ac306ad618256b0c0ab5862d52c314a9618954b0c42a5861d52c318a5618b52b0c529586254ac310a5618e50b0c6a85863142c3249d61914eb0c8275863d3ac31c9d61964cb0caa65865132c3269961974ab0cb25586552ac32895619748b0cb245865522c3328d619846b0cd225866512c33a85619c42b0cda15867502c31ca9598d54acc62a5662d52b31ca5598d52acc6295664942b322a1599050acc7a8566513ab3269d59924eacc8a75665d32b32c9959954caccca5566612ab33491599948accc245666d1ab3348d599946acce225666d12b33a85599f40accf20566494aa322a5519052a8c7a95465142a326a1519250a8c8a85465d3aa32c9d51954ea8ca275466532a33099519a4aa8cca55466d22a33491519948a8cea3546711aa3368d519d44a8cfa1546790aa32ca1499550a4ca285264d42932e9d49964ea4caa7526693293329949984ca4cda5526692a933295499c48a4cda45266922933a8d499c46a4cda35267912933a89499f42a4cf21526653a83309d419c4ca0cda65066932833a95419c4aa0cda55067522833891419e46a0cfa25067912833a99399c4c9ccda64e6752a733e91399e489ccfa34e6791a734085399f4a98d0234c6851263408931a04894d0a34a6811a53428929a14690c43c40ef1033c40af1023c406f1013c402f1003c422ed083b41eed073b41aed063b416ed053b42ee90b3a42ae90a3a426e9093a422e9083a434e50cb9430e50eb8438e10db843edd0f3743add0fb643cd91135442d51035446d11134442d112b3448cd11b3444cd133244ac9123244ec5133144ac513b044cc1152f452bd142f44ebd162e456b9152e458b515ad456b11e2806ec21b3076cc19b3056cc11b3036cc41ab0f6ac39ab0d6ac31ab0b6ac4da31268c45a31766c599b1566c65931864c698b1b60c69831f5ec797b1d5ec7d731e5cc7573205ac85632256c855b2354c89532552c914b2750ce5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage125 (q : ℕ) (lo : 1240594294 ≤ q) (hi : q < 1244788598) :
    Reach weight (range 132) 7 q :=
  certificate 1240594294 4194304 695 input125 (by decide +kernel) (by decide +kernel) q lo hi

private def input126 : ℕ := 0x329143413c8d3b311495731132717b0134816b011ca55b01329962d142a152b1146a211031108a19864791bf226a9e9125ae88aae7248153921cc9c11a60e08e2f70455936248b1a92260cc92af644001bc30235d98118ecc08b7661853b3044dd18024e8c1117460cc3930461c98130e4c0187261cbb930e59c9892ae4c41572620a393184dc98a26e4c6927263c83931a3dc9803ae0c21c7060ce3830271c18536e0c19b70604db83006dc18834e0c29a70628cb830e65c18930e0c71770640b3832055c19128e0c8147063ca3831c51c1823cdcc01e6e614eb730c71b98b36dcc49b6e638cb732061b9912edcc19f6c608fb63027db1803ed8c29e6c608f3630279b18b3ad8c39d6c630e3631671b18d36d8c59b6c640d3631a69b19132d8c8196c63ccb631c65b19330d8ca976c650bb63265db1942ad8c1a16a6050b530085a98840d4c3206a61503532079a98f3cd4c71e6a630f3532871a99338d4c91c6a658db53286da99534d4ca1a6a654cb530289a18044d0c3a1686150b430885a18342d0c71f68634fb432279a1903cd0c79e68638f3432675a1913ad0cb1c68654e3432871a19338d0cb9b68654db432e69a19634d0cc196865ccb430091998346ccc123666051b330e89998644ccc2a26661113330689998144ccc5a1666250b331085998e40ccc6a06662d0333267d99923eccc89f6664cf333247999973accca9d66664d333306999804cc8c2256460d2b23029591804ac8c2a46461123230691918248c8c0a46461d1b230c8d918546c8c6226462d13231489918944c8c422646350b231885919140c8c7a06463903232c7d91953ec8ca1f6465cf3232c7991943cc8cc9d64660eb233471919938c8cd1b64664db23089989834cc4c0a6626013313109589874ac4c2a5626112b131291898748c4c3246261523130891898c46c4c5a3626291b13128d898846c4c7226263513131889898b44c4c921626450b132085898f42c4c9a0626490313228189993ac4cd9c62668e3130c9981854cc0c2266060d3303029981804cc0c4a5606212b030e9581864ac0c2a56062d23031291818848c0c3a4606192303188d818b46c0c5236063d13031c89818d44c0c6226064d0b032485819042c0ca206064d0303248181983ec0cc9e60660f3033675819a3ac0c2285e60942f302a1798050bcc4275e61d3af30c9d79854ebcc2275e60d3af31899798b4cbcc6255e64122f31e91798e48bcc6a45e64d1af3248d799146bcc8235e63d1af32889799344bcc9225e65d0af32c85799542bccc205e66cfaf33a79799c3cbccd9e5e6115ae306ad718256b8c0ab5c6015ae310a9718754b8c32a5c61552e308a9718354b8c4a95c61d4ae30ca5718552b8c6285c62d42e314a1718950b8c7275c6353ae3269971924cb8c8a65c64132e32c9571954ab8ca255c64d2ae32e91719648b8caa45c65122e32e8d719646b8caa35c66512e33089719b42b8cd215c67502e33881719b40b8cf1f5c6155ad308ad698356b4c12b5a6055ad300ad698954b4c42a5a61d52d30ca9698554b4c5a95a6294ad312a5698852b4c3a95a6194ad31aa1698a50b4c8275a63d3ad31c9d698d4eb4ca265a64d32d3249969914cb4cba55a6552ad32895699748b4cb245a65522d32891699846b4cba35a66912d33289699844b4ce215a66d0ad33485699d40b4ce205a66d02d33c7d698856b0c3ab586195ac30aad618456b0c1ab5863152c316a9618a54b0c4aa5862152c30ea9618c52b0c5a9586294ac312a5618f50b0c7285863542c318a161924eb0c8a7586413ac31e9d61974cb0cb265865532c3289961974ab0cb255866122c32e91619946b0cc235866d12c33489619944b0cea1586710ac33685619d40b0c72a5663552b318a9599052acc7a9566394ab31aa5598c52acc9285664542b320a159944eacc9a7566493ab3309959974caccb26566652ab33095599a48accca45666122b3368d599a46accca35667512b33889599b44accf21566750ab33e81599e40acc929546454aa320a5518f52a8caa85465142a326a1519250a8cba7546593aa32a9d51944ea8cd265466532a33099519b4aa8cd25546652aa33891519b48a8cd24546751aa3388d519b46a8cea25467d0aa33c85519650a4caa852651429326a149974ea4cb27526553a93349949994ca4cc26526712a933695499a4aa4ce245266d22933a8d499c46a4cf225267512933e8549994ea0cc275067132833699419a4ca0cea5506712a833a91419c48a0cfa3506791a833e89419e44a0d0215067532733899399e4a9ccfa44e67922733e8d399e469cd0214e6811a63428931a04498d0244a6851a53408d29a14690c4bc410f103bc40cf102bc408f101bc404f100bc400f108bb420ed07bb41ced06bb418ed05bb414ed0bba42ce90aba428e909ba424e908ba436e50d39432e50c3943ae10e38436e10fb743cdd103643ed90f36444d510b5446d11134442d112b3448cd11b3444cd133244ac9123244ec5133144ec11330454bd14af450bd13af458b915ae454b9162d456b51e2806ec21b3076cc19b3056cc11b3036cc41ab0f6ac39ab0d6ac31ab1468c4da31268c5d9b1666c559b1964c61931b62c698b1b60c69831f5ec797b1d5ec81731f5cc7973205ac89632158c8d5b2256c91532354c89532652c954b2750ce5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage126 (q : ℕ) (lo : 1244788598 ≤ q) (hi : q < 1248982902) :
    Reach weight (range 132) 7 q :=
  certificate 1244788598 4194304 645 input126 (by decide +kernel) (by decide +kernel) q lo hi

private def input127 : ℕ := 0x34f2e6a22d2ab68238f2f6624112c6624532a6623d2aa662112ad6427d02a642812a66425512d622293af602813a96024d2ae5e2851aa5e28d2a85e28d3295c240c4421c7e191d4cf8862e7646953b218d1c1205ae0923064499831250b589285ec08083786205bb31229d9802ae8c014746149ba30c49d18720e8c58e7462873a31431d18330e4c5957261cab931451c98928e4c713726349b931e45c98d22e4c11c70624d3831069c18734e0c51970620cb83205dc18e2ee0c895706489b83224dc1813edcc01f6e600f3730875b98938dcc51b6e624db732261b98d30dcc8976e650b3732659b9942adcc9156e64ca3730c7db1853ed8c19f6c620f3630a79b1833cd8c59d6c628eb631a71b18c38d8c59c6c638db631a6db19034d8c79a6c640cb631e65b19330d8ca176c6190b530485a98142d4c4206a63cfb532079a98f3cd4c99d6a648eb532275a99438d4c99c6a648e3532e6da99636d4ca9b6a650db532e69a99534d4cb996a60913430289a18842d0c3a1686190b430885a18a40d0c4a0686210343207da18e3ed0c69f68644f3432079a18f3cd0c71e68648eb432e71a19638d0ca9c68650e3432e6da19636d0cc1a6865cd3430a8d998446ccc1a3666091b33008d998844ccc3226660d13331485998942ccc7206662d0333267d99923eccc89f66650f333267999973acccb1d66654eb332e71999936cccc1b66664d333009991854ac8c1a5646092b230095918748c8c3246461523230691918248c8c0a4646291b23108d918746c8c6226462d13231489918944c8c7216464903232281919040c8cb1f64654fb23287d91973cc8cb1e64664eb233075919938c8cd1b64664db23089989834cc4c0a6626013313129589884ac4c3a5626152b130895898948c4c3a46261923130a91898c46c4c5a3626291b131c89898d44c4c622626490b132285899042c4ca206264d03132481899140c4cc1f6266ceb13347589993ac4cd9c626013b030e9981864cc0c2a6606113303069981824cc0c0a6606292b03129581884ac0c3a56062d23031491818948c0c4246061d23031a8d818c46c0c5a3606291b032089818f44c0c7226063513032685819242c0c8a1606410b032a81819440c0cc9f60660fb03327981983cc0ce1d6066ceb033475819b38c0c0295e61142f304a1798150bcc0285e6253af3109d79874ebcc3275e6153af3089d798d4cbcc5a65e62932f32095798f4abcc7255e6352af32091798f48bcc7245e63522f3268d799246bcc8a35e6411af31e8d799644bccaa25e65112f32689799842bccba15e6590af32a85799840bcce9f5e670faf3367d799d3cbcce1e5e66cf2f308ad718356b8c12b5c6055ae300ad718954b8c3aa5c61952e30aa9718454b8c5295c6254ae310a5718752b8c3295c6154ae316a1718a50b8c4a85c63d3ae31c9d718d4eb8c9a65c64932e3229971974ab8cb255c6552ae3289571934ab8cba45c65922e32a91719448b8cc235c65d1ae33289719844b8ce215c66d0ae33485719d40b8ce205c66d02e33c7d718158b4c02c5a6195ad30aad698456b4c1ab5a6095ad302ad698056b4c52a5a62552d310a9698754b4c32a5a61552d316a5698a52b4c4a95a6214ad30ea5698e50b4c6a85a63142d316a1698a50b4c8275a63d3ad31c9d698d4eb4ca265a64d32d3249969974ab4cb255a6552ad32895699748b4cb245a65522d32891699846b4cd225a66512d33089699c42b4cda15a67502d33881699e3eb4c4ab586215ac30ead618656b0c2ab586115ac318a9618b54b0c52a5862552c310a9618c52b0c5a9586294ac320a1618f50b0c7285863542c3269d61924eb0c8a7586413ac31e9d61974cb0cb265865532c3289961984ab0cba5586592ac33091619748b0cd23586651ac3308d619b44b0cd225866512c33a85619e40b0cea05863952b31aa9598c54acc8295663d4ab31ca5598d52acc9a85664942b322a1599050acc7a8566593ab32a9d59944eacc9a75666132b32e99599a4aaccca5566612ab33491599948accc24566711ab3368d599a46accea25667112b33689599f42accf215667d02b33c81599352a8c929546454aa320a5518f52a8cb285465542a328a1519350a8cba7546593aa32a9d519a4ca8cca65466132a33695519a4aa8ce245466d22a33491519d46a8ce235467912a33a89519f42a8cf215465d42932ca1499550a4ca28526613a932e9d49964ea4cd265266532933895499b4aa4cea45267122933691499d46a4cfa2526791293349d41994ea0cc275067132833699419d4aa0ce255067522833e8d419e46a0cfa25067912834085419d4c9cce264e67d2a733c95399f489ccf244e67d1a73408939a0429cd0234c6851263429129a04894d0a34a6851a4312f1043c40ef1033c40af1023c406f1013c402f1003c424ed08bb420ed07bb41ced06bb418ed05bb42ee90b3a42ae90a3a426e9093a422e90db9434e50cb9430e50f3843ae10e38436e10fb743cdd103643ed90f36446d51135442d511b4444d112b3448cd11b344cc912b2448c913b144cc513b044cc1152f452bd142f45ab9162e456b9162d456b51e2816ec01bb086cc1db3066cc15b3046cc45ab106ac3dab0e6ac35ab0c6ac51a31368c49a31766c599b1964c61931b62c698b1b60c7d7b1e5ec757b205cc7d731e5cc856b205ac89632158c8d5b2256c91532354c89532652c954b2750ce5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage127 (q : ℕ) (lo : 1248982902 ≤ q) (hi : q < 1253177206) :
    Reach weight (range 132) 7 q :=
  certificate 1248982902 4194304 651 input127 (by decide +kernel) (by decide +kernel) q lo hi

private def input128 : ℕ := 0xa319b710e459b6128815361144993511c698b411e817b411069933140913b3114a55b2120916b113c855b1108a17b0106a17b01368972f110ad62e1228a11173d088f1f8045543f23a91f90b56f8882a7c47d3bd224b5d91458ec8631724717b822cc5b11b62d492ad684917b320019e1800af0c004786001bc30009e18020ecc08e766106bb30635d98518ecc38b766184bb30059d18328e8c1927462873a31435d18034e4c39872614c3930461c98b2ae4c51572620ab931851c98a28e4c6937263c93930675c18238e0c51a7061cd3831465c18c30e0c59870640ab832451c19128e0c8147063ca383224dc1823cdcc41d6e61ceb730c75b98838dcc71a6e638cb732461b9932edcc9176e644bb732859b9863ed8c29f6c60cfb63047db1853cd8c21e6c630eb631475b18e38d8c69c6c62ce3631c6db18d36d8c89a6c640d3631e69b19232d8c9986c644c3632c5db1942ed8ca166c60113530e85a98642d4c2a16a6110b531281a98540d4c69f6a638f3531a79a9933ad4cb1c6a650e3532e6da99436d4cb9a6a660cb530689a18044d0c3216862d03431281a18840d0c89f6863cfb432479a1903cd0ca9d68658e3432a71a19438d0ca9b686012b330091998546ccc1a3666051b331089998644ccc2a2666290b331c81998d40ccca1f6664cfb33247d99953cccca1e66660eb332e7599963acccc1c66660db33326999804cc8c325646152b23089591814ac8c4246461d23230c91918448c8c1a46460923230291918a46c8c4236461d1b230c8d918c44c8c5a26462913232085918f42c8c721646490323228191973ec8cb1f64654fb23307991973cc8cb1e64668eb23327591983ac8cd9c64668e323327191864cc4c2a6626252b131095898a48c4c4a46262123130e91898648c4c6236263913131a89898c44c4c9a1626490b132285899042c4c7a1626510313268189983ec4cc9e62660f3133675899a3ac4cd9c626013b03109981844cc0c1a66062d2b03149581894ac0c4256062d23031291818848c0c3a4606391b031a8d818c46c0c5a36064113031e89818e44c0c6a26064d0b032485819142c0cb206065503032881819340c0cc9f60660fb03347981993cc0ce1d606014af30ca1798550bcc2285e60d42f304a1798150bcc0285e6253af3109d79874ebcc3275e6153af31c99798c4cbcc5a65e62932f32095798f4abcc7255e6352af32291799048bcc7a45e64d1af3248d799146bccb225e65112f32689799842bccba15e66502f33081799d3ebcce1f5e66cfaf33879798058b8c22b5c60d5ae304ad718056b8c4aa5c62152e30ea9718554b8c5a95c6294ae312a5718852b8c3a95c6194ae31aa1718c50b8c5a85c62942e3209d718f4eb8c7275c6353ae3289971934cb8c9265c65d2ae32c9571954ab8ca255c65d22e32c91719548b8ca245c6611ae32e8d719a44b8cca25c66112e33885719b42b8cd215c67502e33681719e3eb8c1ac5a60962d302b1698058b4c3ab5a6195ad30aad698456b4c1ab5a6095ad302ad698b54b4c52a5a62552d310a9698754b4c32a5a6314ad316a5698a52b4c4a95a6214ad31ca1698d50b4c6285a62d42d3229d69904eb4c7a75a6393ad31a9d69954cb4ca265a64d32d3249969974ab4cb255a6552ad32895699748b4cb245a65522d3328d699846b4cd225a66512d33a85699c42b4cda15a67502d33881698956b0c42b5861d5ac30cad618556b0c62a5862d52c314a9618e52b0c6a9586314ac316a5618a52b0c8285863d42c31ca1618d50b0c9a7586493ac3229d61904eb0c7a75865d32c32c9961954cb0ca26586612ac32e95619848b0cd23586651ac3308d619c44b0cda25866912c33a85619c42b0cfa05867902c320a9598f54acc72a5663552b318a9599152acc8295663d4ab31ca5598d52acc9a85664942b322a1599050accb27566553ab3289d59934eaccc26566692ab3329559984aaccd245666522b3388d599b46accd235667512b33889599f42accf215667d02b33c81599352a8c929546454aa320a5519750a8cb285465542a328a1519350a8cba7546593aa32a9d519a4ca8cca6546712aa33695519a4aa8ce245466d22a33a8d519c46a8cfa25467912a33e85519750a4cb2852655429328a149984ea4cba75266932933299499c4aa4cda55267522933891499b48a4cea35267d12933c89499a4ea0cca7506613a833a99419c4ca0cda6506752a833a91419f46a0cf235067d12834085419d4c9ccfa54e6792a733e91399e489cd0224e6812263428d31a04698d0a24c6852253409129a14694d123486851a4314f104bc410f103bc40cf102bc408f101bc404f100bc400f1093b422ed083b41eed073b41aed063b42ee90b3a42ae90a3a426e9093a438e50db9434e50cb9430e50fb843ce10eb8438e10db843edd0f37440d90fb6446d51135442d511b4444d1133344acd1233446cd133244ac9123244ec51331450c113b044cc1152f452bd142f45ab9162e456b9162d456b51e2826ec05bb006ec25b3086cc1db3066cc15b3046cc45ab106ac3dab0e6ac35ab1468c4da31268c619b1766c599b1964c6d8b1a62c71831b60c817b1f5ec797b205cc7d731e5cc856b205ac89632158c915b2356c895b2454c8d532254c994b2552ce5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage128 (q : ℕ) (lo : 1253177206 ≤ q) (hi : q < 1257371510) :
    Reach weight (range 132) 7 q :=
  certificate 1253177206 4194304 637 input128 (by decide +kernel) (by decide +kernel) q lo hi

private def input129 : ℕ := 0x210a678238b30702152aa6c248eac6a238db16621d3ac6625902c66260d2f6420932d64268eae6221552c6027532a6027132a6027d2ab5a27142b5822cb4523e8df90956f885ae7844173a22ab1d1244ee8863370435ab6242bdb11d62d490b06a481835248b1a92360c880087860c33c30211e18206f0c18e7660473b30a31d98318ecc40976604b3a30655d1812ae8c3137461093a30e45d18820e8c3107462c7ba31839d18a1ce8c09a7260ccb930265c98630e4c59572634a3931a4dc99024e4c7127263c8b930675c1823ae0c09d70618e3830871c18636e0c59a7061cd3831665c18932e0c81770638bb832459c1902ce0c8957064ca3832251c19028e0c21f6e60cfb73047db9813edcc01f6e608f3730279b9863adcc61c6e62ce3731471b98b36dcc51b6e634d3732065b99130dcc7986e650bb732859b9942adcc41f6c618fb630a7db1893cd8c39e6c630eb631475b18e38d8c69c6c630e363206db18f36d8c69b6c648d3632069b19332d8c7996c650c3632661b1952ed8ca176c60513531085a98742d4c2216a62d03531281a98740d4c81f6a63cfb531c7da98d3ed4c89e6a640f3532875a9933ad4c91d6a65ce3532a71a99736d4cb1b6a65cd3530889a18344d0c1226860513430089a18942d0c520686210343247da1913ed0c81f68648f3432079a18f3cd0cb1d68650eb432675a19638d0ca1c6865cdb432c6da19536d0cc19686052b330691998248ccc0a4666191b33068d998246ccc0a36662513331089998644ccc2a2666350b331885998b42ccc5216664103331a8199953eccca1f6664cfb332c7999943ccccc1d6665ceb333271999838cccd1b66664db33306d99834cc8c126646053323009991864ac8c2a56460d2b230295918848c8c3a46461523230891918348c8c5a3646291b23108d918746c8c6a26463113231689918a44c8c8a1646410b231e85918e42c8c6a16464903232281918f40c8cb9f64658fb233079919a3ac8cc9d6466ce3233471919938c8c326626153313089989834cc4c525626252b13109589864ac4c5a46262923131291898848c4c3a4626351b13188d898b46c4c5236264113131e89898e44c4c6a26264d0b132485899142c4c8216265903132a81899440c4cc9f62668f313327989983cc4ce1d62668eb13367189824ec0c0a7606013b03129981884cc0c3a66061933030a9981844cc0c5a5606292b03129581884ac0c3a56063123031691818a48c0c4a46062123031c8d818d46c0c6236064513031e89818e44c0c6a2606510b032685819242c0cba06065903032a81819440c0cd1f60664fb03307d819a3cc0cc9e60670eb033675818054bcc1295e6054af300a5798650bcc2a85e61142f306a1798150bcc5275e6253af3109d79874ebcc3275e6153af31c99798d4cbcc6265e6452af32095798f4abcc7255e64922f32291799048bcc7a45e6511af3268d799246bcc8a35e65512f32889799344bccc215e65d0af33481799940bccc205e674faf3387d799d3cbcce1e5e60562e300b1718656b8c2ab5c6115ae304ad718056b8c52a5c62552e310a9718754b8c2aa5c62d4ae314a5718952b8c4295c61d4ae31ca1718d50b8c6285c62d42e314a171904eb8c7a75c6393ae3289971934cb8c9265c65d2ae32c9571954ab8ca255c65d22e32c91719548b8ca245c6611ae33489719944b8cc225c6710ae33685719d40b8ce205c60d62d304b1698158b4c42b5a61d5ad30cad698556b4c22b5a60d5ad304ad698b54b4c52a5a62552d310a9698754b4c6295a62d4ad314a5698952b4c4295a63942d31aa1698c50b4c9275a6453ad3209d698f4eb4cb265a65532d3289969934cb4cba55a6592ad32a95699848b4cba45a65922d3328d699846b4cd225a66512d33a85699c42b4cda15a67502d314ad618956b0c42b5861d5ac30cad618d54b0c62a5862d52c314a9618e52b0c6a9586314ac316a5619150b0c8285863d42c31ca161934eb0c927586453ac32e9961964cb0caa65865132c33095619948b0cc24586691ac3328d619c44b0cda25866912c33a85619f40b0cf205864152b31ea9598e54acc6aa566454ab320a5598f52acc7295664d42b324a1599150accba7566593ab32a9d59944eaccc26566692ab33295599b48accd245666522b3388d599b46accea25667112b33e85599e42accfa05664d4aa324a5519152a8cba85465942a32aa1519450a8cc275465d3aa3349951994ca8ce255466d2aa33a91519c48a8cda4546751aa33e89519e44a8cba85265942932aa1499450a4cc275266d3293349949994ca4cea5526712a933695499d48a4ce245266d22933a8d499f44a4cf22526693a83329d419d4ca0ce265066d32833a95419e48a0cea45067d1a833c8d41a042a0cea64e67d2a733c95399f489ccf244e6811273409131a14698d0234c6851263429129a04894d0a34a6891a4316f1053c412f1043c40ef1033c40af1023c406f1013c402f109bb424ed08bb420ed07bb41ced06bb418ed0bba42ce90aba428e909ba438e50db9434e50cb9430e50fb843ce10eb8438e10fb743cdd1036446d51135442d51234446d1113444ccd12b3448cd11b344cc912b244ec51331450c113b0454bd14af450bd16ae458b915ae458b515ad478a0dbb026ec05bb006ec29b3096cc21b3076cc19b3056cc45ab106ac3dab0e6ac35ab1468c4da31268c619b1766c6d8b1a62c71831b60c817b1f5ec797b205cc7d731e5cc856b2258c85632456c8d5b2256c91532354c994b2552ce5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage129 (q : ℕ) (lo : 1257371510 ≤ q) (hi : q < 1261565814) :
    Reach weight (range 132) 7 q :=
  certificate 1257371510 4194304 664 input129 (by decide +kernel) (by decide +kernel) q lo hi

private def input130 : ℕ := 0x30a6adc469f58d84ca34cd8441c64d0409f62d0441c62d043a45cd043225cd041a360cc469e62c845a45ec843a75ec44ca458c04f215cbc4ea25ab842968a42514321e92111545088ba1844790c022ea5f11f4af885af7844573b212c1d1125ce888ae7443173a230bdc92852e085356e47d6b723cc999030ef0c0857860c23c30011e18104f0c20e7660473b30a35d9821aecc40b7661c5bb31229d9832ce8c2937462c7ba31439d18036e4c19a72604cb930c61c98530e4c4177262cab931a51c98b28e4c793726349b931e41c9833ae0c09d70600eb830e71c18338e0c49b70618db831669c18834e0c39a70630cb831665c18932e0c71870630c3832459c1912ce0c91570640ab831e55c19028e0c29f6e624eb730c75b98c38dcc59c6e624e3731a6db98b36dcc81a6e63cd3731c69b98d34dcc8196e654bb73285db9932edcca966e620fb630e7db1893cd8c69d6c630eb631c71b18d38d8c81b6c648d3632069b19332d8c9196c644cb632a61b19430d8c9986c658bb632a5db18344d4c1226a60513531085a98642d4c2a16a6110b531281a98f3ed4c71f6a644f3532079a9953ad4c99d6a658e3532a71a99438d4cb9b6a658db532a6da99834d4cb9a6a660cb53028da18444d0c1a26860513430089a18a42d0c421686150b431881a18940d0c91f68644fb43207da18f3ed0cb1d68654eb432875a1933ad0cb9c68658e3432e6da19636d0cc9a68660d343069599814accc0256660d23330491998048ccc323666151b33088d998346ccc1236662913331089998544ccc7216662d0b332081998d40cccb1f66654fb33287d99933ecccb9e66658f3332a7999983acccc9c66660e333346d999936ccc2266460d3323009991884ac8c3a5646192b230a9591834ac8c4246461d23230c91918548c8c5a3646291b23108d918e44c8c6a26463113231689918a44c8c9216463d0b232681919240c8c8a064660fb232e7d91983cc8cb9e64668eb233275919b38c8cd1c646013b13109989874cc4c326626153313069989824cc4c525626252b13109589864ac4c5a46262923131291898848c4c3a4626351b13188d898b46c4c5236264113131e89898e44c4c6a26264d0b132485899142c4cb206265503132881899340c4cc9f62660fb13347989983cc4ce1d6266ceb133475899b38c4c1a7606093b03029d81804ec0c4a66062133030e9981864cc0c2a6606312b03169581884ac0c6246062d23031491818e46c0c6a3606311b032489819144c0c8226063d13031c89819542c0ca21606490b032e81819640c0caa0606510303347d81993ec0cd1e60664f3033875819b3ac0c1a95e6054af300a5798850bcc3a85e61942f30aa1798450bcc1a85e60942f302a1798b4ebcc5275e6253af3109d79874ebcc3275e63932f31a99798c4cbcc9255e6452af32095798f4abcc8a45e64122f31e91799446bcc9a35e6491af32e89799544bcca225e6610af33481799940bcce9f5e670faf33a79799c3cbcc12c5c60562e300b1718756b8c32b5c6155ae308ad718356b8c12b5c6055ae316a9718a54b8c4aa5c61d52e30ca9718c52b8c5a95c6294ae312a5718852b8c7285c63542e318a171914eb8c8275c63d3ae31c9d718d4eb8caa65c65132e3269971974ab8cb255c6552ae32895719748b8cb245c65522e3328d719846b8cd225c66512e33a85719c42b8cda15c67502e33881718458b4c1ac5a60962d302b1698058b4c4ab5a6215ad30ead698656b4c2ab5a6115ad306ad698c54b4c5aa5a62952d312a9698854b4c6295a62d4ad314a5698952b4c8285a63d42d31ca1698d50b4c6285a6493ad3229d69904eb4c7a75a65932d32a9969944cb4c9a65a65d2ad32c9569954ab4cc245a65d22d3348d699946b4cc235a66d12d33489699944b4cea15a6710ad33685699d40b4c5ab586295ac312ad618856b0c3ab586195ac31ca9618d54b0c62a5862d52c314a9618e52b0c6a9586314ac324a1619150b0c8285863d42c31ca161944eb0c9a7586493ac3229d61974cb0cb265865532c3329561984ab0cca45866122c3348d619946b0ce225866d12c33a85619f40b0cf205864552b320a9598f54acc72a5663552b324a5599152acc8295663d4ab328a1599350acc9285664542b32e9d59964eaccaa7566513ab3329959984caccd25566652ab33691599a48accca4566751ab3388d599b46accea25667d0ab33c85599452a8c9a9546494aa322a5519750a8cb285465542a328a151984ea8cba75466d32a3349951994ca8ce255466d2aa33a91519c48a8cda4546751aa33e89519e44a8cba85265942932aa149994ea4cc275267132933699499a4ca4cea5526712a933695499d48a4ce24526791a933a8d499f44a4cf22526693a83329d419d4ca0ce265066d32833c95419d4aa0cfa45067922833e8d419e46a0d0215067932733a99399f4a9ccf254e67d22733c9139a0449cd0254c6812263428d31a04698d0a24c6852253409129a24694d0a34a6891a4316f1053c412f1043c40ef1033c40af1023c406f1013c402f109bb424ed08bb420ed07bb41ced06bb430e90bba42ce90aba428e909ba438e50db9434e50cb943ee10f3843ae10e3843edd0f37442d91036446d51135448d111b4444d1133344acd1233446cd13b244cc912b2450c513b144cc5143044ec115af454bd14af450bd16ae458b915ae458b51e2836ec09bb016ec01bb0a6cc25b3086cc1db3066cc45ab106ac3dab0e6ac55a31468c4da31268c659b1866c5d9b1a64c6d8b1a62c71831b60c817b1f5ec797b205cc7d73215ac89632158c915b2356c895b2454c8d532752c994b2552ce5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage130 (q : ℕ) (lo : 1261565814 ≤ q) (hi : q < 1265760118) :
    Reach weight (range 132) 7 q :=
  certificate 1261565814 4194304 679 input130 (by decide +kernel) (by decide +kernel) q lo hi

private def input131 : ℕ := 0x248adc08144b9a88b32c9a09532c1a0a24699a0814abd988d44bd989534c5909b44ad90974ca990894cbd88824eb988993eb9888152b5888654ad889750a980a144a980994cb1789f44b570914908892682478fc02409de9224af488ad7846163a222cdc12358dc8108786082bc30611e18024ecc0917660083b3063dd9801eecc38d766146bb31231d98718ecc30c76608bba30859d1832ce8c0947461c9ba31249d18624e8c58f7463473a31839d18b1ce8c09972614c3931655c98d28e4c8137263c9b931c4dc98d26e4c8127263c93931c49c9853ae0c19d70620e3830c71c18936e0c49a70644bb832459c1922ae0c89570640ab832251c1863edcc29f6e60cfb73027db9873cdcc19e6e62ceb731275b9873adcc61c6e628e3731c6db98c36dcc8196e644c3732c5db98040d8c41f6c614fb631679b18a3cd8c49e6c638eb631875b18e38d8c69c6c63cdb632269b19034d8cb186c64cc363008da98444d4c0a26a61d0b531881a98940d4c89f6a640fb532479a9953ad4ca1d6a650e3532e6da99536d4c0236861913430a89a18344d0c1226860513430089a18a42d0c4a1686210b430e85a18c40d0c5a0686290343267da1923ed0c89f6863cfb432679a1923cd0cb1d68654eb432e71a19538d0cc1b68664d3433069a1834accc0a56661123330491998148ccc4236661d1b330c8d998546ccc2236662d13331489998944ccc4226661d13330c89998c42ccc7206665cfb332c7d99953eccca1f6664cfb332e7999963cccca9e66650f3333075999a38cccc9c66664db330a9991844cc8c1a6646053323009991884ac8c325646152b231291918748c8c324646152323188d918b46c8c7226463513231889919240c8c8a064660fb232e7d919a3ac8cc9d6466ce323347191824ec4c0a7626013b130e9989864cc4c2a6626113313149589894ac4c6246262d23131491898848c4c723626351b13168d899044c4c7a26263913131a89899442c4c9a1626490b132e81899540c4c9a062668fb13307d89993cc4cd9d6260d3b03049d81804ec0c4a66061d33030c9981854cc0c6256062d2b031295818c48c0c5a4606292303208d818f46c0c723606351b032489819144c0c8226063d13032c85819542c0ca216064d0b032e81819640c0caa0606510303347d81993ec0ce1d6066ceb0306a9798254bcc0aa5e60152f308a5798352bcc1295e6054af300a5798850bcc3a85e61942f30aa1798450bcc1a85e62d3af3149d79894ebcc4275e61d3af31e99798c4cbcc9255e6452af32095798f4abcc9a45e64522f32091798f48bccaa35e6511af3268d799246bccaa25e65112f33085799940bcce9f5e674f2f306b1718258b8c0ac5c60162e310ad718756b8c32b5c6155ae308ad718356b8c5aa5c62952e312a9718854b8c3aa5c6314ae316a5718a52b8c4a95c63942e31aa1718c50b8c9275c6453ae3209d718f4eb8cb265c65532e3289971934cb8cba55c6592ae32a95719848b8cba45c65922e3328d719846b8cd225c66512e33a85719c42b8cda15c67502e30ab1698458b4c1ac5a60962d302b1698058b4c4ab5a6215ad30ead698656b4c2ab5a6115ad318a9698b54b4c52a5a62552d31aa5698c52b4c5a95a6294ad320a1698f50b4c7285a63542d3249d69914eb4c8275a63d3ad32e9969964cb4caa65a65132d3309569974ab4cc245a65d22d3348d699946b4cc235a66d12d33489699944b4ce215a67902d33a81698b56b0c52b586255ac310ad618756b0c72a5863552c318a9618b54b0c7a9586394ac31aa5618c52b0c9285864542c31ea161944eb0c9a7586493ac3309961974cb0cb26586652ac33095619a48b0cca45866122c3368d619a46b0cca35867512c33889619b44b0cf21586750ac33e81619e40b0c8aa5664152b31ea9598e54acc929566454ab320a5599550acca285664d42b324a159974eaccb27566553ab3289d59994caccc265666d2ab3349559994aacce245666d22b33491599d46acce235666d1ab33a89599f42accf21566554aa328a5519352a8c9295465d42a32ca1519550a8ca28546613aa33699519a4ca8cca6546752aa33895519b4aa8cea45467122a33691519e46a8cea35467d12a33c89519750a4cb28526554293329d49984ea4ce265266d32933499499d4aa4ce255267522933891499f46a4cf235267d12933c8949a042a4cda7506693a83329d419d4ca0ce26506792a833e91419e48a0cfa3506791a834085419f4c9ccf264e67d2a733c95399f489cd0a24e6811273409531a04898d0a34c6852253448d29a24690c63c416f1053c412f1043c40ef1033c40af1023c406f109bb424ed08bb420ed07bb41ced06bb430e90bba42ce90aba428e90eb9438e50db9434e50cb943ee10f3843ae1103743edd0f37442d91036448d511b5444d512b4448d111b4444d1133344acd1233446cd13b244cc9143144ec5143044ec115af454bd14af45ab9162e456b9162d408dd81b7604dd80b7600dd85b6614d984b6610d983b660cd988b5620d587b561cd58ab4628d189b4632cd8c3362ecd8d32636c58d31638c1902f63ebd8f2f640b98fae642b591ac644b1922b646ad92aa648a991aa64ea59329674ee5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage131 (q : ℕ) (lo : 1265760118 ≤ q) (hi : q < 1269954422) :
    Reach weight (range 132) 7 q :=
  certificate 1265760118 4194304 627 input131 (by decide +kernel) (by decide +kernel) q lo hi

private def input132 : ℕ := 0x267d6b411c917b21049d7321327d6b1140915b01266221152f108c9a864812be23ebdc11f5edc80097860043c3041de1840cf0c0857860093b30c39d9831cecc18d7661463b30e2dd98626e8c3127463083a31241d18c1ee8c58f7463073a31639d18534e4c11a72614cb931a55c98d28e4c693726449393146dc18936e0c41b70638c3832659c1932ae0c9157064ca3830c7db9833edcc41e6e61cf3730c79b9823cdcc61d6e620eb731c71b98d36dcc61b6e644d3731e69b99232dcc8996e640cb732a5db9942edcc51f6c620fb631679b1893cd8c69d6c640e3631c71b18d38d8c71b6c64ccb632465b19530d8ca186c6011b530289a98044d4c3a16a62d0353247da98f3ed4c99e6a648f3532279a9903cd4cb9d6a658eb532a75a9933ad4cb9c6a650e3532e6da98644d0c2a26860913430289a18a42d0c4a1686210b430e85a18d40d0c620686290343267da1923cd0cb1d68654eb432875a19838d0cb9c68660d343089599834accc125666052b330095998548ccc224666052333128d998846ccc323666151b331689998a44ccc4a2666350b332281998e40ccca1f6665cf333287999993acccc1d66668e333326d99864cc8c2a66460d3323049991814cc8c026646252b23109591854ac8c524646212323188d918a46c8c6a26463113232485919142c8c821646510323248191983ec8cc9e6466ceb233275919b38c8c1a7626093b13029d89804ec4c4a66261d33130c9989894ac4c6246262d23131491898e46c4c6a3626311b132289898f44c4ca216264d0b132485899740c4cb20626510313347d89983ec4cd9d6260143030a9d81844ec0c1a7606093b03029d818a4cc0c4a66061933031895818b4ac0c5256063923031a91818c48c0c5a46063d1b031c8d818d46c0c9226064513032089818f44c0cb21606550b032885819342c0cba06065903032a81819a3ec0cc9f6066cf3033279819c3ac0c12a5e60552f30aa5798452bcc1a95e6094af300a5798950bcc4285e61942f30aa1798450bcc5a75e6293af3129d79884ebcc8265e63d32f31a9979934abcc8a55e6412af32691799248bcc8a45e64122f32c8d799546bcca235e64d1af32e89799544bcca225e6650af33085799a40bcce9f5e6016ae308b1718358b8c12c5c60562e300b1718856b8c3ab5c6195ae308ad718c54b8c5aa5c62952e312a9718854b8c6295c62d4ae314a5719050b8c7a85c63942e31aa1718c50b8c9275c6413ae31e9d71974cb8cb265c65532e3289971934cb8cc255c65d2ae32c95719848b8cba45c6691ae3328d719b44b8cd225c66512e33a85719c42b8cda15c67502e30cb1698558b4c22c5a60d62d304b1698158b4c02c5a6255ad310ad698756b4c32b5a6155ad318a9698b54b4c52a5a6394ad31aa5698c52b4c5a95a6294ad322a1699050b4c7285a63542d3269d69924eb4c8a75a6413ad32e9969964cb4caa65a65132d32e95699848b4cd235a6651ad33889699b44b4cd225a6750ad33885699e40b4c62b5862d5ac314ad618956b0c72a5863552c318a9619052b0c7a9586394ac31aa5619350b0c9285864542c320a1618f50b0caa7586513ac3269d61924eb0cc265865d32c3329561984ab0cd245866522c33091619c46b0cda3586691ac33a89619c44b0cda25867d0ac33c85619f40b0cf205864952b322a9599054acc7aa5664d4ab324a5599152acc8295663d4ab32ca1599550acca285664d42b32e9d59964eaccaa75666932b33099599b4aaccd25566652ab33891599b48accd24566751ab3388d599d44accfa1566790ab32ca5519552a8ca295464d4aa32ea1519650a8caa8546653aa3309d519c4ca8cda65466932a33a95519c4aa8cda55467522a33891519f46a8cf235467d12a33c8951a042a8cc285265d4293349d49994ea4cc275267132933699499d4aa4ce255267522933e8d499e46a4cfa25267912934085499b4ea0cd27506653a833a99419c4ca0cfa5506792a833e91419e48a0cfa35068112834085419f4c9ccf264e67d2a733c95399f489cd0234e6851273408939a04a98d0a44c6812263428d31a14894d1234a6891a4318f105bc414f104bc410f103bc40cf102bc408f10a3b426ed093b422ed083b41eed073b41aed0c3a42ee90b3a42ae90a3a43ae50e39436e50d39432e50fb843ce10eb8440dd0fb743cdd10b6440d91235446d5113544ad11234446d1113444ccd12b3448cd13b244cc9143144ec5143044ec115af454bd14af45ab9162e458b502b7608dd81b7604dd80b7600dd8636616d98536612d9843660ed98935622d5883561ed5873562cd18ab4628d189b4632cd8c33634c98db163ac18e30640bd8faf640b9912d642b5922c646b1912c648ad91ab64aa9922a646a9942964ea59329674ee5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage132 (q : ℕ) (lo : 1269954422 ≤ q) (hi : q < 1274148726) :
    Reach weight (range 132) 7 q :=
  certificate 1269954422 4194304 581 input132 (by decide +kernel) (by decide +kernel) q lo hi

private def input133 : ℕ := 0x72656d4402360d050a24cd045a65ac84d215cc451a64ec444285ec04c2954c04fa556bc4f235ab84d208447d23f23ac1c11a62d8942f6240053c30021e1850cf0c013766088bb30c31d9802ee8c1967461c93a31839d18236e4c09b72618cb930a65c98d2ae4c6157263c9b932249c9833ae0c39c7062cdb83146dc18a34e0c81870648bb832655c1912ae0c21f6e60cfb730879b98b3adcc71c6e630db732861b99330dccb176e654bb73285db98a3ed8c49f6c62cf3631279b18d3ad8c61d6c640e3631c71b19236d8c89a6c64ccb632465b18146d4c2226a60113531485a98942d4c91f6a640fb531e7da9933cd4c91e6a640f3532a75a9943ad4ca9c6a65cdb533269a99834d4cc196a60d1b43008da18644d0c2a26860d13430489a18144d0c521686250b431c81a18c40d0c89f6864cf3432479a1963ad0ca9d68660e3433269a1854accc2256660d2b33049599814accc3246661523330491998946ccc423666151b331889998b44ccc522666410b331e85998d42ccc9206663d03332c7d99953ecccb9e66658f3333275999a38cccc9c66668db33326d99814cc8c525646252b230e9591864ac8c2a56462d23231491918848c8c3a46461923231a8d918c46c8c5a3646291b231c89918c44c8c9a1646490b232285919042c8c9a064664fb23307d91993cc8cd9d64668eb23367191824ec4c0a7626013b13149989884cc4c326626312b131295898d48c4c524626411b131a8d899244c4c8a26264113131e89899642c4caa16264d0b132e81899540c4cd1f62664fb133279899c3ac4c028606153b03089d81834ec0c127606053b03009d818a4cc0c4a66062133030e99818d4ac0c625606292b031891818b48c0c8a3606411b031e8d818e46c0c6a36064d13032489819144c0c7a26065d0b032c85819542c0ca216065d03032c81819a3ec0cc9f60670f3033679819a3cc0ce1d6061152f306a9798254bcc0aa5e60152f30aa5798452bcc1a95e6054af300a5798950bcc4285e61d42f30ca1798550bcc6275e62d3af3149d79894ebcc7265e63532f3269579924abcc8255e64d22f32291799746bccb235e6551af3288d799346bccb225e65512f33485799942bccc215e66d02f33481799940bcce9f5e674f2f302b571805ab8c2ac5c61162e306b1718258b8c0ac5c60162e312ad718856b8c32b5c6155ae318a9718b54b8c52a5c62552e31aa5718c52b8c5a95c6294ae320a1718f50b8c7285c63542e3249d71914eb8c8275c63d3ae32e9971964cb8caa65c65132e3309571974ab8cc245c6691ae3328d719846b8cda25c66912e33a85719c42b8cf205c61d62d30cb1698558b4c1ac5a60962d302b1698b56b4c52b5a6255ad310ad698756b4c32b5a63552d318a9698b54b4c52a5a6394ad31aa5698c52b4c5a95a64542d320a1698f50b4c7285a64d3ad3249d69914eb4cba65a65932d32a9969944cb4cc255a66522d33091699a46b4cca35a67112d33a85699f40b4cf205a6315ac316ad618a56b0c4ab5863d52c31ca9618d54b0c62a586414ac31ea5618e52b0c6a95864d42c324a1619150b0c828586593ac32a9d61944eb0c9a75866132c32e99619a4ab0cca5586612ac33491619948b0ce235866d1ac3348d619d44b0ce225866d12c33e85619e42b0cfa05867902c324a9599154acc82a5663d52b326a5599252acc8a9566414ab32ca1599550acca285664d42b32e9d59964eaccaa75666932b33299599c4aaccda5566692ab33891599b48accea3566711ab33c89599d44accb29546554aa328a5519352a8cc285465d42a32ca151994ea8cc275467132a33699519a4ca8cea5546712aa33a91519c48a8cfa3546791aa33e89519e44a8d0215466142932ea1499a4ea4cca7526613a933a99499c4ca4cda6526752a933a91499f46a4cf235267d12934085499c4ea0cda7506693a833a99419f4aa0cf255067d22833c9141a044a0cfa64e67932733e9539a0469cd0a24e6811273429531a04a98d0a44c6812263428d31a14894d1234a6891a4318f105bc414f104bc410f103bc40cf102bc42aed0a3b426ed093b422ed083b41eed0cba430e90bba42ce90aba428e90eb9438e50db9434e50fb843ce10eb8440dd0fb7442d9103644ad51235446d5113544ad11234446d1113444ccd12b3448cd13b244cc9143144ec514b0450c113b0456bd152f452bd16ae458b9162d40add8237606dd8137602dd8037618d985b6614d984b6610d983b6624d588b5620d587b562cd18ab4628d189b4632cd8c33634c98e31636c58eb0638c1902f63ebd902e644b590ad648b191ac644b192ab648ad91ab64aa9922a646a9942964ea59329674ee5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage133 (q : ℕ) (lo : 1274148726 ≤ q) (hi : q < 1278343030) :
    Reach weight (range 132) 7 q :=
  certificate 1274148726 4194304 568 input133 (by decide +kernel) (by decide +kernel) q lo hi

private def input134 : ℕ := 0xc1e498b400a599b5138954341226593311c95732106a16b210ca96b0140995af1489d42f13e8d6ae142995ae11ab1f11668d89230684918b22041de1850cf0c186786048bb30c41d9821eecc31674608b3a30259d1862ae8c195746209ba30e49d18a20e8c31a72608d3930269c98832e4c59772638b3931a55c98e28e4c79272604fb83007dc1813ce0c39d70634d3831669c19130e0c8187064cb3830c7db9893cdcc59d6e644d3731e69b99430dcc9186e658bb73285db9952cdcc1a06c6090363107db1893cd8c89c6c648db63226db19434d8ca996c64ccb632e61b19630d8ca186c6091b53028da98046d4c2226a6210b530e85a98b40d4c99f6a644fb532679a9923cd4cb1d6a660e3532c71a99834d4c1236861d13430c89a18544d0c5a1686290b431c81a18c40d0c99f68648fb432679a1923cd0cb1d68654eb433071a19936d0cc1b6860533330a9599834accc0256661d23330891998348ccc124666052333108d998546ccc6226662d13331489998f42ccc7216664503332081998f40cccb9f66654fb332e7999963ccccd1d66664eb333075999a38cccc9c66668db33009d91874cc8c3266460d3323169591894ac8c3a5646192b231691918948c8c424646351b23188d919044c8c7a26463913232485919142c8cb20646550323327d919a3cc8cc1e64670eb233675919b38c8c227626093b13029d89894cc4c4266261933131895898e48c4c6a46263123131691898a48c4c823626391b131a8d899244c4c8a26264113131e89899542c4ca216264d0b132e81899640c4caa0626510313347d89993ec4cd9e62668f31302a1818050c0c327606153b03089d81824ec0c0a7606293303129981884cc0c725606352b031895818e48c0c6a4606451b03208d818e46c0c9a26064913032289819742c0caa16066103032e81819a3ec0ce1e6066cf30300ad798554bcc22a5e60d52f304a9798154bcc3295e6114af302a5798a50bcc4a85e62142f30ca1798c4ebcc5a75e6293af3129d79914cbcc8265e63d32f32695799448bcc9a45e64922f32e8d799546bcca235e66112f32e89799942bccc215e66d02f33281799e3ebcc1ad5c6096ae302b571805ab8c32c5c61562e308b1718358b8c12c5c60562e300b1718a56b8c4ab5c6215ae30ead718656b8c2ab5c63152e316a9718a54b8c7295c6354ae318a5718b52b8c5295c64542e320a1718f50b8c7285c63542e3269d71924eb8c8a75c6413ae32e9971964cb8caa65c65132e3309571974ab8cc245c6691ae3328d719c44b8cda25c66912e33a85719f40b8cf205c62162d30eb1698658b4c2ac5a61162d306b1698258b4c0ac5a62d5ad314ad698956b4c42b5a61d5ad31ca9698d54b4c62a5a62d52d31ca5698d52b4c6295a64942d322a1699050b4c7a85a6513ad3269d69924eb4c8a75a65d32d32c9969954cb4cca55a6612ad33291699848b4cda35a6691ad3328d699c44b4cda25a6750ad33e81699e40b4c6ab586315ac316ad618a56b0c82a5863d52c31ca9618d54b0c8a9586414ac31ea5618e52b0c6a95864d42c324a1619150b0cb27586553ac3289d61934eb0cc26586692ac33295619a48b0cca4586711ac3368d619d44b0ce225867d0ac33c85619f40b0cf205864d52b324a9599154acc82a5663d52b326a5599252acc8a95665d42b32ca1599550acca28566613ab32e9d59964eaccd265666532b33895599b4aaccea45667122b33a8d599c46accfa25667912b32ea5519652a8caa95466142a32ea1519a4ea8cca7546613aa33899519b4ca8cea5546712aa33a91519f46a8cf235467d12a33c8951a042a8cc28526693a93329d499d4ca4ce265266d32933a95499e48a4cea45267d1a933c8d49a042a4ce275066d3a83349d419d4ca0cfa5506792a833e91419e48a0d0225067d32733c9939a0469cd0a24e6811273429531a04a98d0a44c6812263448d31a14698d1244a6852253448d29a24690c33d41cf106bc418f105bc414f104bc410f103bc40cf10b3b42aed0a3b426ed093b422ed083b41eed0cba430e90bba42ce90aba43ae50e39436e50d3943ee10f38440dd10b6440d912b5448d511b5444d512b4448d111b444ccd12b3448cd143244ec91332450c513b1452c1143044ec115af454bd14af45ab9162e458b5033760add8237606dd8137602dd8037618d985b6614d984b6610d983b6624d588b5620d58b3462ad18a34632cd8c33636c98d32638c58db163ac18e30640bd90ae640b9912d642b5922c646b1912c64aad922b646ad92aa648a9942964ea59329674ee5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage134 (q : ℕ) (lo : 1278343030 ≤ q) (hi : q < 1282537334) :
    Reach weight (range 132) 7 q :=
  certificate 1278343030 4194304 556 input134 (by decide +kernel) (by decide +kernel) q lo hi

private def input135 : ℕ := 0x30f247c228c2e72234b326c24cab26820d42c6824cbb26623d2ad6428d2a66423d22d622790ae602813aa5e2894295e2792ac5a244b4522686191f41048f228044d53f236a5f10f5af489317249d4b9228cdc11962e08bb36c4619b523cc5a90414f0c18a7860843c30a1de1840cf0c0137660093b30a45d98222ecc110766187bb30c35d98818ecc39674610b3a3164dd18a26e8c592746387ba30871c98338e4c11c72604e3930a6dc98c30e4c697726489b930c75c18838e0c79970634cb831865c19030e0c9977064cb3832855c1873edcc31f6e620f3730c79b99134dcc0216c61103630081b18c3ed8c51f6c640eb631e75b19238d8c79c6c658cb632665b19630d8c1236a61d13530489a98c42d4c4a16a63903531a81a98c40d4c89f6a64cf3532479a9963ad4ca1d6a660e3532e71a99934d4c0256860523430091a18646d0c2236860d1b43008da18744d0c3226861513431881a1943ed0c99f68648fb433075a1963ad0cc9b68664d343029999864accc2a56660d2b331091998748ccc2a46662d1b33108d998746ccc3236663113331689998a44ccc7216664d03331e8199963eccca9f6665cf3332c7999993acccc1d66668e3333271999a36ccc0276461d3323089991834cc8c5a5646252b231891918848c8c723646351b23188d919044c8c7a26463913231a89919242c8c8a1646590323347d91993ec8cc1f64668f3233279919b3ac8c028626153b13089d89834ec4c127626013b131499898a4ac4c7246263523131891898b48c4c8a36263d1b131c8d898d46c4c9226264513132089899742c4ca216265d03132c81899540c4cd1f62664fb133679899c3ac4c1a860605430300a181874ec0c327606153b03069d81824ec0c6266062d3303149981894cc0c426606392b031a95818c4ac0c624606491b03228d819046c0c7a36064913032289819742c0cb21606550b032885819840c0cba060668fb033879819b3cc0c02b5e61552f308a9798354bcc12a5e60552f30ca5798352bcc0a95e62942f312a1798850bcc6a75e6313af3169d798a4ebcc9265e64132f31e9979934abcc9255e65522f32891799348bcc9245e65d1af32a8d799446bccc225e6690af33285799c40bccda05e66902f33c7d79845ab8c12d5c6056ae300b5718758b8c32c5c61562e308b1718358b8c12c5c60562e316ad718a56b8c4ab5c6215ae30ead718e54b8c6aa5c63152e316a9718a54b8c7295c6354ae318a5718b52b8c8a85c64142e31ea1718e50b8c9a75c6493ae3229d71974cb8cb265c65532e33095719948b8cd235c6651ae33889719b44b8cea15c67d02e33c81718858b4c3ac5a61962d30ab1698458b4c5ab5a6295ad312ad698856b4c72a5a63552d318a9698b54b4c7a95a6394ad31aa5698c52b4c9285a64542d320a1698f50b4ca275a64d3ad3249d69984cb4cba65a65932d3329569984ab4cd245a66522d33091699b46b4cd235a67512d33889699b44b4cf215a6750ad33e81699e40b4c72b586355ac318ad618b56b0c52b5864152c31ea9618e54b0c6aa586494ac322a5619052b0c7a9586394ac326a1619250b0c8a85865d3ac32c9d61944eb0cca65866132c3349561994ab0cda45866922c33291619c46b0cda35867512c33889619f42b0cf215867d02c326a9599254acc8aa566514ab326a5599252accba85665942b32aa1599450accc275665d3ab33699599a4caccca6566712ab33695599d48acce245666d22b33a8d599f44accf225665d4aa32ca5519452a8cc285465d42a3349d51994ea8cc275467532a33899519b4ca8cea55467522a33e8d519e46a8cfa2546810aa332a1499850a4cd27526653a933a99499c4ca4cda6526792a933a95499f48a4cf245267d1a933c8d49a042a4ce275066d3a833c99419d4ca0cfa5506792a833e91419e48a0d0225067d32733c9939a1469cd0234e6851273429531a04a98d0a44c6812263448d31a24894d1234a6891a430cf5073c41af1063c416f1053c412f1043c40ef1033c42ced0abb428ed09bb424ed08bb420ed07bb434e90cba430e90bba42ce90aba43ae50e39436e50fb843ce110b7440dd10b6440d912b5448d511b5444d5133444ad11234446d1133344acd1233450c913b2452c5143144ec51530452c1143044ec1162f456bd152f452bd16ae458b9003860cdd82b7608dd81b7604dd80b761ad98636616d98536612d98935622d58bb462cd18ab4628d18cb3630cd8db2634c98e31636c58eb0638c1902f642b9902e644b590ad648b191ac64aad922b646ad92aa648a9942964ea59329674ee5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage135 (q : ℕ) (lo : 1282537334 ≤ q) (hi : q < 1286731638) :
    Reach weight (range 132) 7 q :=
  certificate 1282537334 4194304 558 input135 (by decide +kernel) (by decide +kernel) q lo hi

private def input136 : ℕ := 0x38fad6e248bb16a260caf6825502e682452ac6824cbb26622d32d66238f3164274f2d6423152b6227d3a9622750af6025d4ac5e22c7c622256291e43048fa67e43563e244a5e10c6cdc912e6e49963624ac199285cc880037a6000bd30829e18214f0c1877861093b30e41d9881aecc58c76610bba3025dd1852ce8c19674618aba3144dd18c24e8c01d72610e3930671c98138e4c29b72620d3930c65c98532e4c59872634bb931c55c98f28e4c7937260cfb83027dc1803ce0c39d70618eb831871c18a38e0c41c70630db83166dc18936e0c81970650ab830a7db9893cdcc41e6e640e3731e6db99530dccb176e654bb730285b18042d8c2206c6090363187db18b3ed8c51f6c62cf3631a75b19238d8c79c6c648db632669b19432d8cb186c60123530a8da98446d4c1a36a6051b53008da98844d4c3a26a61513531285a98e40d4ca1f6a64cfb53227da9943cd4cc1b6a664d3530295a18348d0c1246860523430c8da18546d0c2236860d1b431089a18744d0c3226861513431c85a18c42d0c5216864103431e81a18e40d0cb1f6864cfb432c79a1953cd0c99e68668db43326da19836d0c226666093333029999864accc1a56662523331091998548ccc2246662d1b33148d998846ccc3a36663513331489999142ccc9206664503332c7d99983ccccb9e66668eb333275999a38ccc127646053b23129991864cc8c6256462d2b23149591894ac8c4256463123231491918d46c8c8a26464113231e89918d44c8ca21646490b232c81919540c8cd1f64664fb233279919c3ac8cd9d64609431302a1898050c4c2a7626113b13049d89814ec4c0276262533131c95898d4ac4c625626352313228d899046c4c7a3626391b132689899244c4c8a26265d0b132c85899542c4ca216265d0313347d899c3cc4cd9e62611430306a1818250c0c0a8606014303109d81874ec0c2a76060d3b031899818e4ac0c6256064123031e91818d48c0c8236063d1b032889819244c0cba1606590b032a85819c3ec0cd9f60670f3033679818256bcc0ab5e6015af30ca9798554bcc1aa5e60952f302a9798852bcc3a95e6194af308a5798b50bcc5285e62542f310a1798e4ebcc6a75e6313af3169d79924cbcc8a65e64132f31e9979944abcc9a55e6492af32a91799448bcc9a45e65d1af32c8d799546bcca235e66112f33485799942bcce205e66d02f33c7d79845ab8c1ad5c6096ae302b571805ab8c32c5c61562e308b1718358b8c5ab5c6295ae312ad718856b8c72a5c63552e318a9718b54b8c7295c6354ae318a5719250b8c8a85c64142e31ea171944eb8c9a75c6493ae3229d71974cb8cb265c6652ae33095719948b8cc245c66d1ae3348d719946b8ce225c66d12e33a85719f40b8cf205c62562d310b1698758b4c32c5a61562d308b1698c56b4c5ab5a6295ad312ad698856b4c72a5a63552d318a9699052b4c7a95a6394ad31aa5699250b4c8a85a64142d32c9d69954eb4ca275a64d3ad3309969974cb4cd255a6652ad33095699a48b4cca45a66122d3388d699b46b4cd235a67512d33889699b44b4cfa15a6790ad33e81699e40b4c72b586355ac318ad618b56b0c8aa5864152c31ea9618e54b0c6aa586494ac322a5619052b0c7a95864d42c324a161974eb0cb27586553ac3289d61994cb0cc265866d2ac3349561994ab0cda45866922c33a8d619c46b0cda35867512c33e85619e42b0c9aa5664952b322a9599452acc9a9566494ab32ea1599650accaa85665142b3309d599b4caccca6566752ab33895599b4aaccea45667122b33691599d46accfa25667912b32ea5519652a8caa9546514aa330a1519a4ea8cca75467532a33899519b4ca8cea55467922a33e8d519e46a8d02154665429330a1499b4ea4cd27526653a933a99499c4ca4cf255267d22933c91499f46a4cf23526810a933a9d419c4ea0cda75067d32833c99419f4aa0cf255067d2283408d41a144a0d0225067d32733c9939a0489cd0a34e6811a73428939a14a98d0254c6852263448d31a24894d1234a621ea077a819ea057a811ea037a809ea017a801ea0e78835e20c7882de20a78825e2087881de21776859da1576851da1376849da1176841da1a74865d2187485dd21674875ca1c7286dca1f70879c2216e881ba216c881b2256a891aa236a899a22568891a2236889d9a26668959a286489d9229628a18a27628a98229608a18227608b17a2b5e8a97a2d5c8b1723d502e1803860cdd82b7608dd81b7604dd80b761ad98636616d98536612d989b5624d588b562ed18b3462ad18cb3630cd8db2634c98e3163ac18e30642bd902f642b9912d642b5922c646b192ab648ad92aa650a593a9674ee5dc3b77
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage136 (q : ℕ) (lo : 1286731638 ≤ q) (hi : q < 1290925942) :
    Reach weight (range 132) 7 q :=
  certificate 1286731638 4194304 571 input136 (by decide +kernel) (by decide +kernel) q lo hi

private def input137 : ℕ := 0x288a582250e2876274fa57224d0ab702111316824d12d682392306428512a642651af6021952e5e27d12d5c26932c5c2691c1234a1f91e52f490aa74429b38246b5c1126adc8d326e4a173220e25e18412f0c1937660093b31039d98918ecc29774604bba30c59d1842ce8c31574614aba3164dd18926e8c592746347ba3183dd1813ae4c09c72614db931069c98a32e4c79672634ab932251c99028e4c29f7060cfb83027dc1813ce0c39d7062ce3831e69c18f32e0c91870644c3831e61c1942ae0c51f6e628f3731279b99236dcc81b6e63cdb732e61b99630dcc0a16c60d0363147db18e3cd8c69e6c640eb632671b19138d8c81c6c64cdb632c69b19534d8ca1a6c65ccb632865b19730d8c0256a60523530a8da98446d4c1236a6051b530e89a98b42d4c6a06a6310353267da9963cd4ca9e6a660eb532a75a99934d4c1a5686052b430891a18348d0c1246861d1b430a8da18446d0c1a3686091b431089a18744d0c322686390b431885a19040d0c7a06863903432c7da1973cd0cc1d68664e343326da1844cccc1a6666053333009999874accc325666152b33089599834accc4a46662123330e91998548ccc6236662d1b33148d998946ccc4236663913331a89998b44ccc9216663d0b333475999b38ccc1a7646053b23129991874cc8c326646312b231695918a4ac8c6246462d23231491918f46c8c6a36464913232289918f44c8c9a16465d03232c81919540c8cd1f64664fb233875918350c4c12862605431300a189874ec4c327626153b13089d89834ec4c127626313313169989894cc4c426626392b131895898d48c4c923626451b13208d898f46c4c9a26264913132289899742c4cb21626550b132885899840c4cba062668fb133879899b3cc4c02960611430302a1818050c0c4a7606213b030e9d81864ec0c2a7606113b031899818a4cc0c8256063d2b031c95819048c0c7a4606352303268d819146c0c8236063d1b032a89819444c0c9a26065d0b032c85819542c0cca0606610303387d819d3cc0ce1e6066cf30306ad798256bcc0ab5e6015af310a9798754bcc32a5e61552f306a9798254bcc4a95e6214af30ea5798552bcc6285e62942f312a1798850bcc7275e6353af3189d798f4cbccaa55e6512af32695799648bccaa45e65122f32691799746bccaa35e66112f33685799a42bccca15e67102f33681799e3ebcc2ad5c6116ae306b571825ab8c0ad5c6016ae310b1718758b8c32c5c61562e308b1718358b8c62b5c62d5ae314ad718956b8c42b5c63952e31aa9718c54b8c8295c63d4ae31ca5718d52b8c6295c64942e322a1719050b8c7a85c6513ae3269d71924eb8cc265c65d32e32c9971994ab8cc255c66922e33291719848b8cda35c6691ae3328d719d44b8ce225c66d12e33c85719d42b8cfa05c67902e312b1698858b4c3ac5a61962d30ab1698c56b4c5ab5a6255ad320a9698f54b4c72a5a63552d318a9699052b4c7a95a6394ad31aa5699350b4c9285a64542d320a169964eb4caa75a6513ad3269d69984cb4cd255a6652ad33095699a48b4cca45a6711ad3368d699a46b4cea25a67112d33e85699e42b4cfa05a67902d31cad618d56b0c62b5864952c322a9619054b0c7aa5864d4ac324a5619152b0c8295863d4ac32aa1619350b0c9285865d3ac32c9d61954eb0ca275866932c3329961984cb0cda5586692ac33295619c48b0cda45866922c33a8d619c46b0cda35867512c33e85619e42b0ca2a5664d52b324a9599154accb29566554ab328a5599352accba85665942b32aa159984eacce265666d32b33499599d4aacce255666d2ab33a91599c48accf23566751ab33e89599e44accba9546594aa32aa5519950a8cc28546693aa3329d519d4ca8ce265466d32a33c95519d4aa8cfa45467922a33e8d519e46a8d02154669429332a1499850a4cda7526693a93329d499d4ca4ce265267d2a933c95499f48a4cf245267d1a93408949a042a4cea7506713a83369d419f4ca0cf265067d2a833c95419f48a0d0235068512834089419f4c9ccf264e6812a73409139a1469cd0234e6851273429531a14898d1234c689225310f503bd40cf502bd408f501bd404f500bd400f507bc41cf106bc418f105bc414f104bc410f10bbb42ced0abb428ed09bb424ed08bb434e90cba430e90bba43ce50eb9438e50db943ee10f38442dd1037444d910b6440d9133544ad51235446d5133444ad11234446d113b344ccd143244ec91531452c5143144ec51530452c11430458bd15af454bd16ae47aa09c30170c01c3086ec1dbb066ec15bb046ec0dbb0d6cc31b30b6cc29b3096cc51ab136ac49ab1768c59a31568c659b1866c6d931a64c758b1c62c79831d60c7183215ec817b215cc8d6b225ac91632358c955b2456c99532554ca14b2752ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage137 (q : ℕ) (lo : 1290925942 ≤ q) (hi : q < 1295120246) :
    Reach weight (range 132) 7 q :=
  certificate 1290925942 4194304 585 input137 (by decide +kernel) (by decide +kernel) q lo hi

private def input138 : ℕ := 0x7a658d04b215ecc42295acc4f2254cc4ca15cc848a856c8522650c04f255ab8461b8a438fc422a66211747088da18449133d234b1d11f56e8828a786184bc30c1de18326ecc2917662c6bb30461d1862ce8c611746387ba30275c98538e4c11b72628d3931069c98b32e4c39972634bb932059c9902ae4c79472614fb83067dc1823ee0c09f70604f3831675c19132e0c71970640c3832855c18240dcc0a06e6010373167db9873edcc51e6e634eb73246db99136dcc81b6e644d3732665b99730dccb186e6010b630c81b18240d8c61f6c62cfb632275b18f3ad8c99c6c644e363266db19634d8ca9a6c65ccb632c65b19730d8c0256a60923530291a98546d4c1a36a6091b53028da98544d4c5a16a63903531a81a9933ed4cb1e6a650f3533075a9973ad4cd1b6a664d3530695a1804ad0c1a46860923430291a18546d0c5a26862113430e89a18e42d0c6216864103431c81a1973ed0ca9f68650fb432a79a1983ad0cd1c68664e343326da1854cccc1a6666252b33109599854accc2256662123330e91998648ccc4a36663913331a89998c44ccca206666ceb333275999b38ccc227646093b23029d91804ec8c526646253323109991874cc8c3266462d2b231295918d48c8c6246462d23231491919046c8c9226464513232089918f44c8cb216464d0b232e81919640c8caa064668fb23327d919b3cc8cc9e64611431306a1898050c4c4276261d3b13049d898c4cc4c526626312b132091898f48c4c724626352313228d899046c4c7a36265113132689899244c4cba1626590b132a85899c3ec4cd9f62670f3133679898550c0c22860609430300a181884ec0c3a7606193b030a9d818e4cc0c6a6606313303149981904ac0c7a5606392b032291819048c0c7a4606392303228d819644c0caa26064d13033085819742c0cb216066503033081819d3ec0ce1f6066cfb033679818456bcc1ab5e6015af310a9798754bcc32a5e61552f308a9798354bcc4a95e6214af30ea5798652bcc6285e62d42f314a1798950bcc7275e6353af3189d79934cbcc9265e64532f3209979964abccaa55e6512af32695799748bccb245e65522f32891799746bccb235e66512f33089799b42bccd215e67502f3388179865ab8c2ad5c6116ae306b571825ab8c4ac5c62162e30eb1718658b8c2ac5c61162e318ad718b56b8c52b5c6255ae31ea9718e54b8c6aa5c63152e320a5718f52b8c7295c6354ae326a1719250b8c8a85c64142e31ea171954eb8ca275c64d3ae3309971974cb8cd255c6652ae33095719a48b8cca45c6711ae3368d719d44b8ce225c66d12e33e85719e42b8cfa05c67902e314b1698958b4c42c5a61d62d30cb1698d56b4c62b5a6295ad320a9698f54b4c72a5a63552d322a5699052b4c7a95a6394ad31aa5699350b4c9285a64542d32e9d69964eb4caa75a6513ad3309969994ab4cd245a66522d3388d699b46b4cea25a67112d33e85699e42b4cfa05a63d5ac31cad618d56b0c62b5864952c322a9619054b0c7aa5864d4ac324a5619152b0c8295865942c32aa161974eb0cb27586553ac3349961994cb0cc26586712ac33695619a4ab0ce245866d22c33a8d619c46b0cf225867512c33e85619e42b0caaa5665152b326a9599254accb29566554ab328a5599352accba85665942b32aa159994eaccc275667132b33699599a4caccea5566712ab33a91599c48accfa3566791ab33e89599e44acd0215665d4aa32ca5519552a8cca85466142a3369d519a4ea8cca75467532a33899519f4aa8cf255467d22a33c91519f46a8cf23546810aa334a1499950a4cc28526713a93369d499a4ea4cea65267d2a933c95499f48a4cf245268112933a9d419c4ea0cda75067d32833c99419f4aa0d0235068512834089419f4c9cd0254e6812273428d39a0469cd0a24e6852a63429131a24698d1a44a689225312f5043d40ef5033d40af5023d406f5013d402f5003d420f107bc41cf106bc418f105bc414f104bc42eed0b3b42aed0a3b426ed093b422ed0d3a432e90c3a43ee50f3943ae50e39436e50fb843ce110b7440dd1136442d9103644cd512b5448d511b544cd112b4448d113b344ccd143244ec91531452c5143144ec51530452c11430458bd15af45ab91ea8370c09c30170c01c3086ec1dbb066ec15bb046ec0dbb0e6cc35b30c6cc2db30a6cc51ab136ac49ab1768c59a31568c659b1b64c69931d62c718b1f60c79831d60c857b215cc8d6b225ac95632458c8d632556c99532554ca14b2752ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage138 (q : ℕ) (lo : 1295120246 ≤ q) (hi : q < 1299314550) :
    Reach weight (range 132) 7 q :=
  certificate 1295120246 4194304 552 input138 (by decide +kernel) (by decide +kernel) q lo hi

private def input139 : ℕ := 0x89337026d3276c228f326820d32f682053ae6820d3af6627d0aa662411af6426d22b6426d22c6220152f6025d32f602810ae6027d42a5e2390c423e9df91558f48f2b764914bb248a5d11562e490b2664a95b320c29e1812aecc094766049bb31045d98c1cecc31674628aba31055d1862ae8c3947463093a31649d18e22e8c09d72614e3930871c98338e4c09c72620db930a6dc98a34e4c59972624cb931a5dc9912ce4c99472644a3931e51c9833ee0c59d70634e3832069c19132e0c8197063ccb832c5dc1932ee0c1a06e60103730e7db9883cdcc79c6e64cdb732a65b99730dcc0a16c62103630881b18240d8c71f6c630fb63167db18e3cd8c69e6c644eb631e75b19338d8c99b6c65cd3632c69b19534d8ca1a6c65ccb630095a98248d4c0a46a6191b530a8da98246d4c0a36a62113530e89a98644d4c7216a64103531e81a98e40d4ca9f6a650fb53267da9973cd4cb1e6a660eb53346da99936d4c026686012b430a91a18248d0c4a3686151b431689a18a44d0c422686390b431885a18e40d0ca9f68650fb432a79a1943cd0cc9d68668e3433271a19a36d0c326666113333069999814cccc4256661d2b330c9599854accc5246662123330e91998648ccc5a3666291b331c89998d44ccc622666490b332285998f42ccca2066660f3333675999a3acccd9c666014323049d918b4cc8c4a66461d33231a95918b4ac8c7246463523231891918b48c8c7a3646391b231a8d919344c8c9226464513231e89919642c8ca216465d03232c81919540c8cd9f64668fb23327d919b3cc8ce1d64605431300a189894ec4c4276261d3b130a9d89844ec4c6266262d33131499898f4ac4c725626352b132091898d48c4c9a3626491b13228d899046c4c7a36265513132889899344c4c9226265d0b132c85899542c4cc206266cfb133a79899c3cc4cd9e626054b0300a5818650c0c228606094303109d81874ec0c327606153b031c99818c4cc0c8a5606412b031e95818e4ac0c8a46063d2303268d819246c0c8a36065913032a89819344c0cc216065d0b033281819840c0ce9f60670fb033879818058bcc2ab5e6115af306ad798256bcc0ab5e6015af312a9798854bcc3aa5e61952f308a9798a52bcc4295e61d4af30ca5798552bcc5a85e62942f3209d798f4ebcc7275e6353af3269979924cbccba55e6552af32695799748bccb245e65522f32891799846bccba35e66512f33089799c42bccda15e6690af33881799b40bcc3ad5c6196ae30ab571845ab8c12d5c6056ae312b1718858b8c3ac5c61962e30ab1718c56b8c5ab5c6295ae312ad719054b8c7aa5c63952e31aa9718c54b8c8295c63d4ae31ca5718d52b8c9a85c64942e322a1719050b8cb275c6553ae3289d71934eb8cc265c6692ae3329571984ab8cd245c6711ae3368d719d44b8ce225c67d0ae33c85719e40b8c5ac5a62962d312b1698858b4c3ac5a6395ad31aad698c56b4c5ab5a6295ad322a9699054b4c7aa5a63952d31aa9699252b4c8a95a6414ad328a1699350b4c9285a65d3ad32c9d69954eb4ca275a66532d33099699a4ab4cca55a66d22d33491699948b4cea35a6711ad3368d699d44b4cfa15a6790ad320ad618f56b0c72b586355ac326a9619254b0c8aa5864152c31ea9619352b0c929586454ac32ea1619650b0caa85865142c3309d61964eb0cd265866532c33895619b4ab0cd255867122c33691619d46b0ce235867d12c33c89619f42b0cb2a5665552b328a9599354accba9566594ab32aa5599452accc285665d42b32ca1599a4eaccca7566613ab33899599b4caccea5566712ab33a91599f46accf235667d12b34085599852a8cba95466942a332a1519850a8cda7546693aa3329d519d4ca8ce265467d2aa33c95519f48a8cf245467d1aa3408951a042a8cd28526654293389d499b4ea4cd275267532933e95499e4aa4cfa45267922934089499d4ea0ce275067d32833c9941a046a0d0a2506811283409539a0489cd0a34e6852a63449131a24698d1a44a689225312f5043d40ef5033d40af5023d406f5013d402f5003d420f107bc41cf106bc418f105bc414f10bbb42ced0abb428ed09bb424ed0dba434e90cba430e90fb943ce50eb9438e5103843ee10f38442dd1037444d910b6440d9133544ad51235446d5133444ad1123444ecd1333450c913b2454c514b1450c51530452c1143045abd162f456bd16ae47aa0dc30270c05c30070c21bb076ec19bb056ec11bb0f6cc39b30d6cc31b30b6cc51ab136ac49ab1768c59a31568c6d931a64c758b1c62c7d831e60c7583215ec8973215cc916b235ac896b2558c91632358c995b2556c99532554ca14b2752ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage139 (q : ℕ) (lo : 1299314550 ≤ q) (hi : q < 1303508854) :
    Reach weight (range 132) 7 q :=
  certificate 1299314550 4194304 569 input139 (by decide +kernel) (by decide +kernel) q lo hi

private def input140 : ℕ := 0xa39ab81227573812e9543812259936124796b612e9d4b512c9d4b5118798b4106958341347d6b41268d7b2126996b2100a5831142a552e14c9d4ae11e42311533108927844396be230a9f1195aec85327448d73723acda91c66d480017a6085bc30051d98824ecc3907662c7bb31239d98132e8c59674624aba31651d18c24e8c61174614eb930c71c98538e4c19c72604e3930a6dc98b32e4c49972634c3931e5dc9902ce4c99472640a3931675c18c38e0c89a70640d3831a69c18f32e0c89870650bb830085b98440dcc1206e6010373187db98f3adcc91c6e64cdb73246db99632dccb186e6110b630c81b18440d8c69f6c634f3631879b1923ad8c89d6c650e3632671b19238d8cb1b6c650db632a69b19434d8ca996c6092b530295a98448d4c1a46a60923530e8da98346d4c5226a62513530e89a98c42d4c8206a63903532a7da9943ed4cb9e6a650f3533075a99a38d4cc1c6a668db530099a1854ad0c225686052b430c91a18348d0c124686052343128da18846d0c2a36863113431689a18f42d0c721686350b432481a19040d0c7a06865cfb432c7da1993ad0cc1d68664e343346da19936d0c0276661933330a99998a4accc3256662d23331491998948ccc4246661d2333188d998b46ccc8226663913331a89999242cccaa0666510333268199993ecccc1f66668f3333875999b3acccd1d6666ce3330c9d91854ec8c227646093b231099918d4ac8c5a5646292b231a91918c48c8c8a3646411b231e8d919344c8c8a26464113232c85919442c8cba0646590323367d919a3ec8cc9f64670f3233679919a3cc8ce1d646014b1308a1898350c4c0a8626014313109d89874ec4c327626153b131a99898c4cc4c5a6626412b131a95899148c4c8246263d23131a91899346c4c8a36265913132889899344c4cc216265d0b132c85899940c4ce9f62670fb133a79898352c0c129606054b0300a5818750c0c32860611430302a1818b4ec0c527606253b03109d81874ec0c327606393303189981914ac0c8256064923032291819048c0c7a4606511b03268d819246c0cba26065913033085819a40c0cca06066103033a7d819c3ec0ce9e60670f30300b1798556bcc22b5e60d5af304ad798156bcc02b5e62552f310a9798754bcc32a5e61552f316a5798a52bcc4a95e6214af30ea5798652bcc6285e62d42f314a179904ebcc7a75e6353af3289979934cbcc9265e65d2af32c9579954abcca255e65d22f32c91799548bcca245e6611af32e8d799a44bccca25e66112f33885799b42bccea05e67102f30eb571865ab8c2ad5c6116ae306b5718a58b8c4ac5c62162e30eb1718658b8c6ab5c62d5ae314ad719054b8c7aa5c63952e31aa9719152b8c8295c63d4ae31ca5718d52b8c9a85c64942e322a171974eb8cb275c6553ae3289d71984cb8cd255c6652ae33491719948b8ce235c66d1ae33a89719c44b8cfa15c6790ae33e81718b58b4c52c5a62562d310b1698758b4c72b5a6355ad318ad698b56b4c8aa5a64152d31ea9698e54b4c9295a6454ad320a5699450b4c9a85a64942d32e9d69964eb4caa75a6513ad3329969984cb4cda55a6692ad33295699b48b4cd245a6751ad3388d699b46b4cea25a67d0ad33c85699056b0c7ab586395ac31aad619354b0c92a5864552c328a5619352b0c929586454ac32ea1619650b0caa8586613ac32e9d619a4cb0cca6586712ac33695619d48b0ce245866d22c33a8d619f44b0cf225865d52b32ca9599554acca2a5664d52b32ea5599652accaa9566514ab330a1599750accd27566653ab3309d599d4cacce265666d32b33a95599d48accfa3566791ab33e8959a042accc295465d4aa334a1519950a8cc28546713aa3369d519a4ea8cea65467d2aa33c95519f48a8cf245468112a334a1499950a4ce275266d3a933c99499d4ca4cfa5526792a933e91499e48a4d022526753a83389d419f4ca0cf26506851a83408d41a144a0d0254e6852273409139a1469cd1254c6852a63449131a24698d1a44a689225314f504bd410f503bd40cf502bd408f501bd404f500bd400f508bc420f107bc41cf106bc418f105bc414f10bbb42ced0abb428ed09bb436e90d3a432e90c3a43ee50f3943ae50e39440e10fb8442dd1037444d910b644cd512b5448d511b544cd112b4448d113b344ccd14b2450c913b2454c514b1450c515b0454c114b0450c116af458bd15af45ab91ea8470c0dc30270c05c30070c21bb076ec19bb056ec11bb106cc3db30e6cc35b30c6cc2db3146ac4dab126ac5da31668c699b1b64c758b1c62c7d831e60c7583215ec8973215cc916b235ac896b2558c91632358c995b2556c9d532654c95532852ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage140 (q : ℕ) (lo : 1303508854 ≤ q) (hi : q < 1307703158) :
    Reach weight (range 132) 7 q :=
  certificate 1303508854 4194304 571 input140 (by decide +kernel) (by decide +kernel) q lo hi

private def input141 : ℕ := 0x12318ba1147d83711285737114956361109d5b6126817b512ca153212a916b11429553112e95730136a95ac11c9619193b0c87317648d5b920211e9801af0c08c7860c5bc3042de1812cecc1947660c9bb31445d98622ecc2917662083b3143dd9881eecc31874628bba31459d1892ae8c5947463893a31c45d1803ae4c39c72618db930a6dc98c34e4c61972644bb93205dc9922ce4c8167263cab932651c9883ee0c39f7060cfb831279c1883ce0c31e70624eb831c6dc19134e0c99970648cb830485b98142dcc1a06e60903730081b98b3edcc61e6e62cf3731a75b99236dcca996e65cc3732a61b98642d8c2a16c62103630e81b18d3ed8c81e6c638f3632475b19438d8c99c6c648e3632a6db19734d8cc196c6112b530495a9804ad4c1246a6052353108da98546d4c5226a6350b532281a99040d4c7a06a63903532e7da9963cd4ca1e6a664eb533271a99a36d4cc9b6a60933430299a1864ad0c2a5686112b430695a1814ad0c3246861523430691a18248d0c0a46861d1b430c8da18c44d0c5a2686390b432481a18f40d0cb1f68654fb432e79a19a3ad0cc9d68660eb433671a19a38d0cc9c68668db430a9999844cccc1a66662d2b331495998c48ccc5a46662123331c8d998b46ccc7a2666490b332285999440ccc9a066664fb33307d999a3ccccc1e66670eb333675998250c8c0a8646193b230a9d91824ec8c0a76463133231699918a4cc8c4a6646392b231a95918e48c8c6a4646491b231e8d919344c8c9226464513232c85919740c8ce1f64670f3233679918054c4c0a96260d431304a1898150c4c028626253b13109d89874ec4c327626153b131c99898d4cc4c8256263d2b131c95899148c4c8246263d2313268d899246c4c8a36265913132a89899444c4c9a2626610b132e85899840c4ce9f62674f3133879898254c0c0aa606114b0306a5818252c0c0a9606014b0310a1818750c0c1a8606094303169d81884ec0c7a6606393303249581914ac0c8256063d2b032491819148c0c8246063d23032a8d819446c0c9a3606491b032e89819644c0caa26065113033281819d3ec0ce1f6060962f302b1798058bcc32b5e6155af308ad798356bcc12b5e6055af314a9798954bcc42a5e61d52f312a5798852bcc3a95e63942f31aa1798c50bcc5a85e6453af3209d798f4ebcc7275e6353af32a9979944cbcc9a65e64932f32e9579964abccaa55e65d22f32c91799548bccc235e66512f33885799b42bccea05e67102f312b571885ab8c3ad5c6196ae30ab571845ab8c5ac5c62962e312b1718858b8c3ac5c6395ae31aad718c56b8c5ab5c64552e320a9718f54b8c72a5c63552e324a5719152b8c8295c63d4ae328a1719350b8c9285c64542e32e9d71964eb8caa75c6513ae3329971984cb8cd255c6652ae33691719a48b8cea35c6711ae3368d719d44b8cfa15c6790ae318b1698b58b4c52c5a62162d31cad698d56b4c62b5a64952d320a9698f54b4c9a95a6494ad322a5699052b4c7a95a65542d328a1699350b4cba75a6593ad32a9d69944eb4cd265a66532d33099699b4ab4cd255a6652ad33891699b48b4cd245a6751ad3388d699b46b4cea25a67d0ad33c85699156b0c82b5863d5ac31cad618d56b0c9aa5864952c322a9619452b0c9a9586494ac32ea1619650b0caa85865142c3309d61974eb0cda65866932c33299619d4ab0ce255866d2ac33a91619c48b0cda4586751ac33e89619e44b0cbaa5665952b32aa9599454accba9566594ab32aa5599452accc28566693ab3329d599d4cacce265666d32b33a95599e48accea45667d1ab33c8d59a042accc295466942a332a1519c4ea8cda7546693aa33a99519f4aa8cf255467d22a33c9151a044a8cda852669429332a1499d4ea4ce275266d3a933e99499e4ca4cfa5526792a933e9149a144a4d022526753a833e99419e4ca0d024506851a83408d41a144a0d0a54e6812a73429139a0489cd0a34e6892a63449131a24698d1a44a689225316f5053d412f5043d40ef5033d40af5023d406f5013d402f5093c422f1083c41ef1073c41af1063c416f10c3b42eed0b3b42aed0a3b426ed0e3a436e90d3a432e90c3a43ee50f3943ae5103843ee110b7440dd11b6444d910b644cd512b5448d5133444ad11234450cd13b344ccd1532452c9143244ec91531452c51431456c11530452c1143045cbd16af458bd15af47aa15c30470c0dc30270c05c30070c29bb096ec21bb076ec19bb056ec45b3106cc3db30e6cc35b30c6cc55ab146ac4dab126ac5da31668c699b1c64c6d931d62c718b1f60c79831d60c897b215ec8973215cc916b235ac896b2558c91632656c955b2754c99532852ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage141 (q : ℕ) (lo : 1307703158 ≤ q) (hi : q < 1311897462) :
    Reach weight (range 132) 7 q :=
  certificate 1307703158 4194304 573 input141 (by decide +kernel) (by decide +kernel) q lo hi

private def input142 : ℕ := 0x58c5af4441064e449a260c84d255ec04ea954c047218848d23f23ea5f11b58f087327442d93a226d5c11a66dc91b2664b172f2001de9820af4c20e786106bc30635e18118f0c30a78604bbb3005dd9842cecc19676610abb30455d98528ecc1147661c9bb30e49d98b22ecc5117661c8bb31839d98430e8c5177462cb3a31459d18a2ae8c29d72628db931869c98d32e4c6197262ccb931a61c9922ee4c89772648b3931e59c9853ee0c49e70618f3831c6dc19134e0c99970640cb832a61c19430e0cb17706090b730285b98640dcc2206e60d03731a7db98e3cdcc61e6e62cf373286db99236dccb996e658cb730e85b18642d8c0a16c62103631c7db18d3ed8c79e6c638f3631a79b1933ad8ca1c6c64ce3632e6db19734d8c2256a6012b530c91a98148d4c2a36a63113531489a98944d4c7a16a64503531e81a9963ed4ca9f6a65cf3533275a9983ad4cc9b6a60533430099a1864ad0c2a56860d2b430e91a18348d0c5a3686251b43108da18746d0c522686410b431c85a19240d0c8a068668eb433275a19a38d0c127666053b33009d99884cccc3266661533330899998b4accc3a56663123331691998a48ccc4a4666351b332289999044ccc7a26663913332485999540ccca2066668fb33327d99983ecccd1e66670eb333675998350c8c12864605432300a191874ec8c327646153b23089d91834ec8c6266462d33231c95918d4ac8c8246463d23231c91918d48c8c923646451b23208d919444c8c9a26464913232c85919542c8cc2064670fb23367d919c3cc8c02a626054b130ea1898650c4c2286260d431304a1898150c4c527626213b130e9d89864ec4c726626313313249589914ac4c8256263d2b132291899048c4c7a4626511b13268d899146c4cba26265913132a89899444c4cd206266503133081899d3ec4ce1f62674f3133879898154c0c229606014b0312a1818850c0c328606114303169d818a4ec0c4a7606213b032099818f4cc0c726606353303269581924ac0c9a46064523032a8d819446c0c9a36065d13032c89819544c0ca22606650b033481819940c0ce9f6060d62f304b1798158bcc02c5e61d5af30aad798456bcc1ab5e6095af302ad798b54bcc52a5e62552f310a9798c52bcc5a95e6294af312a5798852bcc7285e63542f318a179914ebcc8275e63d3af32c9979954cbccba55e6592af32895799748bccb245e65522f3328d799846bccd225e66512f33a85799c42bccda15e67502f3388179895ab8c42d5c61d6ae30cb571855ab8c22d5c62d62e314b1718958b8c42c5c6395ae31aad719154b8c82a5c63d52e31ca9719252b8c8a95c6414ae31ea5719550b8ca285c64d42e324a171974eb8cb275c6553ae3289d719a4cb8cca65c66132e33695719a4ab8cca55c67122e33691719a48b8cea35c6711ae3368d719d44b8cfa15c6790ae318b1698b58b4c52c5a62562d31ead698e56b4c6ab5a6315ad324a9699154b4c82a5a63d52d326a5699252b4c8a95a6414ad32ca1699550b4ca285a64d42d32e9d69964eb4caa75a66932d3329969984cb4ce255a66d2ad33495699c48b4cda45a6751ad3388d699e44b4cea25a67d0ad324ad619156b0c82b5863d5ac31cad619454b0c9aa5864952c322a9619552b0ca295864d4ac324a5619750b0cb28586613ac33699619a4cb0cea5586712ac33695619d48b0ce24586791ac33a8d619f44b0cf225865d52b32ca9599554acca2a5665d4ab32ca5599552accca85666142b3349d59994eaccea65667132b33699599e4aaccea55667d22b33c91599f46accf23566810ab332a5519852a8cd285466542a3389d519b4ea8cf265467532a33e95519e4aa8cfa45467922a34089519b50a4cd285266542933a9d499c4ea4cda75267d32933c99499f4aa4cf255267d2293408d49a144a4d022526753a833e9941a04aa0d024506851a83408d41a144a0d0264e6852a73409539a1489cd0244e6891a73428d39a24a98d1244c68d225316f5053d412f5043d40ef5033d40af5023d406f5013d402f5093c422f1083c41ef1073c41af1063c430ed0bbb42ced0abb428ed0e3a436e90d3a432e90c3a43ee50f3943ae51038444dd10b7440dd11b6444d910b644cd512b5448d5133444ad11234450cd13b3454c914b2450c913b2456c51531452c51431456c11530452c1172f45abd162f456bd1ea8570c11c30370c09c30170c01c30a6ec25bb086ec1dbb066ec45b3106cc3db30e6cc35b3156ac51ab136ac61a31768c699b1c64c6d931e62c758b1c62c7d831e60c897b215ec8973215cc916b235ac95632656c955b2854c9d532654ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage142 (q : ℕ) (lo : 1311897462 ≤ q) (hi : q < 1316091766) :
    Reach weight (range 132) 7 q :=
  certificate 1311897462 4194304 565 input142 (by decide +kernel) (by decide +kernel) q lo hi

private def input143 : ℕ := 0x99f5ae04a9a62d049a15ccc50a750c84ba45cc44a978a42d7be21ac9d12856dc94af664004bd30019e9802eecc29576608abb30055d98228ecc3937662c8bb30e45d98c20ecc50f76600dba30a65d18430e8c5977462cb3a30875c9823ae4c09d72618e3930a71c98b36e4c49b72638cb931a65c99030e4c99772648bb93205dc9932ce4c91672614fb831079c18f38e0c69c70630e3832269c18f34e0c89970658c3832a5dc18242dcc0a16e61103730681b98240dcc71f6e634fb73187db98e3cdcc91d6e640eb732671b99436dccb9a6e654d3732869b99432dcc0a26c6110b630685b18640d8c79f6c634fb632279b18f3cd8c99d6c658e3632a71b19438d8c99c6c65cdb632c6db19436d8c0266a6152b530c91a98548d4c2246a60d23530491a98148d4c5236a6251b530c8da98546d4c5226a6410b531c85a99240d4cb9f6a65cf3532c79a99a3ad4cc1d6a668e3530899a1834cd0c0a66860133431095a1874ad0c3256862123430c91a18548d0c6226862d13431489a19340d0c920686410343307da1973cd0cd9c68668e343049d99814eccc4a66662133330e9999864cccc2a6666312b331695998a4accc4a56663123331a8d999244ccc8a26664113331e89999342cccba06665903332a81999a3ecccc9f66668f3333279999c3acccd9d66611432306a1918150c8c4276461d3b230c9d91854ec8c2276463133231699918f4ac8c725646352b232091918f48c8c9a3646451b23208d918f46c8ca226464d13232489919742c8cb21646610323387d919b3ec8ce9e64670f3233679918254c4c0aa626114b1300a5898850c4c3a862611431304a1898b4ec4c527626213b130e9d898f4cc4c726626353313189989924ac4c8256264d23132491899148c4c7a4626551b13288d899246c4cb226265513133285899842c4cd2062674fb133a79898454c0c1aa60609530302a9818552c0c2296060d4b0304a5818152c0c02960625430310a1818650c0c2a8606313b032099818e4cc0c6a66064d2b032095818f4ac0c9a46064923032291819646c0caa3606511b03268d819744c0cb226065513033485819942c0cca060674fb033a7981805abcc22c5e60d62f302b1798058bcc42b5e61d5af30cad798556bcc22b5e62d52f314a9798954bcc42a5e61d52f318a5798b52bcc5295e6254af31ca1798d50bcc6285e6493af3229d79904ebcc7a75e65932f32a9979944cbcc9a65e65d2af32c9579954abccba45e65922f3328d799846bccd225e66512f33885799b42bccea05e6256ae30eb571865ab8c62c5c62d62e314b1718958b8c72b5c6355ae318ad719254b8c8aa5c64152e31ea9719352b8c9295c6454ae320a5718f52b8cb285c65542e328a1719350b8cba75c6593ae32a9d719a4cb8cca65c66132e33695719a4ab8cca55c67122e33691719a48b8cea35c6711ae3368d719e44b8cea25c67d0ae33c85718c58b4c5ac5a62962d320ad698f56b4c72b5a6355ad326a9699254b4c8aa5a64152d31ea9699352b4c9295a6454ad32ea1699650b4caa85a65142d3309d69974eb4cb275a66932d33299699c4ab4cda55a67122d33691699d46b4cfa25a67912d324ad619156b0c82b5863d5ac32aa9619454b0c9aa5864952c32ca5619552b0ca295864d4ac32ea1619650b0caa8586653ac3309d619c4cb0cda65866932c33a95619c4ab0cda55867522c33891619f46b0cfa25867912c34085619754accb2a5665552b328a9599752accb29566554ab332a1599850accd27566653ab33a99599c4caccf255667d22b33c91599f46accf23566810ab332a5519852a8cda85466942a332a1519d4ea8ce275466d3aa33e99519e4ca8cfa5546792aa33e9151a144a8d02254671429336a1499a50a4cea7526713a93369d499f4ca4cf265267d2a93408d49a144a4d022526793a833a9d41a04aa0d024506851a83408d41a144a0d0264e6852a73409539a1489cd1234e6892a63469131a24898d1a44a631ea0b7a829ea097a821ea077a819ea057a811ea037a84de21278845e2107883de20e78835e20c78861da1776859da1576851da1c7486dd21a74865d21f72879ca1d72885c22070889ba216e881ba236c889b2216c899aa256a891aa2768899a225688a19a27668a99229648a1922b628a98a29628a18a2b608a98229608b97a2d5e8b17a0670c15c30470c0dc30270c05c30070c2dbb0a6ec25bb086ec1dbb066ec45b3106cc3db30e6cc35b3166ac55ab146ac4dab1968c61a31768c699b1c64c6d931f62c798b1d62c81831f60c7983225ec857b225cc8573245ac8d6b2658c95632756c995b2854c9d532654ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage143 (q : ℕ) (lo : 1316091766 ≤ q) (hi : q < 1320286070) :
    Reach weight (range 132) 7 q :=
  certificate 1316091766 4194304 567 input143 (by decide +kernel) (by decide +kernel) q lo hi

private def input144 : ℕ := 0x1b3ea5c8a04699c09136c5a88152b1a8903ec9989450bd809b4cb980a052a9809243108fa87e48143e2489de91162ec86b1764418ba234d1b11f62d8800a7a6082bd30211e9821af0c40a786209bb31449d98a22ecc4117663083b31839d98c1aecc01b74618cba30865d18132e8c49874630b3a31c49d1813ee4c39d7262cdb93146dc98736e4c69a72628d3931c65c98c32e4c99772644ab932071c19034e0ca1970648cb832265c19630e0ca9870650c3830885b98242dcc0a16e6010b730e81b98640dcc2a06e60d03730481b98e3edcc71e6e634f3732275b99436dccb1a6e654d3732e65b99532dcc1226c60513630e85b18542d8c4a06c6210363227db1903ed8c79f6c638fb632479b18f3cd8c99d6c658db632a6db19734d8cc196c60533530a95a9844ad4c4246a60d2353148da98946d4c4236a61d1b531889a98b44d4c7a16a63d03533275a99a38d4cc9c6a61533430099a1874ad0c3256862523430e91a18a46d0c4a36863913431a89a19242d0c8a16863d0b432481a19b38d0cd1c686093b33029d99894cccc3a66661533331895998b4accc525666252b331a91998c48ccc5246663d1b331a8d999542ccc9a16665d03332c81999a3ecccc9f6666cf333347999993cccce1d6666ceb3300a5918450c8c128646253b230c9d918e4cc8c6a6646313323169991904ac8c7a5646352b232291918f48c8c724646352323268d919644c8caa26464d13233085919642c8cca06466103233a7d919c3ec8cd9f64670f3233679918354c4c12a6260153130aa5898352c4c0a9626014b1312a1898850c4c328626114313189d898b4ec4c527626213b131e99898e4cc4c6a6626492b132095898f4ac4c8a46264123132c8d899546c4ca236264d1b132c89899544c4ca22626650b133085899a40c4cca062674fb133a79898056c0c2aa60611530306a9818254c0c0aa6060153030ca5818452c0c129606054b0314a1818950c0c4286061d43030ca1818c4ec0c5a7606293b03129d81914cc0c8266063933031a9981934ac0c925606452b032891819148c0cba3606551b03288d819844c0cd21606650b033085819b40c0cd206066503033a7d81805abcc22c5e60962f312ad798856bcc3ab5e6195af308ad798c54bcc5aa5e62952f312a9798c52bcc5295e64142f31ea1798e50bcc6a85e6493af3229d79904ebcc7a75e65d32f32c9979954cbcca265e65d2af32c95799848bccba45e6691af3328d799846bccda25e66912f33289799d42bcce215e67502f316b5718a5ab8c4ad5c6216ae30eb571865ab8c62c5c62d62e314b1718f56b8c72b5c6355ae318ad719254b8c8aa5c64152e31ea9719352b8c9295c65942e32aa1719450b8c9a85c65d3ae32c9d719a4cb8cca65c6712ae33695719a4ab8ce245c66d22e33a8d719c46b8cf225c67d0ae31cb1698d58b4c62c5a62d62d314b1699056b4c7ab5a6395ad31aad699354b4c92a5a64552d326a5699252b4c8a95a65d42d32ca1699550b4ca285a6613ad32e9d699a4cb4cca65a6712ad33695699b48b4cea35a67d12d33c89699356b0c92b586455ac320ad618f56b0caaa5865152c326a9619752b0cb29586554ac328a5619352b0cc285865d42c32ca161994eb0cc275867132c33699619d4ab0ce255867522c33e8d619e46b0cfa25867912c34085619754accb2a5665552b330a5599752accb295666942b332a1599850accda7566693ab3329d599d4cacce265667d2ab33c95599f48accf245667d1ab34085599a52a8cca9546614aa336a1519a50a8cea7546713aa3369d519f4ca8cf265467d2aa33c9551a046a8d0a25468112a338a1499b50a4cd28526753a93389d499f4ca4cf26526811a93428949a044a4cfa7506793a83409541a048a0d0a3506813273429539a04a9cd0a44e6891a73469531a24a98d1a44c6892263469129867c831ea0b7a829ea097a821ea077a819ea057a811ea1378849e21178841e20f78839e20d78865da187685dda1676855da1476875d21c7486dd21a74865d21f72879ca2170881c2226e885ba206e88db2226c899aa256a891aa2768899a2286689d9a2a648a59228648ad8a2a628a58a2b608a98229608b97a2d5e8b17a0072c19c30570c11c30370c09c30170c01c30c6ec2dbb0a6ec25bb086ec1dbb116cc41b30f6cc39b3166ac55ab146ac4dab1968c61a31768c6d9b1a66c71931f62c798b1d62c81831f60c7983225ec857b235cc8973255ac916b235ac99632558ca15b2756c995b2854c9d532654ce9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage144 (q : ℕ) (lo : 1320286070 ≤ q) (hi : q < 1324480374) :
    Reach weight (range 132) 7 q :=
  certificate 1320286070 4194304 552 input144 (by decide +kernel) (by decide +kernel) q lo hi

private def input145 : ℕ := 0x428d9b88746c1b09530cda09f44b190a044ad909948b9888d54bd80954ebd80a24ea98090510890a4804356bf232c5c91f68d492b1684a17b320229e9810af4c090786107bc30039e1841af0c30c7861463c30a5dd9812eecc11576604abb31641d98038e8c01b7462cb3a31459d19026e8c8927463c93a3027dc9853ae4c51c72630db93166dc98d34e4c89872650ab930081c1893ce0c61d70658c3832861c18442dcc1216e62503730881b99238dccb9a6e654d3732e65b98344d8c1226c60513631085b18742d8c89f6c640fb631e7db1923cd8c79e6c658e3632871b1844cd4c1256a62523531091a98548d4c5a36a6211b530e8da98b44d4c8a16a63d0b532281a99040d4cc1f6a61533430699a1814cd0c4a5686192b430895a18748d0c5a36863513432685a19242d0c8a1686410b431e85a19240d0cc1f68664f343089d99834eccc127666053b33149999884cccc3266662d2b331495998d48ccc6246662d2333208d998e46ccc8a26663d13332c85999342cccba066668fb33327d999b3cccce1d66601532302a5918052c8c4a7646213b230e9d91864ec8c2a76463933231699918f4ac8c7256464923232291918f48c8c8a36465913232889919344c8cc216465d0b233281919d3ec8ce1f64670f32306a9898154c4c2a9626114b1306a5898152c4c4a86262143130ca1898550c4c4a76264133131c9989934ac4c9256264d23132291899546c4ca236264d1b132a89899a42c4cca1626610b133481899940c4ce9f626015b030ca9818354c0c12a60605530300a9818752c0c329606154b0308a5818b50c0c52860625430310a1818750c0c6a7606313b03169d818a4ec0c9266064533031e9981944ac0c9256065123032691819248c0cb23606551b03288d819844c0cd21606650b033881819e3ec0c02e5e6096af302b579805abcc2ac5e60d62f304b1798158bcc02c5e6255af310ad798756bcc32b5e6155af318a9798b54bcc52a5e6394af31aa5798c52bcc5a95e6294af320a1798f50bcc7285e63542f3269d79924ebcc8a75e6413af31e9d79974cbccb265e65532f3289979984abccba55e66122f3348d799946bccc235e67112f33689799a44bcce215e67902f316b5718a5ab8c4ad5c6216ae30eb5718c58b8c5ac5c62962e320ad718f56b8c72b5c6355ae326a9719254b8c8aa5c64152e31ea9719352b8c9295c6454ae32ea1719650b8caa85c65142e32e9d71964eb8cd265c66532e33895719b4ab8ce245c66d22e33a8d719f44b8cf225c63962d31ab1698c58b4c5ac5a6455ad320ad698f56b4c72b5a6355ad326a9699254b4c8aa5a6554ad328a5699352b4c9295a65d42d32ca1699550b4ca285a6613ad33699699a4cb4cca65a6752ad33895699b4ab4cea45a67122d33691699d46b4cfa25a67912d326ad619256b0c8ab586415ac31ead619654b0caaa5865152c326a9619752b0cb29586554ac328a5619850b0cba8586693ac3329d61984eb0ce265866d32c33a95619c4ab0cea45867d1ac33c8d619f44b0d0215865d52b32ca9599554accc295665d4ab334a1599950accc28566713ab3369d599a4eaccea65667d2ab33c95599f48accf245668112b334a5519952a8cc295467142a336a1519a50a8cea7546713aa33e99519e4ca8cfa55468512a34089519c50a4cda8526753a93389d499f4ca4cf26526851a93408d49a144a4cfa7506793a83409541a148a0d024506851a83409939a14a9cd0a44e6891a73469531a24a98d1a44c6892263469129877c819f2057c811f2037c809f2017c801f20c7a82dea0a7a825ea087a81dea067a815ea1378849e21178841e20f78839e20d78865da187685dda1676855da1d74871d21b74869d2197487dca1e72885c22070889ba216e891b2236c889b2276a899aa256a89da226688a19a27668a99229648a1922b628a98a29628ad822a608a5822e5e8b57a2c5e8f9403960ce182b8608e181b8604e180b8618dd85b7614dd84b7610dd83b7622d9883661ed9873662cd58ab5628d58cb4630d18db3634cd8eb2638c98fb163cc58eb1640c18fb063cc1912f642bd91ae644b992ad648b591ad64cb192ac650ad93ab64cad942a64ea9932a676ee9dcbb87
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage145 (q : ℕ) (lo : 1324480374 ≤ q) (hi : q < 1328674678) :
    Reach weight (range 132) 7 q :=
  certificate 1324480374 4194304 518 input145 (by decide +kernel) (by decide +kernel) q lo hi

private def input146 : ℕ := 0x924c9c89140c1b0844ac5a08b4ac1988752bd989c46b1988254b5908154b5909b4ab1909750ad909152b9889052b588a154ad608b3118889b8a47d0422428a091e4d0087ae7c43993b24ca5d9285ed080047c6005bd30219e98020f0c08f78608abb3124dd98c22ecc3997460ccba31261d18c2ce8c7937460cfb93027dc9803ee4c09e7261ceb931671c98c36e4c79972644c3932061c9942ee4ca1572628f3831e75c18f38e0c91b70654c3832861c18044dcc1a16e6050b730e81b98e3edcc69f6e640f3731a79b9933adcc91d6e654e3732c6db99536dcca1b6e64cdb733065b98444d8c0a26c6290b63227db1903ed8c79f6c64cf3632479b1913cd8c79e6c65ce3632871b19736d8cc1a6c660cb630499a9814cd4c2a56a62123530e91a98648d4c2a46a62d1b53148da98946d4c4236a62d13532085a98f42d4c9206a6450353307da9973ed4cc9d6a61533430899a1894ad0c4256861d2b431491a18848d0c3a46862d1b431e89a18c44d0c921686450b432085a19340d0cc1f68664f3433475a19b38d0c0286660d3b33049d99814eccc027666293333129999874cccc725666292b331c91998d48ccc5a4666351b332289999044ccc7a2666590b33367d999a3ecccc9f6666cf3333479999c3accc02a646094b2300a5918550c8c128646293b23129d91874ec8c3276463933231a99918c4cc8c7256464923232291919048c8c7a4646511b23268d919644c8caa26465113233085919a40c8ce9f64674f3233879918056c4c2aa6260d531302a9898652c4c2a9626114b1312a1898850c4c3a8626313b13169d898a4ec4c8266263d33131c9989934ac4c9256265123132691899148c4cba3626591b132a8d899446c4cba26265913133485899942c4cc216266d03133481899940c4ce9f626095b0302ad818056c0c2aa60611530306a9818254c0c0aa606214b030ea5818652c0c2296060d4b0316a1818850c0c3a8606353b03189d818b4ec0c9266064133031e9981934ac0c9256065523032891819348c0cba3606591b032a8d819446c0cc22606710303368181805cbcc1ad5e6096af302b579805abcc32c5e61562f306b1798258bcc0ac5e6295af312ad798856bcc3ab5e6155af318a9798b54bcc52a5e6394af31aa5798c52bcc5a95e64542f320a1798f50bcc7285e63542f3269d79914ebcc8275e65d32f32c9979954cbcca265e65d2af33291799848bccd235e6651af33889799b44bccd225e67d02f33c81798c5ab8c5ad5c6296ae312b571885ab8c72c5c63562e318b1718b58b8c52c5c6455ae320ad718f56b8c72b5c6355ae326a9719254b8c8aa5c64152e328a5719352b8c9295c6454ae32ea1719650b8caa85c65142e3309d71974eb8cda65c66932e33299719c4ab8cda55c67522e33891719b48b8cea35c67d12e33c89718e58b4c6ac5a63162d324ad699156b4c82b5a63d5ad328a9699354b4c92a5a64552d32ca5699552b4c9a95a65d42d32ca1699550b4cc275a66d32d33a95699c4ab4cda55a67522d33891699e46b4cfa25a67912d326ad619256b0c8ab5865d52c32ca9619554b0ca2a5864d52c32ea5619652b0caa9586514ac330a1619750b0cd27586653ac3309d619d4cb0ce265866d32c33a95619e48b0cea45867d1ac33c8d619f44b0d0215866152b32ea9599852accd285666542b3389d599a4eaccea65667d2ab33c95599f48accf245668112b334a5519952a8ce285466d42a33a9d519c4ea8cfa65467932a3408d51a144a8d02254675429338a1499b50a4cea75267d32933c9949a048a4d0a3526811a934289499f4ea0cf27506852a83409541a148a0d024506851a83429939a04c9cd0a54e6852273448d39a34a98d1254c68d226310f903be40cf902be408f901be404f900be400f9073d41af5063d416f5053d412f5043d40ef5033d40af50a3c426f1093c422f1083c41ef1073c41af10d3b432ed0c3b42eed0b3b42aed0eba438e90dba434e90cba43ee50f39442e11038446dd1137442dd1236446d9113644ed5133544ed11334452cd143344ecd1532452c91432456c51531452c51630456c11530452c1172f45abd162f47ca09cb0172c01cb0770c19c30570c11c30370c09c30c6ec2dbb0a6ec25bb086ec1dbb116cc41b30f6cc39b3176ac59ab156ac51ab1968c61a31b66c699b1d64c71931f62c798b1d62c81831f60c8d7b225ec9173235cc8973255ac916b235ac99632558ca15b2756c995b2854c9d532654ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage146 (q : ℕ) (lo : 1328674678 ≤ q) (hi : q < 1332868982) :
    Reach weight (range 132) 7 q :=
  certificate 1328674678 4194304 550 input146 (by decide +kernel) (by decide +kernel) q lo hi

private def input147 : ℕ := 0x49d5ce4479768d8429b66d8491f62d050a750d0502750cc4ba162c84f2284439541224b5f9115afc8d2a7e45563e21ad5c92656e490b17049173820625e98026f0c18f7861c6bc30c35e18130ecc3157663093b31249d98d1eecc11b74604dba30269d18932e8c3197463c93a30679c9863ae4c61c72628db932065c98f32e4c6997263cc3932855c98340e0c02070630f3832075c18f3ae0c69d70648e3832071c19434e0c99a70650c3830089b98442dcc4a06e62103730e81b99638dcc99c6e658d3732e65b98644d8c2a26c61113630689b18144d8c0226c64cfb63247db1903ed8c79f6c64cf3632a75b19638d8ca9c6c660db632e6db19934d8c2a66a6212b530c95a9854ad4c2256a62523531091a98946d4c6a26a6490b532481a9983ed4cc9d6a61933431495a1894ad0c424686351b431e89a18e44d0c8a16865503432881a1993ed0cc1f68664f3433675a19a3ad0cd9c686193b330a9d99844eccc1a7666093b33029d99804eccc6266662d33331c95998b4accc6a46663d1b332689999244ccc8a2666590b332e81999b3ecccd1f6666cf33308a5918352c8c129646014b230aa1918350c8c527646213b230e9d91864ec8c7a6646393323189991924ac8c8256464d23232491919148c8c7a4646511b23268d919744c8cb226465513232889919940c8ce9f64670fb2300ad898554c4c1aa62605531300a9898652c4c129626054b1314a1898850c4c328626353b13189d898b4ec4c527626493313229989904cc4c7a6626492b132295899448c4c9a46265d1b132c8d899546c4ca236266113133485899c40c4cd20626095b0302ad818056c0c42a6061d53030aa9818454c0c1aa60609530302a9818852c0c329606154b0318a1818a50c0c4a8606214303189d81934cc0c926606453303209981944ac0c9a56065523032891819746c0caa36066113033685819a42c0cca16066d03033c7d81815cbcc02e5e6116af306b579825abcc0ad5e6016af30eb1798658bcc2ac5e61162f306b1798258bcc0ac5e62d5af314ad798956bcc42b5e61d5af30cad798e54bcc6aa5e63152f316a9798a54bcc7295e6314af324a1799150bcc8285e63d42f31ca179934ebcc9275e6453af32e9979964cbccaa65e66522f33091799a46bccca35e66d12f33e81799e40bcc62d5c62d6ae314b571895ab8c72c5c63562e316b1719156b8c82b5c63d5ae31cad718d56b8c9aa5c64952e328a5719352b8c9295c65d42e328a1719b4cb8cd265c66532e33a95719c4ab8cda55c67522e33891719b48b8cea35c67d12e33c89718f58b4c6ac5a63162d324ad699156b4c82b5a63d5ad328a9699354b4c92a5a6594ad32aa5699452b4c9a95a65d42d32ca1699550b4cca75a6613ad33899699b4cb4cd265a6752ad33895699d48b4ce245a67d1ad33c8d699f44b4cf225a6810ad328ad619356b0c92b586455ac32ea9619654b0caaa5865152c32ea5619652b0caa95866142c3349d61994eb0cea65867132c33699619d4ab0cf245867d1ac34085619854accbaa566614ab334a1599950acce275666d3ab33c99599d4caccfa5566792ab33e91599e48acd022566694aa332a5519c50a8cda8546753aa33e99519e4ca8d0a3546811aa34289519d50a4ce285266d42933a9d499f4ca4cf26526812a93409149a146a4d0235268512933e9d419e4ea0d026506852a83409541a148a0d024506851a83429939a04c9cd0a54e6892273448d39a34a98d1254c68d226312f9043e40ef9033e40af9023e406f9013e402f9003e41cf506bd418f505bd414f504bd410f503bd40cf50a3c426f1093c422f1083c41ef1073c434ed0cbb430ed0bbb42ced0eba438e90dba434e90fb943ce510b8440e111b7444dd10b744ad91236446d9113644ed5133544ed11334452cd143344ecd15b2454c914b2450c915b1454c514b1458c115b0454c1172f45abd162f47ca09cb0172c01cb0870c1dc30670c15c30470c0dc30d6ec31bb0b6ec29bb096ec49b3116cc41b30f6cc5dab166ac55ab1968c61a31b66c699b1d64c71931f62c798b2060c7d83235ec897b245cc8d73225cc956b245ac9d632658c95632856c9d5b2656ca1532754ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage147 (q : ℕ) (lo : 1332868982 ≤ q) (hi : q < 1337063286) :
    Reach weight (range 132) 7 q :=
  certificate 1332868982 4194304 517 input147 (by decide +kernel) (by decide +kernel) q lo hi

private def input148 : ℕ := 0x1e4583b118855ba11295638104a96b3124a57311249a190d60f88f2c784917b8254ada90114f4c1907860083c3043de18718f0c39776624b3b31255d98a28ecc4147663093b31845d98d1cecc29b74624c3a31c5dd18c2ee8c71674638a3a30279c9803ce4c51d72630e3931a6dc98c36e4c81a7263cd3932065c98f32e4c6997263cc3932a5dc98042e0c22070630fb83147dc18d3ae0c81c7060513730e85b98442dcc4a06e62103730e81b9913cdcc71e6e64ceb732a71b99338dcc3226c61513630489b18942d8c3a16c64cfb632679b1963ad8cc1c6c658e363306db19736d8cc9a6c6252b530a95a98a48d4c4a46a62123530e91a98648d4c5a36a6291b531a89a98c44d4c9206a660fb533675a9864cd0c2a66862d2b431495a1894ad0c4256862d23431291a18e46d0c6a3686311b432685a19242d0c8a16865903432a81a19440d0cd1f68664fb43307da19c3ad0cd9d6860d433302a199854eccc227666093b331699998a4cccc4a6666392b331a95999246ccc8a3666411b331e8d999344ccc8a26665d0b332c85999740ccce1f66670f3333679998354c8c12a64605532308a5918352c8c129646054b2300a5918750c8c2286462d3b23149d91894ec8c726646492b232491919346c8cba26465913232a89919444c8ce9f646095b1300ad898654c4c2aa62611531306a9898254c4c0aa6261d4b130ca5898552c4c12962629431312a1898850c4c3a8626393b131a9d898c4ec4c5a7626293b13249989914cc4ca256264d2b132495899548c4ca246264d23132c8d899546c4ca236266113132e89899942c4ce206266903133c7d898456c0c1ab606095b0300ad818854c0c3aa6061953030aa9818454c0c4a9606194b030aa5818c50c0c5286062543031c9d818d4ec0c6276064d3303249981904cc0caa5606512b032695819648c0caa46065123032e8d819646c0caa36066113033685819a42c0cca16067103033681819e3ec0c1ae5e60972f302b979805cbcc2ad5e6116af306b579825abcc0ad5e6016af310b1798758bcc32c5e61562f308b1798358bcc12c5e62d5af314ad798956bcc42b5e61d5af31ca9798d54bcc62a5e63d4af31aa5798c52bcc9285e64542f320a1798f50bcca275e64d3af3249d79914ebccba65e65532f3329579984abccd245e66522f33091799b46bccd235e6651af33889799e42bccea15e6316ae316b5718a5ab8c4ad5c63962e31ab1719256b8c8ab5c6415ae328a9719354b8c92a5c6554ae328a5719352b8cba85c65542e3329d719c4cb8cda65c66932e33a95719c4ab8cda55c67522e33891719e46b8cfa25c67912e320b1698f58b4c72c5a63562d326ad699256b4c8ab5a6415ad31ead699654b4caaa5a65152d326a9699752b4cb295a6554ad328a5699352b4cc285a65d42d32ca169994eb4cc275a67132d33699699d4ab4ce255a67522d33e8d699e46b4cfa25a67912d34085699456b0c9ab586495ac32ea9619654b0caaa5865152c32ea5619652b0caa95866542c330a1619a4eb0cca75867532c33899619e4ab0cea55867d22c33c91619f46b0cf23586810ac330a9599952accda85666942b332a1599d4eacce275666d3ab33e99599e4caccfa5566792ab33e9159a044accda9546694aa332a5519d50a8ce285466d42a33a9d519f4ca8cf265468122a3428d51a046a8d0a254675429338a1499e4ea4d025526812293428d49a046a4d0a25267d3a833c9d41a04ca0d0a5506812a83429141a246a0d0a64e6813273449539a14a9cd1244e6891a73469531a34898c4be410f903be40cf902be408f901be404f900be400f9073d41af5063d416f5053d412f5043d40ef50abc428f109bc424f108bc420f107bc434ed0cbb430ed0bbb43ae90e3a436e90d3a43ee50f39442e11038446dd1137442dd12b6448d911b6444d913b544cd5143444ed11334454cd14b3450cd13b3456c91532452c91631456c51531452c51630456c1172f45abd162f47ca0dcb0272c05cb0072c21c30770c19c30570c11c30d6ec31bb0b6ec29bb096ec49b3116cc41b30f6cc5dab166ac55ab1968c61a31b66c699b1d64c71932062c7d8b1e62c8183245ec8d7b225ec9173235cc8973255ac916b2758c99632856c9d5b2656ca1532754ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage148 (q : ℕ) (lo : 1337063286 ≤ q) (hi : q < 1341257590) :
    Reach weight (range 132) 7 q :=
  certificate 1337063286 4194304 526 input148 (by decide +kernel) (by decide +kernel) q lo hi

private def input149 : ℕ := 0x26695bb11a418ba1167183912e9d43812875737104a57b41328583311e918b2114a1732126a16b2140856b2134a15b2100a9831130997311428d7b01469962d10a862913351485ab824654c023cade91b5cec8d3074431b3923ad1b9010af8c2097a6084bd30225e98220f0c28f7861873c31035e1861af0c38c7861cabb3164dd98a26ecc7117663883b31a3dd98038e8c01b7461cd3a31465d18832e8c79574644a3a31e4dd1863ee4c29f72604f3931675c98a3ae4c61c72638db931e65c99030e4ca177262cfb831679c18a3ce0c79d7064ce3832471c19236e0ca1a7064cd3832a65c18344dcc1226e6110b731481b98840dcc3a06e644fb731c7db9933adcc91d6e658e3732e6db98446d8c1236c6051b63008db18544d8c2226c60d13631485b1933ed8c91f6c648f3632c75b19838d8c1a66a60933531495a9894ad4c4256a62123530e91a98d46d4c5236a63d13531a89a99242d4caa06a664fb53307da9993cd4cd9d6a668eb531299a1884cd0c326686312b431295a18c48d0c7236864513432089a18f44d0c7226864d0b432485a19640d0caa068668fb43327da1983ed0cc9e68611433306a1998250ccc0a8666014333109d99864eccc2a7666113b33069d998a4cccc7a5666392b331a95999048ccc7a46663523332889999344ccc9226665d0b332a85999840cccd9f66674f3333879999b3cccc1aa64609532302a9918054c8c2a9646114b2304a5918152c8c02964625432310a1918c4ec8c5a7646293b23129d918f4cc8c726646353323249591914ac8c7a56464923232291919744c8cb2264674fb2306ad898256c4c0ab626015b130ea9898654c4c2aa62611531306a9898254c4c4a96261d4b130ca5898950c4c428626353b13189d898b4ec4c9a66264133131e9989954ac4c9a5626492b132c91899548c4ca246265d1b132c8d899546c4cc226266d0b133485899942c4ce206266d03133c7d898556c0c22b6060d5b0304ad818156c0c02b6061d53030ca9818554c0c22a606294b0312a5818852c0c3a9606194b0318a1818b50c0c5286063d3b031c9d818d4ec0c9a66064933032e9581964ac0caa56064d2b032a91819448c0cc236065d1b033089819c42c0cda1606690b033a81819c40c0cda060678fb0308b979835cbcc12e5e60572f300b979855abcc22d5e60d6af304b579815abcc02d5e62162f30eb1798658bcc2ac5e61162f318ad798b56bcc52b5e6255af310ad798d54bcc62a5e6414af31ea5798e52bcc9a85e64942f320a1798f50bccaa75e6513af3269d79984cbccba65e65932f33295799a48bccca45e66122f3368d799a46bccea25e67112f33c85799e40bcc6ad5c6316ae316b5718f58b8c72c5c63562e318b1719256b8c8ab5c6415ae31ead719554b8ca2a5c64d52e324a9719652b8caa95c6514ae326a5719750b8cb285c65542e3329d71984eb8ce265c66d32e33499719d4ab8ce255c67522e33e8d719e46b8cfa25c67912e34085719058b4c7ac5a63962d31ab1699356b4c92b5a6455ad320ad699654b4caaa5a65152d326a9699752b4cb295a6554ad328a5699850b4cba85a6693ad3329d69984eb4ce265a66d32d33a95699d48b4cfa35a6791ad33e8969a042b4caab586515ac326ad619256b0cbaa5865952c32aa9619454b0cc295865d4ac32ca5619950b0cc285866d3ac3349d61994eb0cea65867132c33e95619e4ab0cfa45867922c33e8d619e46b0d0215866552b330a9599a52accca9566614ab336a1599a50accca8566753ab3389d599b4eaccfa65667932b33e95599e4aaccfa4566811ab3428959a044accda9546694aa332a5519d50a8ce285466d42a33c9d519d4ea8cfa6546812aa3409151a146a8d0235468512a33aa1499c50a4cfa7526793a93409549a048a4d0a3526793a83409941a14aa0d025506852283448d41a14c9cd1254e6892273448d39a44a98d1a54c68d226314f904be410f903be40cf902be408f901be404f900be400f907bd41cf506bd418f505bd414f504bd410f50b3c42af10a3c426f1093c422f1083c41ef10d3b432ed0c3b43ae90e3a436e9103943ee50f39444e110b8440e111b7444dd12b6448d911b6444d913b544cd5143444ed11533452cd143344ecd15b2454c914b2458c515b1454c516b0458c115b045cbd16af47ca0dcb0272c05cb0072c21c30770c19c30570c11c30d6ec31bb0b6ec29bb096ec49b3116cc41b3176ac59ab156ac65a31868c6d9b1a66c79931d64c71932062c7d8b1e62c8183245ec8d7b225ec9173235cc956b2858c9d632658ca15b2756ca1532754ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage149 (q : ℕ) (lo : 1341257590 ≤ q) (hi : q < 1345451894) :
    Reach weight (range 132) 7 q :=
  certificate 1341257590 4194304 560 input149 (by decide +kernel) (by decide +kernel) q lo hi

private def input150 : ℕ := 0x52cbdd89e4291d8932cc1c88050b1b8973eb9a89b52ad888858b980a54cad78a154ad6096411085307e42d83e228d1c91c68e093af6c40043e3001df18208f8c08c7a60063d30829e98512f4c2097a61043d30645e18720f0c40f786285bc3105dd9862eecc5947662c9bb31849d98e20ecc68f76600eba30871d18138e8c31b74614dba3046dd18136e8c69774640aba31e55d19124e8c41e72614f3931671c98a38e4c8197263ccb930885c18042e0c61f7062cfb831879c1923ae0c89d7065cd3832a69c19632e0ca19706011b730889b98344dcc4a16e6210b730e85b98642dcc6206e62503731081b9923cdcc81e6e654eb732c6db99536dccc1a6e6111b63048db18146d8c0236c61d13630689b18e40d8c99f6c644fb632879b1933cd8cb9d6c664d3630c99a9844cd4c4a56a62d23531291a98848d4c6a36a62d1b532089a98f44d4cb206a6510353327da99a3cd4cc1e6a670eb53069da1824ed0c0a76862533430e99a1864cd0c5a5686292b431295a18c48d0c5a46863d1b431a8da19144d0c7a2686490b432c81a1993ed0cd1e68670eb4300a5998550ccc2286660d433304a1998050ccc4a7666213b330e9d99864eccc2a76663133332095998f4accc7256664523331c91998d48ccc9a3666491b33228d999046ccc7a36665113332689999742cccb2166670fb33367d999d3cccce1e6660d532302a9918652c8c2a9646114b2306a5918252c8c0a9646014b2312a1918850c8c3a8646154323149d91914cc8c8266463d33231c99918d4cc8c9a5646492b232095919348c8c8a46465913232a89919a42c8cc216466d03233a7d918456c4c1ab626095b1300ad898854c4c3aa6261953130aa9898354c4c4a96261d4b130ca5898552c4c6286262d431314a1898950c4c6a7626313b13269989924cc4c826626592b132a9589934ac4cba46265923132a91899448c4c9a46265d1b132c8d899546c4cca26266113133685899a42c4cca16267103133681899e3ec4c02c606155b0306ad818256c0c0ab606015b0312a9818854c0c3aa6061953030aa9818a52c0c4a9606214b030ea5818652c0c628606294303209d818f4ec0c727606353b03289981924cc0c8a66065d2b032c9581954ac0ca256065d23032c91819548c0ca24606611b032e8d819a44c0cca26066113033885819b42c0cd216067503033881819b40c0cf1f6061572f308b979835cbcc12e5e60572f30cb579855abcc22d5e60d6af304b579815abcc02d5e62562f310b1798758bcc32c5e61562f318ad798b56bcc52b5e6255af31ea9798e54bcc6aa5e63152f31ea5798e52bcc6a95e64d42f324a1799150bcc8285e6593af32a9d79944ebcc9a75e65d32f3349579994abccc255e66922f33291799c46bccda35e6691af33a89799c44bccfa15e6790af33e81799e40bcc72d5c6356ae318b5718b5ab8c7ac5c63962e31ab1719356b8c92b5c6455ae320ad719654b8caaa5c65152e326a9719752b8cb295c6554ae328a5719850b8cba85c65942e3329d71984eb8ce265c66d32e33a95719c4ab8cea45c67d1ae33c8d719f44b8cf225c6810ae322b1699058b4c7ac5a63962d31ab1699356b4c92b5a6455ad32ea9699654b4caaa5a65152d32ea5699652b4caa95a6514ad330a1699a4eb4cca75a67532d33899699b4cb4cea55a67922d33a91699f46b4cf235a6810ad32cad619556b0ca2b5864d5ac32ea9619654b0caaa586614ac32ea5619a50b0cca85866142c3369d619a4eb0cea65867d2ac33c95619f48b0cf245867d1ac34089619954accc2a566694ab332a5599852acce285666d42b334a1599d4eaccda75667d32b33c99599f4aacd0235668512b34089599c52a8cda9546694aa33aa1519c50a8cf27546753aa3409551a048a8d0a3546811aa33aa1499c50a4cfa7526793a93409549a148a4d024526851a933e9d41a04ca0d0a5506852283448d41a14c9cd1254e6892273489531a34a98c5be414f904be410f903be40cf902be408f901be404f900be400f9083d41ef5073d41af5063d416f5053d412f50bbc42cf10abc428f109bc424f108bc420f107bc436ed0d3b432ed0c3b43ae90e3a436e9103943ee50f39444e110b8440e11237446dd113744ad91236446d9143544ed51335450d113b4454cd14b3450cd15b2454c914b2458c515b145ac11630456c1172f45abd1f28472c0dcb0272c05cb0072c29c30970c21c30770c19c30570c39bb0d6ec31bb0b6ec29bb136cc49b3116cc5dab166ac55ab1968c61a31b66c79931d64c818b1f62c798b2160c8183245ec8d7b225ec9173235cc996b255aca1632758c99632856c9d5b2854ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage150 (q : ℕ) (lo : 1345451894 ≤ q) (hi : q < 1349646198) :
    Reach weight (range 132) 7 q :=
  certificate 1345451894 4194304 569 input150 (by decide +kernel) (by decide +kernel) q lo hi

private def input151 : ℕ := 0x14c356e23942a6e250f316a2491316823d330682710af6825922e682251b26627512d662612af6427d02f6425d3306228522f6028522e6029532c5a228648218a2191451088ea38444d93a226ddc12262e095ae644a983120c29e98414f4c3897a6184bd3044de18024f0c40f7862073c31235e18230ecc41676618b3b31255d98d26ecc613766348bb30a6dd18236e8c59974640bba32259d18e2ce8c31f72638e3931871c98b38e4c71b7263ccb932661c9942ee4c2217061903830881c18e3ee0c69e70630f3832275c18f3ae0c99b7065cd3832869c19532e0ca197065cc383008db98a42dcc3a16e62903731281b9923edcc91e6e644f3732c75b9953adccc1b6e6091b630a89b18c42d8ca1f6c64cf3633071b19936d8cc9a6c6093b53009da9894cd4c5a56a6292b531295a9884ad4c6246a62923531c8da98c46d4c8226a63d13531c89a99740d4cb206a6550353327da99a3cd4ce1d6a60d3b43029da1884cd0c3a66861933430a99a18b4ad0c5256863523431891a18a48d0c823686391b431a8da19244d0c8a26864113431e89a19642d0caa16864d0b432c81a19540d0cd1f68664fb433279a18450ccc1a86660143330c9d99854eccc7266663533331699998f4accc7256664123331e91999246ccc8a36665913332689999842cccca06666103333a7d999c3ecccd9f66674f33300ad918554c8c22a6460d532304a9918154c8c02a6461d4b230ca5918552c8c2296460d4b2304a5918152c8c5286462543230ea1918c4ec8c5a7646293b23249991914cc8c7a66463933232495919348c8caa3646511b233089919744c8cd2164678fb2308ad898356c4c12b626055b1300ad898754c4c32a62615531314a5898952c4c4296261d4b130aa5898c50c4c528626254313209d898d4ec4c6276264d3313249989914cc4cb25626552b132e91899548c4ca24626611b132e8d899646c4cca26266113133885899b42c4cd216267503133881899b40c4cf1f62609630302b1818058c0c32b606155b0308ad818356c0c12b606015b0314a9818854c0c3aa6062d4b0314a5818952c0c3a960639430316a181914ec0c8276063d3b031a9d81944cc0c9a66064933032e9581964ac0caa5606512b032e91819648c0caa4606611b033489819944c0cc22606710b033685819c40c0c32e5e61572f308b979835cbcc12e5e60572f300b979875abcc32d5e6156af308b579835abcc12d5e6056af314b1798958bcc42c5e61d62f30cb1798558bcc62b5e62d5af314ad799054bcc7aa5e63952f31aa9799152bcc8295e63d4af31ca5799350bcc9285e64542f32e9d79954ebcca275e64d3af3349579994abccc255e66922f33291799c46bccda35e67512f33889799f42bccf215e67d02f33c81798e5ab8c6ad5c6316ae320b1718f58b8c72c5c63562e326ad719256b8c8ab5c6415ae32ea9719654b8caaa5c65152e32ea5719652b8caa95c6514ae330a1719750b8cd275c6613ae33899719b4cb8cea55c67522e33e8d719e46b8cfa25c6810ae324b1699158b4c7ac5a6515ad326ad699256b4c8ab5a65952d32aa9699454b4cba95a6594ad32aa5699850b4cd275a6653ad33a99699c4cb4cda65a6752ad33e91699e48b4cfa35a6791ad34085699756b0cb2b586555ac328ad619854b0cbaa5865952c330a5619752b0cd285866542c330a1619c4eb0cda7586693ac33a99619f4ab0cf255867d22c33c9161a044b0cd2a5666552b330a9599a52accca95667142b336a1599a50accea7566713ab33e99599e4cacd0235668512b338a5519b52a8cd295467542a33e9d519e4ea8d0255468522a3409151a146a8cea85267d3a933c9d49a14aa4d025526852293409149a146a4d0a6506813283429541a248a0d0a4506891a83429939a24a9cd1a44e6892273489531a34a98c5be414f904be410f903be40cf902be408f901be404f900be420f507bd41cf506bd418f505bd414f50bbc42cf10abc428f109bc424f108bc436ed0d3b432ed0c3b43ce90eba438e90dba440e50fb9444e110b8440e11237446dd113744cd912b6448d911b6450d513b5450d113b4454cd14b3450cd15b2454c914b245ac51631456c5173045ac11630456c1172f45abd1f28074c15cb0472c0dcb0272c05cb0072c29c30970c21c30770c19c30f6ec39bb0d6ec31bb0b6ec4db3126cc5dab166ac65a31868c719b1b66c7d931e64c75932062c7d8b2160c8183245ec8d7b255cc9173235cc996b255aca1632758c99632856c9d5b2854ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage151 (q : ℕ) (lo : 1349646198 ≤ q) (hi : q < 1353840502) :
    Reach weight (range 132) 7 q :=
  certificate 1349646198 4194304 551 input151 (by decide +kernel) (by decide +kernel) q lo hi

private def input152 : ℕ := 0xb9d5adc489c64d84b1f60d8462362d04c2758d050a256d047285ecc47a85ccc4c2954cc452562c84aab58c051a656c0461a8c44cb4621ca219114f0c832a8443d83e226bdf10f64ec8db0764ad6b3256b9910308f8c08c7a60c5bd30e29e98326f0c3117861883c3123de1881af0c38d78610c3b3105dd9872eecc614766408bb30675d18138e8c41b74628d3a31c61d18a30e8c69774638b3a30a7dc98a3ae4c61c72638db931a6dc99134e4c81a7264ccb932265c99330e4ca17726090b830085c18840e0c3207060d03831c7dc18c3ee0ca9b70658cb83028db98046dcc1a26e60113731485b98942dcc4216e61d0b732479b9903cdccb1d6e658e3732a71b99736dccc9a6e660d3733065b98348d8c2a36c60d1b63028db18d40d8c6206c654fb63287db1933ed8c91f6c660eb632e75b19838d8cc9b6c664d363049da9814ed4c6256a6292b531295a98c48d4c5a46a62923531291a98f46d4c7236a6351b53188da99242d4cba06a65903533479a98050d0c2276862933431299a1884cd0c3a66861933431895a18b4ad0c5256863123432489a19144d0c7a2686590b432c81a19540d0cd1f68664fb433679a1993cd0ce1d686094b3300a5998550ccc2286660d433304a1998150ccc527666213b330e9d998d4cccc5a6666452b332095998f4accc725666352b332491999148ccc7a46664d1b33248d999146cccb226665513332889999940ccce9f66670fb33367d999d3cccce1e666055b2300ad918654c8c2aa64609532302a9918054c8c3a9646194b230aa5918452c8c1a96462d432314a1918950c8c428646393b231a9d918c4ec8c5a7646293b23249991904cc8c9256465523232891919348c8caa3646511b233089919a42c8ce206466d03233481919e3ec8c02c626155b1308ad898356c4c12b626055b1300ad898854c4c3aa6261953130aa9898a52c4c4a9626214b130ea5898652c4c6a8626294313209d898f4ec4c727626513313269989924cc4cba5626592b132a95899748c4cb246265523132891899746c4cd226266113133a81899b40c4cf1f6260d630304b1818158c0c02c6061d5b030cad818456c0c1ab606095b0302ad818b54c0c52a60625530310a9818754c0c6296062d4b0314a5818952c0c429606394303229d81904ec0c7a7606393b032a9981944cc0c9a66065d2b032c9581954ac0ca256065d23032a91819846c0cd226066513033a85819c42c0cda1606750303388181865cbcc2ae5e61172f304b979815cbcc42d5e61d6af30ab579845abcc1ad5e62962f312b1798858bcc3ac5e61962f31aad798c56bcc5ab5e6295af320a9798f54bcc72a5e63552f322a5799052bcc7295e65142f326a1799250bcc8a85e65d3af32c9d79954ebcca275e66532f33099799a4abccca55e66d22f33491799948bcce235e66d1af33a89799e42bccfa05e6396ae31ab5719158b8c82c5c63d62e31cb1718d58b8c9ab5c6495ae322ad719754b8cb2a5c65552e328a9719752b8cb295c6554ae328a5719850b8cd275c6653ae33a99719c4cb8cda65c6752ae33c91719d48b8cfa35c6791ae34085719258b4c8ac5a64162d31eb1699456b4c9ab5a6495ad32ea9699654b4caaa5a65152d32ea5699652b4caa95a66542d330a1699b4eb4cd275a6653ad33a99699c4cb4cf255a67d22d33c91699f46b4cf235a6810ad32ead619656b0caab586515ac330a9619754b0cc295866942c332a1619c4eb0cda75867932c33a99619f4ab0cf255867d22c33c9161a044b0cd2a5666552b330a9599a52accca95667142b336a1599d4eacce275667d32b33c9959a146acd0235668512b338a5519b52a8cea85467d3aa33c9d51a04aa8d0a45468122a3428d519d50a4cfa7526793a93409949a14aa4d025526852293409149a246a4d0a3526853283409941a14aa0d124506891a83449939a14c9cd1a54e6892a73469139a2489cd2254c631f20b7c829f2097c821f2077c819f2057c811f2037c809f2117a841ea0f7a839ea0d7a831ea0b7a829ea1778859e21578851e21378849e21178871da1b76869da1976861da1f74879d21d74871d21b74881ca2270885c2256e891ba236e889ba266c895b2246c88db2286a89daa286889da22a668a59a28668b1922b648a99229648b58a2c628ad8a2e608b5822c608ad822e5e8b57a0174c01d30572c11cb0372c09cb0172c01cb0b70c29c30970c21c30770c19c3106ec3dbb0e6ec35bb0c6ec2dbb146cc4db3126cc5dab166ac65a31c66c6d9b1f64c79931d64c818b1f62c8583245ec8d7b255cc9173235cc996b255aca1632758c99632856ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage152 (q : ℕ) (lo : 1353840502 ≤ q) (hi : q < 1358034806) :
    Reach weight (range 132) 7 q :=
  certificate 1353840502 4194304 564 input152 (by decide +kernel) (by decide +kernel) q lo hi

private def input153 : ℕ := 0x330cdc88046c5b8a24899b89550a9b09434d1a88a42cda8874ac9a0984ac1888a56b988a148b1889741108f1f864516bf232b5e90c66f089b27647973b248add90a70e48d32724a18b22081df1810cf8c1057c6086bd30c49e18422f0c1917862c73c30865d98332ecc21876604c3b31659d98e26ecc69376614dba31669d18934e8c49974638c3a31a61d18e2ee8c91674644b3a32055d18f28e8c02072628f3930c79c98d3ae4c61d7262ceb931475c98c38e4c81b72644d3932665c98442e0c02170630fb831c79c18246dcc0a36e61113731085b9933edcc79f6e64cf3732479b9943adccb9c6e664d3733069b9814ad8c0256c60d23630e8db18646d8c0a36c61913630a89b18a42d8c7a06c658fb632a7db1943ed8ca9e6c660eb633271b1844ed4c1276a6053b53009da98d48d4c8236a63d1b531a8da99244d4c8a26a63d13532c85a99442d4ca206a66cf3533479a99c3ad4c028686193b430a9da1844ed0c127686053b431699a1894cd0c426686312b431695a18d48d0c624686391b432489a19144d0c8226865d0b432c85a19740d0cb206866cfb43327da19c3cd0cd9e6860d4b3304a5998152ccc02966611433306a1998a4eccc4a7666213b330c9d998e4cccc6a66663133332495998f4accc9246664523332091998f48ccca236665d13332c89999544ccce1f66674f3333879998356c8c12b646015b230ca9918554c8c12a6460553230ea5918652c8c2a9646114b2306a5918b50c8c5286461d43231c9d918d4ec8c6276464933232299918f4cc8caa5646512b23269591924ac8cb246465523232891919348c8cba3646591b232a8d919844c8cd216467103233681919e3ec8c0ac626195b130aad898456c4c12b626055b1300ad898a54c4c4aa6261d53130ca9898b52c4c529626254b1310a5898e50c4c6a862631431316a189904ec4c7a7626353b13269989924cc4cba5626592b132a95899748c4caa46266913133289899b42c4cea062671031306b1818258c0c0ac606215b030ead818656c0c2ab606115b0306ad818b54c0c52a60625530310a9818754c0c6296062d4b0314a5818952c0c72860635430318a181924ec0c8a76063d3b032c9981954cc0c9a6606592b032a95819848c0cba4606651b03308d819a44c0cea1606710b033685819d40c0c3ae5e61972f30ab979845cbcc1ae5e60972f302b979895abcc42d5e61d6af30ab579845abcc5ac5e62962f310b1798e56bcc6ab5e6315af316ad799154bcc82a5e63d52f31ca9798d54bcc9295e6414af328a1799350bcc9285e65d3af32a9d79944ebccca65e66132f33695799a4abccca55e66d22f33491799948bccea35e6711af3368d799d44bccfa15e6790af320b5718f5ab8c72d5c6316ae322b1719058b8c7ac5c63962e328ad719356b8c92b5c65d52e32ca9719554b8ca2a5c65d4ae32ca5719552b8cca85c66142e3349d71994eb8cea65c67132e33699719e4ab8cea55c67d22e33c91719f46b8cf235c6810ae324b1699158b4c82c5a63d62d32cad699556b4ca2b5a64d5ad32ea9699654b4caaa5a6614ad32ea5699652b4cd285a66542d330a1699b4eb4cd275a6653ad33a99699c4cb4cfa55a6792ad33e91699e48b4cfa35a68112d34085699756b0cb2b586555ac328ad619854b0cca9586614ac336a1619a50b0cca8586713ac3369d619e4cb0cfa5586792ac33e91619e48b0d0225866952b332a9599b52accd29566654ab33aa1599c50accda8566753ab33e99599e4cacd024566851ab3408d599d52a8ce295466d4aa33aa1519f4ea8cf27546852aa3409551a148a8d024546851aa33ca1499d50a4cfa7526793a93409949a14aa4d025526852293448d49a14ca0d026506892a83429541a248a0d123506893273469539a24a9cd1a44e6892273489531867e831f20b7c829f2097c821f2077c819f2057c811f2127a845ea107a83dea0e7a835ea0c7a82dea1778859e21578851e21378849e21c7686dda1a76865da187687dd21e74875d21c74885ca2072889c22170895ba246e88dba226e899b2256c891b2236c8a1aa276a8a5a2286889da22b668a99a29668a19a2c648ad922a648b98a2d628b18a2b628b9822d608b1822b608b97a0274c05d30074c19cb0572c11cb0372c09cb0172c01cb0b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb0c6ec51b3136cc49b3186ac5dab1c66c6d9b1f64c79931d64c818b2160c957b245ec8d7b255cc9173235cc9d6b265ac956b2858c9d632856ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage153 (q : ℕ) (lo : 1358034806 ≤ q) (hi : q < 1362229110) :
    Reach weight (range 132) 7 q :=
  certificate 1358034806 4194304 552 input153 (by decide +kernel) (by decide +kernel) q lo hi

private def input154 : ℕ := 0x20d9c88d32c5c89234c9c0902ed5b09032cdb09f44ada89c40c1a09348c590974cbd909e48b5888a58bd808a37188ea48444d7bf220c1f11958f8902a7c4696bd24aa5e92164e08db56e40023f30021f1840af8c1857c61073d30835e98118f4c4097a610a3c30c49e18324f0c4117861c8bc30e3de18532ecc21976620c3b3105dd98c2cecc5957663893b31e45d9803ae8c31c74618dba31465d18f2ee8c91674644b3a32059d19328e8c91474618fb931a75c99036e4c99a7264ccb932265c99530e4c9987261d0b830285c18e3ee0c81e70644eb832871c19536e0ca9a70660cb83008db98744dcc1a26e6290b731285b98842dcc6206e644fb732479b9963adcca9d6e65ce3733269b9834ad8c1256c6052b630095b18148d8c0246c6211b630a8db18346d8c5a26c62913631289b18844d8c3226c6350b631e81b18e40d8ca1e6c664e3633071b18050d4c2276a60d3b53049da9814ed4c5266a62533531691a99046d4c7236a6351b532489a99144d4c7a26a6590b532a85a99442d4cba06a668fb533679a99a3cd4c028686153b43049da1814ed0c6266862d33431499a1894cd0c426686392b431695a18c48d0c8a3686411b431e8da19244d0c8a26865d0b432c85a19542d0cc206866cfb43347da19c3cd0cd9e68609533302a9998452ccc1a9666094b3302a5998450ccc5a7666293b33129d99884eccc7a66663933331a9999924accc8a56663d2b332691999248ccc8a46664123331e91999546ccca236664d1b332e89999644cccc21666690333387d999d3cccc1ab646095b2302ad918056c8c42a6461d53230aa9918454c8c1aa646254b2310a5918752c8c329646154b2316a1918a50c8c4a8646393b231a9d918c4ec8c9266464533231e9991964ac8ca256464d2b232a91919448c8cb23646551b233089919b42c8cca16467103233681919e3ec8c1ac62609631302b1898756c4c32b626115b1306ad898256c4c5aa62629531312a9898854c4c3aa62619531318a5898a52c4c4a9626214b131ca1898c50c4c8a7626413b131c9d89964cc4caa6626513313269989974ac4cba4626592313328d899846c4cd22626750b133885899d40c4ce20626016b0308b1818358c0c12c60605630300b1818856c0c3ab606195b030aad818456c0c62a6062d530314a9818954c0c6296062d4b0314a5818952c0c82860639430318a181924ec0c8a7606413b031e9d81974cc0cb266065533032e9581964ac0caa56066123032e91819a46c0cca3606611b033689819a44c0cca2606750b03388581885cbcc32e5e61572f308b979835cbcc4ad5e6216af30eb579865abcc2ad5e62d62f314b1798858bcc72b5e6355af318ad799254bcc8aa5e64152f31ea9799252bcc8a95e6414af32aa1799450bcc9a85e64942f32e9d79964ebccaa75e6513af3349979984cbccda55e6692af33295799c48bccda45e66922f33a8d799c46bccda35e67512f33e85799e42bcc82d5c63d6ae31cb5718d5ab8c92c5c64162e31eb1719556b8ca2b5c64d5ae324ad719754b8cb2a5c65552e328a9719752b8cb295c6554ae332a1719850b8cda75c6653ae33a99719c4cb8cf255c67d22e33c91719f46b8d0215c64d62d324b1699158b4c82c5a63d62d32cad699556b4ca2b5a64d5ad32ea9699654b4caaa5a6614ad32ea5699a50b4cca85a66142d3389d699b4eb4cd275a67532d33c95699f48b4cf245a68112d32ead619656b0caab586515ac332a9619854b0cca9586614ac336a1619a50b0cca8586753ac3389d619b4eb0cfa65867932c33e95619e4ab0cfa4586811ac3428961a044b0cd2a5666552b336a5599a52accca95667542b338a1599b50accea75667d32b3409159a146acd0235668512b33aa5519c52a8cda95467942a33aa1519f4ea8cf275468132a3429551a04aa8d0a45468122a3448d519f50a4cf285267d3a933c9d49a04ca4d0a5526812a93429149a246a4d0a6506892a83449141a24c9cd1a54e6892a73469139a44a98c3bf40cfd02bf408fd01bf404fd00bf400fd063e416f9053e412f9043e40ef9033e40af9093d422f5083d41ef5073d41af5063d42ef10b3c42af10a3c426f1093c438ed0dbb434ed0cbb43ee90f3a43ae90e3a442e51039446e11138442e112b7448dd11b7444dd133644ad91236446d9143544ed514b4450d113b4456cd1533452cd1433458c915b2454c9173145ac51631456c5173045ac1163047ea0dd30274c05d30074c19cb0572c11cb0372c09cb0172c31c30b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb146cc4db3126cc65ab186ac5dab1a68c719b1f64c79931d64c818b2160c957b245ec8d7b255cc9173275ac996b2858c9d632954ceddd3b97
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage154 (q : ℕ) (lo : 1362229110 ≤ q) (hi : q < 1366423414) :
    Reach weight (range 132) 7 q :=
  certificate 1362229110 4194304 577 input154 (by decide +kernel) (by decide +kernel) q lo hi

private def input155 : ℕ := 0x1835ab912495539102997b8108ad63313e8d63311ca173211ab1730128ad6b014c9d53012662311d450c902f7447da37254adb92c5ac8800a7c60043e30815f1831cf4c015786189bc3084de18820f0c60e7861cc3b3165dd98c2cecc7937664093b31e41d9863ae8c29d74610e3a30c6dd18c34e8c49a74638c3a31e5dd1932ce8c9167463cb3a32451d1883ee4c39f72624f3931e71c99036e4ca197264ccb932a61c98244e0c2217060d0b831481c18940e0c4207061d03832675c1923ae0cb1c70650e3832e6dc19636e0ca9b70658d383048db98146dcc4226e6290b731881b9953cdcca1e6e64cf3732e75b9963adcc2256c6092b630295b1804ad8c1a46c60923630291b18746d8c2236c62d13631489b18844d8c6a16c63d03632e7db1953ed8ca1f6c658f3632a79b1993ad8cc9c6c660e36300a1a9854ed4c2276a60d3b531299a9884cd4c6256a6292b531891a98f46d4c6a36a64d13532e85a99542d4cba06a6550353347da99b3cd4ce1d6a60543430c9da1854ed0c1a7686093b431899a1894cd0c625686491b43208da19642d0caa16866103432e81a19c3ed0cd9e6860d533304a9998154ccc02a666154b3308a5998352ccc129666054b3312a1998650ccc2a8666114333189d99894eccc4276664133331e99998e4cccc925666412b331e95999348ccc9246664523332a8d999446ccc9a36665513333085999940ccce9f666115b2306ad918256c8c0ab646015b2310a9918754c8c32a64615532308a9918952c8c3a9646194b230aa5918c50c8c5a86462543231e9d918e4ec8c6276464933232c9591954ac8ca256464d2b232e91919648c8caa4646512323308d919944c8cc226466d0b233a81919c40c8cda064678fb2306b1898258c4c02c626215b130ead898556c4c22b6260d5b1304ad898b54c4c52a6261d531318a5898a52c4c4a96263943131aa1898c50c4c927626453b13209d898f4ec4cb26626553313289989934cc4cba5626592b132a95899848c4cb24626651b13308d899a44c4cca2626750b133885899d40c4c02e606096b0302b581805ac0c2ac60611630306b1818258c0c0ac60601630312ad818856c0c3ab606195b030aad818c54c0c5aa60629530312a9818d52c0c6296062d4b0314a5819050c0c7a8606354303269d81914ec0c8276063d3b032e9981964cc0caa66065133032e95819848c0cd23606651b03308d819b44c0cd22606750b033885819e40c0cea06062572f310b979865cbcc22e5e6296af312b579885abcc3ad5e6196af30ab5798c58bcc5ac5e62962f312b1798f56bcc72b5e6355af318ad799254bcc8aa5e64152f31ea9799352bcc9295e6454af320a5798f52bccb285e65542f328a1799350bccba75e6593af32a9d799a4cbccca65e66132f33695799a4abcce245e66d22f33491799d46bcce235e67912f33a89799f42bccf215e6456ae320b5718f5ab8c72d5c6356ae326b1719258b8c8ac5c63d62e32cad719556b8ca2b5c64d5ae32ea9719654b8caaa5c6614ae32ea5719652b8cd285c66542e3369d719a4eb8cca75c67532e33899719f4ab8cf255c67d22e33c91719f46b8d0225c6810ae326b1699258b4c8ac5a65d5ad32cad699556b4ca2b5a64d5ad330a9699754b4cc295a66942d332a1699c4eb4cd275a67532d33e95699e4ab4cfa45a67922d34089699756b0cb2b586555ac332a9619854b0cd29586654ac330a5619c50b0cda85866942c33a9d619c4eb0cda75867d32c33c99619f4ab0d0235868512c34089619b54accd2a5666552b338a5599b52accd295667542b338a1599b50accf275667d32b3409559a048acd0a3566811ab34289599d52a8ce295467942a33e9d519e4ea8d026546852aa3409551a148a8d1235467d42933ca1499f4ea4d026526852a93429149a246a4d027506853283449541a248a0d1264e68d2a73469139a44a98c43f40efd033f40afd023f406fd013f402fd003f41af9063e416f9053e412f9043e40ef9033e40af909bd424f508bd420f507bd41cf506bd418f50c3c42ef10b3c42af10a3c426f10ebb438ed0dbb434ed0cbb43ee90f3a43ae910b9440e511b8444e110b844add1237446dd133644ad91236452d5143544ed51534452d1143444ed115b3454cd14b3458c915b245cc516b1458c515b145cc116b0458c11fa8374c09d30174c01d30672c15cb0472c0dcb0272c31c30b70c29c30970c21c30770c45bb106ec3dbb0e6ec35bb146cc4db3126cc65ab186ac5dab1a68c759b1c66c81931f64c79932162c818b2260c8583255ec917b235ec9573245cca16b275ac996b2858c9d632954cf1ddbba7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage155 (q : ℕ) (lo : 1366423414 ≤ q) (hi : q < 1370617718) :
    Reach weight (range 132) 7 q :=
  certificate 1366423414 4194304 568 input155 (by decide +kernel) (by decide +kernel) q lo hi

private def input156 : ℕ := 0x1891738126a153710c8593613a9d43611e69a3511ca57b413a896b410ea9733114ad633128a17b211ea17b21449553213e997b0136ad62f1348e190e55088da98244973f230b5f1264ef88cae7a491739242c9c12a5ecc800a7c6104be30625f18410f8c0887c60c33e30815f1831cf4c00e7a6145bd3025de1832af0c50f786247bc30669d98432ecc61776628bbb31a55d98c28ecc792766408bb3007dd18938e8c31c74628dba3126dd18d32e8c5197463cc3a3225dd1902ee8c91674644b3a30281c98b3ee4c61e7262cf3931479c99038e4c69c72648db930689c18044e0c421706190b831681c18a40e0c42070640f3831e79c1933ae0cb1c70658db832a6dc18048dcc0a36e61913730889b98c42dcc7206e64cfb73247db99936dcc2a56c60d2b630495b18448d8c1246c6251b63108db18646d8c5a26c62913631e85b18e42d8ca1f6c65cf3632c79b1953cd8cd1c6c664e363346db19936d8c1286a60143530c9da9844ed4c1a76a6093b531299a98e4ad4c6256a62d2b531891a99344d4c8a26a6510b532e81a99c3ed4cd9f6a670f35306a1a18150d0c028686213b43069da18c4cd0c5266863d2b431a95a18c4ad0c8246863d1b432889a19344d0c9226865d0b432c85a19c3ed0ce1e6866cf34308a9998354ccc12a66605533300a9998552ccc1a9666014b3312a1998750ccc5a76663d33331c9999934accc925666412b331e95999348ccc9246664523332a8d999446cccba26665513333285999b40cccd2066674fb333a79998058c8c2ab6460d5b2304ad918156c8c02b64625532310a9918754c8c32a64615532314a5918852c8c32964631432314a191904ec8c7a7646353b23269991924cc8cba5646592b232a95919748c8cb246465523232891919846c8cd226466513233089919b42c8cd216467503233881919e3ec8c02d6260d631304b1898058c4c42b6261d5b130cad898556c4c22b6262d531314a9898c52c4c5a9626294b131ea1898e50c4c628626493b13229d89904ec4c7a76265933132a9989964ac4cc246265d2313328d899846c4cd226266513133a85899c42c4cea062601730306b581825ac0c0ad606016b030cb1818558c0c1ac60609630302b1818a56c0c4ab606215b030ead818656c0c2ab6062d530314a9818e52c0c6a9606314b0316a5818a52c0c8a86064143031ea1818e50c0c6a86064d3b03229d81904ec0cba66065933032a9981944cc0cc256065d2b033091819a46c0cca36067113033689819a44c0cfa060679030312b979885cbcc3ae5e61972f30ab9798b5abcc52d5e6256af310b579875abcc62c5e62d62f314b1798958bcc82b5e63d5af31cad798d56bcc92a5e64552f320a9798f54bcc9a95e6494af322a5799052bccba85e65942f32aa1799450bcc9a85e65d3af32c9d799a4cbccca65e6712af33695799c48bccda45e6751af3388d799f44bccf225e6456ae320b5718e5ab8c6ad5c64d62e324b1719158b8c82c5c6595ae32aad719456b8c9ab5c65d52e32ca9719554b8cc295c65d4ae334a1719950b8cc285c66d3ae3349d719d4cb8cfa55c6792ae33e91719e48b8d0225c64d62d324b1699158b4cbab5a6595ad32aad699456b4cc2a5a65d52d330a5699a50b4cca85a6713ad3369d699e4cb4cea65a6792ad33e91699e48b4d0225a6615ac32ead619656b0cd2a5866552c330a9619a52b0cca9586614ac338a1619b50b0cd28586753ac3389d619f4cb0cf26586811ac3428961a044b0cdaa5666952b332a9599c52accda95667542b338a1599f4eaccf27566812ab3409159a146accea9546714aa33ea1519e50a8cfa7546793aa3409951a14aa8d0255468522a3448d519f50a4cf28526853293409949a14aa4d124526852293448d49a04ea0d0a6506892a83469141a248a0d1264e6912a73469539a3489cc43f40efd033f40afd023f406fd013f402fd003f41cf906be418f905be414f904be410f903be40cf909bd424f508bd420f507bd41cf506bd430f10bbc42cf10abc428f109bc43aed0e3b436ed0d3b432ed0fba43ce90eba442e51039446e1113844cdd12b7448dd11b744cd912b6448d914b5450d513b5454d114b4450d115b3454cd14b345ac91632456c9173145ac5163145cc116b0458c11fa8474c0dd30274c05d30074c21cb0772c19cb0572c11cb0372c35c30c70c2dc30a70c25c30870c45bb106ec3dbb0e6ec55b3146cc4db3196ac61ab1a68c759b1c66c81931f64c79932162c818b2260c8583255ec917b265cc9573285ac9d6b265aca1632758ca55b2954cf1ddbba7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage156 (q : ℕ) (lo : 1370617718 ≤ q) (hi : q < 1374812022) :
    Reach weight (range 132) 7 q :=
  certificate 1370617718 4194304 559 input156 (by decide +kernel) (by decide +kernel) q lo hi

private def input157 : ℕ := 0x1450ada89242c9a09c52a9a09848c1988558bd888e54b988a052b180955efc8a2e7e47953f238b1f10f66f080837e60053e30425f18610f8c00e7a6285bd30c49e18622f0c490786306bc3066dd98134ecc29976608cbb30e61d98f26ecc79276600fba30479d1813ce8c19d74624e3a3146dd18836e8c71974634cba31c61d1932ce8c91674644b3a32655d18340e4c51f72620fb931479c9893ce4c81d7263ceb932271c98f38e4c91b72650c3930489c18044e0c4a1706210b831281c18f3ee0ca9d70650eb832e71c19538e0cb9b70660d3830c8db98944dcc6216e63903732a7db9933edccc1d6e65ceb733271b99836dcc2a56c6112b630e91b18648d8c2a46c6112363108db18746d8c5a26c62913632085b18d42d8cb9f6c650fb632e79b1963cd8cd1d6c664eb633075b19a36d8c1286a60143530c9da9844ed4c1a76a6093b53029da98c4cd4c5a66a62933531299a98e4ad4c6a56a63d23531c91a99046d4c7a36a64d13532289a99742d4ca216a6610353347da99b3cd4c2a8686094343129da1854ed0c626686412b431c95a19148d0c9a3686451b43208da18f46d0ca226864d13432e85a19642d0ce9f68670fb43367da19c3cd0c2aa66611533304a9998154ccc3296660d4b3304a5998152ccc52866625433310a1998650ccc6276662d3b33149d998e4cccc9a5666492b332891999348cccaa3666511b332e89999644cccd21666610b333681999a40cccf1f66674fb3300b1918656c8c1ab646095b2314a9918854c8c3aa64619532316a5918952c8c3a96463943231aa1918b50c8c8276463d3b231a9d91924cc8cba5646592b232e91919648c8caa4646512323308d919a44c8cca2646710b233685919c40c8c02e626096b1302b589805ac4c2ac6260d631304b1898158c4c4ab626215b130ead898556c4c62a6262d531314a9898954c4c6296262d4b1314a5899050c4c7a86263943131aa189934ec4c927626453b13209d898f4ec4cba66265933132a9989984ac4cba5626612313348d899946c4cc236266d13133489899c42c4cf2062675031302b981805cc0c22d6060d6b0304b581815ac0c02d6061963030ab1818358c0c12c60605630316ad818a56c0c4ab6061d5b031ca9818b54c0c52a606394b0318a5819050c0c7a8606394303269d81914ec0cba66065933032a9981984ac0cca4606612303348d819946c0ce226066d13033a85819f40c0c52e5e62572f310b979855cbcc5ad5e6296af312b579885abcc3ad5e63562f318b1798b58bcc52c5e6415af31ead798e56bcc6ab5e64d52f324a9799154bcc82a5e63d52f326a5799750bccb285e65542f328a179984ebccba75e6712af33695799d48bcce245e66d22f33a8d799f44bccf225e6496ae322b571905ab8c7ad5c64d62e324b1719756b8cb2b5c6555ae330a9719754b8cc295c66942e332a1719c4eb8cda75c6693ae33a99719f4ab8cf255c67d22e33c9171a044b8ca2c5a64d62d324b1699756b4cb2b5a6555ad328ad699854b4cca95a6614ad336a1699a50b4cca85a6753ad3389d699b4eb4cfa65a67932d33e95699e4ab4cfa45a68512d34089699856b0cbab5866952c332a9619854b0cd29586654ac338a1619b50b0cea7586713ac33e99619e4cb0d0235868512c338a9599b54accd2a566714ab336a5599d50acce285667d3ab33c9d59a04aacd0a45668122b3428d599d52a8cfa85467942a33e9d51a14ca8d026546852aa3429151a246a8cf28526853293409949a14aa4d124526891a93409d41a24ca0d0a65068d2a83449541a348a0d1245068d3273449939a44a9cd1a54e68d227312fd043f40efd033f40afd023f406fd013f402fd003f41cf906be418f905be414f904be410f903be426f5093d422f5083d41ef5073d41af50c3c42ef10b3c42af10a3c43aed0e3b436ed0d3b432ed0fba43ce90eba442e51039446e1113844cdd12b7448dd11b744cd912b6448d91535452d5143544ed51534452d11434456cd1533452cd173245ac91632456c9173145ac5163145cc116b0458c11fa8574c11d30374c09d30174c01d30872c1dcb0672c15cb0472c0dcb0d70c31c30b70c29c30970c45bb106ec3dbb0e6ec55b3146cc4db3196ac61ab1a68c759b1c66c81931f64c79932162c89832160c957b245ec9973255cca16b275ac996b2858ca55b2954cf1ddbba7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage157 (q : ℕ) (lo : 1374812022 ≤ q) (hi : q < 1379006326) :
    Reach weight (range 132) 7 q :=
  certificate 1374812022 4194304 536 input157 (by decide +kernel) (by decide +kernel) q lo hi

private def input158 : ℕ := 0x188b07c20d3af70248eb46a25d3ae6628512e642289c82227a290f5b008cad7c4815be244b1e11d6ae096ae624002bf30411f98118f8c18d7a61863d30855e18228f0c4127861c93c30e45e18038ecc21a7660cd3b30469d98e2cecc7947663c9bb30c75d18e34e8c99674628fb931879c98a3ce4c79d72634eb931e71c99236e4c81b7263cdb932865c99332e4cb18726011b830489c18942e0c4217062503832c75c19438e0cb1b70660d3833065c1814adcc0a46e6012373028db98644dcc6216e63d03731a81b9963edccb9e6e654f3733075b99938dccc1c6e664db730a95b1844ad8c1256c61d23630c91b18348d8c5a36c6251b63108db18746d8c3236c63113631689b18a44d8c7216c65cf3633475b1993ad8cc1d6c66ce3633471b19a36d8c2286a6014353109da9874ed4c3276a6113b53069da9824ed4c5a66a63d2b531c95a99048d4c7a46a6451b53208da98f46d4c9a26a6590b533081a99c3ed4ce9e6a66cf35300a5a18150d0c028686253b431c99a18d4cd0c6266862d33432095a18e4ad0c6a56864523432091a18f48d0c9a3686491b43228da19444d0c9a2686610b432e85a19940d0cc2068674fb43387da19b3ed0c2aa66611533306a9998254ccc02a6661d4b330aa5998452ccc1a9666094b3314a1998950ccc4286661d43331a9d998c4eccc5a76663d3333289599934accc925666452b332a91999448ccc9a46664923332a8d999446cccba26667103333681999a40cccf1f66609632302b1918058c8c3ab646195b230aad918356c8c12b646055b2314a9918954c8c42a6461d53230ca9918b52c8c4a9646214b231ca1918d50c8c628646453b231e9d918e4ec8c6a76465533232e9591964ac8ca256465d23232a91919846c8cd226466513233a85919b42c8cea064601731306b589815ac4c02d6261963130ab1898358c4c12c62605631300b1898a56c4c4ab626215b130ead898656c4c5aa626394b131aa5898c52c4c5a962645431320a1898f50c4c7286264d3b13229d89904ec4cba66265933132a9989944cc4cc25626612313348d899946c4ce226266d13133489899d42c4cfa062679031306b981825cc0c0ae6060173030ab581845ac0c1ad606096b0302b581805ac0c42c6061d63030cb1818558c0c22c6060d630304b1818158c0c5ab606255b0310ad818756c0c72a60635530318a9818b54c0c729606314b0324a1819150c0c828606513b03269d81924ec0c8a76065d33032c9981954cc0cca5606612b033491819948c0cc246066d1b03348d819946c0ce226066d13033a85819e40c0c5ae5e62972f312b979885cbcc3ae5e61972f318b5798b5abcc52d5e6256af310b5798e58bcc6ac5e63162f316b1799156bcc82b5e63d5af31cad798d56bcc9aa5e64952f322a9799452bcc9a95e6494af32ea1799650bccaa85e65142f3309d799b4cbccd265e66532f33895799b4abccea45e67122f33691799d46bccfa25e67912f324b571915ab8c82d5c63d6ae328b1719358b8c92c5c65d5ae32cad719556b8ca2b5c66152e32ea9719952b8cc295c66942e332a1719c4eb8cda75c67932e33a99719f4ab8cf255c67d22e33c9171a044b8caac5a65162d326b1699258b4cbab5a6595ad32aad699954b4cc2a5a6694ad332a5699852b4cda85a66942d332a1699d4eb4ce275a66d3ad33e99699e4cb4cfa55a6792ad33e9169a046b4d0a25a68112d330ad619a54b0ccaa586694ac338a1619b50b0cea75867d32c33c9961a048b0d0a3586811ac34289619c54accdaa5666952b33aa5599c52accda95667542b33e9d599e4eacd0a5566812ab3429159a048acd0a3566754aa33ea1519e50a8d0a65468132a3429551a248a8d0a4546891aa33ea1499e50a4d0a6526813293449549a248a4d123526853a83409d41a24ca0d1a5506892a83469141a248a0d1a64e6893273489539a34a9cc4bf410fd03bf40cfd02bf408fd01bf404fd00bf400fd073e41af9063e416f9053e412f9043e428f509bd424f508bd420f507bd41cf506bd430f10bbc42cf10abc428f10ebb438ed0dbb434ed0fba43ce910b9440e51238446e1113844cdd12b7448dd11b744cd912b6448d91535452d5143544ed51534452d11434458cd15b3454cd14b345cc916b2458c915b245cc516b1458c5173045ac1163047ea15d30474c0dd30274c05d30074c21cb0772c19cb0572c11cb0d70c31c30b70c29c30970c45bb106ec3dbb0e6ec59b3156cc51b3136cc65ab186ac6da31a68c759b1c66c81931f64c79932162c89832160c957b265cc9573285ac9d6b265aca55b2954cf1ddbba7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage158 (q : ℕ) (lo : 1379006326 ≤ q) (hi : q < 1383200630) :
    Reach weight (range 132) 7 q :=
  certificate 1379006326 4194304 565 input158 (by decide +kernel) (by decide +kernel) q lo hi

private def input159 : ℕ := 0x846a1f08e2ac5d89438c1c88c2ad9c08c34d5b0942ed1b09438cda89a44b9a09f46b1a0a34ca5a08f54b198a44cb5708a212084a48a44d443236b9e91168ec88b87247993923cd5b92d5cc480077e60823f30209f98614f8c3097c6103be30041e9871cf4c30e7a6146bd30e31e98a16f4c09778620a3c31441e18d1ef0c60f7863473c30e69d98434ecc418766489bb3204dd99024ecc01f7460cf3a30479d1863ae8c49c74620e3a31869d18f32e8c71974644c3a3285dd1942ce8c12172630fb93147dc98c3ce4c59e72628f3931e75c99138e4c81c72650d3932669c98046e0c2a27060513830089c18a42e0c4a1706210b831481c18f3ee0cb1d70654eb832875c19738e0cb1b70664d3833069c1834adcc0a56e6012b730291b98746dcc3236e62913731289b98f40dccb1f6e65cf3732c79b9983adccd1c6e61133630299b1854ad8c1256c6052b631091b18748d8c3246c6112363168db18a46d8c4236c63913631a89b18b44d8c5226c64d0363307db1963ed8cb9e6c668eb633275b19b38d8c1a86a609435302a1a98050d4c4a76a6213b530e9da9854ed4c2276a62d33531e95a98e4ad4c6a56a64123531a91a99346d4c9236a6451b53208da98f46d4ca226a65d0b532a85a99840d4ce1f6a66cf35300a9a18252d0c0a9686014b430ca1a18450d0c3276863933431a99a18c4cd0c8a56863d2b431c95a18d4ad0c9246864123431e91a19446d0c9a3686491b43228da19644d0caa26865113433481a19940d0cc2068674fb43387da19d3cd0ce1e686055b330ca9998554ccc22a6660d533304a9998154ccc4296661d4b330ca5998552ccc2296660d4b3316a1998a50ccc4a86662143330ea1998d4eccc6276662d3b33149d99924cccc8a66664133331e9999944accc9a5666492b332c91999448ccc9a4666591b332a8d999446cccc226665d13333485999942ccce2066678fb3306b1918258c8c0ac6460163230ead918656c8c22b6460d5b2304ad918156c8c5aa64629532312a9918854c8c3aa646314b2316a5918a52c8c4a9646394323229d91904ec8c7a7646593323289991934cc8cba5646592b232e91919946c8cc236466913233289919d42c8ce216466d0b233a8191825cc4c0ae62601731308b589835ac4c12d626056b1300b5898658c4c2ac62611631306b1898258c4c0ac626295b1312ad898856c4c3ab626195b131ca9898d54c4c62a6262d531314a9898e52c4c62962645431320a1898e50c4c9a7626493b13229d89974cc4cb266265533133291899848c4cd23626651b133889899b44c4cfa062679031308b981835cc0c12e60605730300b981855ac0c22d6060d6b0304b581815ac0c02d6062163030eb1818658c0c2ac6060d630318ad818b56c0c52b606255b0310ad818e54c0c6aa60631530320a5818f52c0c729606354b0318a5819250c0c8a86064143031ea181954ec0ca276064d3b03249d81984cc0cba6606593303329581984ac0cd246066523033091819b46c0cd236067513033889819b44c0cf216067d03033c81818b5cbcc52e5e62572f310b9798c5abcc5ad5e6296af312b5798e58bcc6ac5e63162f316b1799256bcc8ab5e6415af31ead799454bcc9aa5e64552f32aa5799452bcc9a95e6494af32ea1799650bccaa85e65142f3309d799b4cbccd265e66532f33a95799c4abccda55e67522f33891799e46bccea35e67d12f33c8979935ab8c92d5c6456ae320b5718f5ab8ca2c5c64d62e324b1719756b8cb2b5c6555ae330a9719952b8cc295c66d42e334a1719950b8cea75c6713ae3369d719f4cb8cf265c67d2ae33c95719e48b8d0a25c68112e32cb1699558b4ca2c5a64d62d32ead699656b4caab5a66552d330a9699a52b4cca95a6614ad338a1699b50b4cd285a6753ad3389d699f4cb4cf265a6811ad3428969a044b4cc2b5866952c332a9619b52b0cd29586654ac33aa1619c50b0cda8586753ac33e99619e4cb0d024586851ac3408d61a144b0ce2a5666d52b33aa5599c52accda95667542b33e9d599e4eacd026566852ab3409559a148acd024566891ab3428d599e52a8cea95467d42a33ca151a14ca8d026546852aa3449151a246a8cfa8526794293429949a24aa4d124526891a93429d41a04ea0d1265068d2a83449541a348a0d1a64e6893273489539a34a9cc53f412fd043f40efd033f40afd023f406fd013f402fd003f420f907be41cf906be418f905be414f904be428f509bd424f508bd420f507bd41cf50cbc430f10bbc42cf10abc428f10ebb438ed0dbb434ed0fba43ce910b9440e512b8448e111b8444e1133744add1237446dd13b644cd912b6454d514b5450d51534452d11434458cd15b3454cd14b345cc916b2458c915b245cc516b1458c5173045ac11fa8674c15d30474c0dd30274c05d30074c25cb0872c1dcb0672c15cb0472c39c30d70c31c30b70c29c30970c49bb116ec41bb0f6ec59b3156cc51b3136cc65ab186ac6da31a68c799b1d66c719b2064c7d932162c89832160c997b255ec9973255cca16b275aca55b2954cf1ddbba7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage159 (q : ℕ) (lo : 1383200630 ≤ q) (hi : q < 1387394934) :
    Reach weight (range 132) 7 q :=
  certificate 1383200630 4194304 618 input159 (by decide +kernel) (by decide +kernel) q lo hi

private def input160 : ℕ := 0xd32b9e0a1448de0944ab1c08538d9b88e40c9b8a34ca5a09742c5988456bd989e52a998a250a598994ac1909f4ab5909647108d2a8049943e216d1e91e64e490347040433f30411f98414f8c3087c61043e30649e98520f4c10f7a61873d31229e9822af0c6127862093c31645e18536ecc01b76620d3b30a69d98c2cecc715766489bb31e4dd9803ee8c19e74604f3a3166dd18a36e8c8197463ccba3285dd1952ce8c9967460d0b930c81c98540e4c61f72634f3931879c98f3ae4c99c72648e3932271c99336e4c91b72654d3932869c99732e4ca19726091b830689c18a42e0c4a1706210b830e85c18a40e0c99f70648f3832a75c1943ae0cb9c70664d3833069c1844adcc0a56e6012b730a91b98348dcc4a36e6211b731289b98844dcc6216e64503731c81b9963edcca1f6e65cf3732a79b9993adccc9b6e60933630099b1874ad8c3256c6112b630695b18948d8c4246c61d23630a91b18448d8c5a36c6251b631c89b18d44d8c6226c62d13632285b19240d8cc1e6c66ce3633471b18450d4c1a86a609435300a1a9884ed4c3276a6153b531c99a98d4cd4c7a56a6392b532291a99048d4c7a46a64d1b53248da99146d4c9a26a6610b533281a99c3ed4ce9e6a66cf35302a9a18152d0c0296861d43430aa1a18b4ed0c527686253b43109da1864ed0c7266863533431899a1924ad0c8a5686412b431e95a19248d0c8a46864123431e91a19346d0c9236865d13432c89a19444d0cc216866503433a7da19c3ed0c12b666015b330ea9998654ccc2aa66611533306a9998254ccc0aa666214b330ea5998552ccc2296662d433314a1998950ccc428666393b331a9d998c4eccc9a66664933331e9999954accca25666492b332a91999448cccba3666591b332a8d999844cccda1666690b333881999b40cccf1f666016b2308b1918358c8c12c64605632300b1918856c8c3ab646195b230aad918356c8c62a6462d532314a9918954c8c42a646314b2316a5918952c8c7a86463943231aa1918c50c8c927646413b231e9d91974cc8cb26646553323289991974ac8cb25646552b233091919748c8cc236466d13233489919944c8cea16466d0b233a8191825cc4c0ae62601731308b589835ac4c12d626056b1300b5898858c4c3ac6261963130ab1898458c4c1ac62609631316ad898a56c4c4ab626215b130ead898e54c4c6aa62631531316a9898e52c4c6a9626314b1324a1899050c4c7a8626513b13269d89914ec4cba66265933132a9989994ac4cc256266523133091899b46c4cd23626651b133889899b44c4cea162679031308b981835cc0c12e60605730300b981865ac0c2ad606116b0306b581825ac0c0ad606016b0312b1818858c0c3ac6061963030ab1818458c0c62b6062d5b0314ad818956c0c72a60635530318a9819052c0c729606354b0326a1819250c0c8a86064143032c9d81954ec0ca276066133032e99819a4ac0cd24606652303388d819b46c0cd236067513033889819b44c0cfa1606790b033e81819e40c0c62e5e62972f312b979885cbcc62d5e62d6af314b5798e58bcc6ac5e63162f324ad799156bcc82b5e63d5af328a9799354bcc92a5e6594af32aa5799452bcc9a95e65d42f32ca1799550bccca75e6613af33899799b4cbccd265e6752af33895799d48bcce245e67d1af33c8d799f44bccf225e6810af326b571925ab8c8ad5c6416ae32ab1719458b8c9ac5c64962e32ead719656b8caab5c66552e330a9719a52b8cca95c6614ae336a1719a50b8cca85c6753ae3389d719b4eb8cfa65c67932e33e95719e4ab8cfa45c6811ae3428971a044b8cbac5a65962d32ab1699458b4c9ac5a6615ad32ead699a54b4ccaa5a66152d334a5699952b4ce285a66d42d334a1699d4eb4ce275a67d32d33c9969a046b4d0a25a68112d332ad619856b0cdaa5866952c332a9619b52b0cd295867542c338a1619b50b0cf27586753ac33e9961a04ab0d024586851ac3408d61a144b0ceaa5667152b336a9599d52acce295666d4ab33ca1599d50accfa7566793ab3409959a14aacd0255668522b3448d599e52a8cfa85467942a3429951a04ca8d1255468922a3448d51a04ea4d0a6526892a93449149a14ea0d027506893283469541a348a0d1a64e6912a730d0105bf414fd04bf410fd03bf40cfd02bf408fd01bf404fd00bf420f907be41cf906be418f905be414f904be42af50a3d426f5093d422f5083d41ef50cbc430f10bbc42cf10abc43aed0e3b436ed0fba43ce91139442e5103944ae11238446e1113844cdd12b7448dd13b644cd91535452d51435456d11534452d11434458cd15b3454cd173245ac9163245cc516b1458c5173045ac11fa8674c15d30474c0dd30274c05d30074c29cb0972c21cb0772c19cb0572c3dc30e70c35c30c70c2dc3126ec45bb106ec3dbb166cc55b3146cc65ab186ac6da31a68c799b1d66c719b2064c898b2162c8d832260c997b255ec9d73265cc9573285ac9d6b2958ca55b2954cf1ddbba7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage160 (q : ℕ) (lo : 1387394934 ≤ q) (hi : q < 1391589238) :
    Reach weight (range 132) 7 q :=
  certificate 1387394934 4194304 609 input160 (by decide +kernel) (by decide +kernel) q lo hi

private def input161 : ℕ := 0x390a580240c3570250d326e23d42d6c2652af6820d62d682751af6627d0b0642315ae642715ad5e2a14ab582395c2230b9f9175cfc8b307c44daba2020a01800efcc0837e6086be30825f18710f8c0137a60493d30c41e9861cf4c01878614abc30a51e18c24f0c61078610e3b30671d98336ecc39a76618cbb31e5dd98f2cecc71676644a3b3244dd99126ecc8137663c9bb3087dd1803ee8c29e74610f3a31475d1893ae8c39d74630e3a31471d18d36e8c59b7463cd3a31a69d18f30e8ca1674650aba30885c98142e4c0217260d03930481c98e3ee4c51f72638f3931a79c9923ae4c89d7263ceb932671c99236e4ca9a72650d3932865c98246e0c0237061d13830689c18244e0c521706250b831085c1913ee0cc1c70660d3830895b9814adcc2a46e6012373128db98846dcc3236e63113731089b99042dcc6a16e64103732e7db9943edccb1e6e664eb733471b99a36dccc9b6e60533630099b1884ad8c3a56c6152b630895b18648d8c5236c63513631889b19242d8c8216c64903632281b1983ed8cc1e6c66ceb633275b18054d4c1296a6014b5308a1a98350d4c1286a6054353149da9894ed4c4276a6193b530a9da98d4cd4c6266a6452b531e95a98e4ad4c9246a64523532091a98f48d4c9a36a65113533085a99a40d4cca06a66103533a7da99c3cd4c1aa68609534302a9a18054d0c1a9686094b4302a5a18052d0c428686114343169da18a4ed0c4276863933431a99a18c4cd0c9a46864923432291a19048d0c7a4686551b43288da19346d0cb226865513432889a19942d0cc216866503433a7da19d3cd0c22b666095b3302ad998056ccc42a6661d53330ca9998554ccc4a9666214b330ea5998652ccc2a966631433316a1998950ccc6a7666313b33269999924cccc8a6666592b332895999748cccb246665123333289999844cccda16667503333881999b40ccc22c6460d632304b1918158c8c02c646255b2310ad918756c8c32b646155b2318a9918b54c8c52a6462553231aa5918c52c8c5296463d43231ca1918d50c8c9a7646493b23229d91904ec8c7a76465d33232c9991954cc8ca26646612b232e95919848c8cba4646691b23328d919a44c8cca2646750b233885919e40c8cea064611731306b989815cc4c02e626156b1308b589835ac4c12d626056b1300b5898858c4c3ac6261963130ab1898358c4c62b6262d5b1314ad898956c4c42b6263953131aa9898c54c4c8296263d4b131ca5898d52c4c62962649431322a1899050c4caa7626513b13269d89924ec4cc266265d33132c9989994ac4cd246266523133091899b46c4cd23626651b133a89899c44c4cda2626790b133e8189855cc0c22e60609730302b981805cc0c3ad606196b030ab581845ac0c1ad606096b0302b5818858c0c3ac6061963030ab1818c56c0c5ab6064153031ea9818d54c0c8a9606414b031ea5818e52c0c6a96064d430324a1819150c0c828606593b032a9d81944ec0c9a7606692b03329581984ac0cd24606652303388d819b46c0cd236067513033889819f42c0cf216067d03033c81818c5cbcc5ae5e62972f312b9798e5abcc6ad5e6316af316b5798a5abcc7ac5e63962f31ab1798c58bcc92b5e6455af320ad798f56bccaaa5e65152f326a9799752bccb295e6554af328a5799352bccba85e65942f32aa179994ebccc275e67132f33699799d4abcce255e67522f33e8d799e46bccfa25e67912f3408579935ab8c92d5c6456ae32cb1719558b8ca2c5c64d62e32ead719656b8caab5c66552e330a9719a52b8cca95c6614ae338a1719b50b8cd285c6753ae3389d719b4eb8cfa65c67932e33e9571a046b8d0a25c68112e32eb1699658b4caac5a65162d330ad699756b4cd2a5a66552d330a9699a52b4cca95a67142d336a1699d4eb4ce275a67d32d33c9969a146b4d0235a68512d332ad619856b0cdaa5866952c332a9619c52b0cda9586694ac33aa1619c50b0cfa7586793ac3409561a048b0d0a35867552b338a9599b54accea9566714ab33ea1599e50accfa7566793ab3409959a14aacd0255668522b3448d599f52a8cf295467d42a33ca151a14ca8d1255468922a3409d49a14ca4d1255268d2293449149a14ea0d0275068d3283449941a44aa0d1a55068d2283489939a34c9cd2254e61e02068081602048080e02028080602008082dfa0a7e825fa087e81dfa067e815fa047e80dfa027e805fa117c841f20f7c839f20d7c831f20b7c829f2167a855ea147a84dea127a845ea107a83dea1a78865e2187885de21678875da1c7686dda1f74879d22272885ca2072895c2247088dc22270899ba256e891ba276c899b22a6a8a5aa286a8ada22a688a5a22c668ad9a2e648b5922c648b98a2d628b9822d609015fa8674c15d30474c0dd30274c05d30a72c25cb0872c1dcb0672c41c30f70c39c30d70c31c30b70c49bb116ec41bb176cc59b3156cc51b3196ac61ab1b68c69a31f66c799b1d66c81932262c858b2360c8983265ec957b275cc9973285ac9d6b2958ca55b2954cf1ddbba7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage161 (q : ℕ) (lo : 1391589238 ≤ q) (hi : q < 1395783542) :
    Reach weight (range 132) 7 q :=
  certificate 1391589238 4194304 617 input161 (by decide +kernel) (by decide +kernel) q lo hi

private def input162 : ℕ := 0x34a158c240cb07422d12e722451ac72250f316e248fb46a2411326a2093b26823d4306825142f6825142e68268fb26624152d6629532c602993ab6022c6c921e4a410d311c8b9d8a4514c322eaa091d5af489b478431b3b224ddc91f6ae08004806001403021df9810afcc28c7c6085be30a25f18126f4c2127a60893d30241e98a1cf4c38e7a608bbc30a55e1842af0c4137863093c31649e18d22f0c09c76624cbb31e55d98e2aecc91476644a3b3244dd9853ee8c21f74618f3a30679d1823ce8c49d74620eba31871d18a38e8c71b74634dba3186dd18f34e8c8197463ccba31c65d1952ee8c99774650b3a30885c98540e4c61f72634f3932675c98f3ae4c91c72648db932c69c99434e4cb9972654cb93088dc18146e0c0237061913831885c18a42e0c4217063903831881c18b40e0c99f70648fb83227dc1943ce0c99e70648f3832e75c1963ae0cc1c7060133730e91b98448dcc3a36e6151b732085b98f42dcc6a16e64503732081b98f40dccb1f6e65cf3732c79b99a3adccc1d6e668e373346db9864cd8c1a66c60133630a95b18a48d8c4a46c6212363188db18b46d8c7226c63513631889b19242d8c8a16c64903633279b1983cd8cd9d6c668eb633671b18252d4c3a86a61943530aa1a98450d4c1a86a6253b53109da9874ed4c7266a63533532495a9914ad4c7a56a64923532091a98f48d4ca236a6451b532c89a99444d4cc216a66903533a7da99c3cd4c1aa68605534306a5a18252d0c0a9686014b4312a1a18650d0c2a86862d3b43149da1894ed0c4276864133431c99a18d4cd0c9a5686492b432095a18f4ad0c9a46864523432c8da19546d0ca236864d1b432a89a19942d0cc2168674fb433a79a18556ccc22b6660d5b3304ad998156ccc02b66625533310a9998754ccc32a66615533308a9998a52ccc329666154b3316a1998a50ccc8276663d3b331c9d998d4eccc6276664d3333249999914ccccb25666552b33289599934acccba46665923332a91999448cccc236665d1b333289999844cccda16667503333881999e3eccc02e646096b2302b5918658c8c2ac64611632306b1918258c8c0ac64601632312ad918656c8c2ab64631532316a9918a54c8c4aa646394b231aa5918c52c8c5a96463d4323269d91924ec8cba66465933232a9991944cc8cc256465d2b233091919a46c8cca36467113233689919a44c8cea1646710b233e81919e40c8c22e62609731302b989805cc4c32d626156b1308b589835ac4c12d626056b1300b5898758c4c32c62615631308b1898c56c4c5ab626295b1312ad898d54c4c62a626414b131ea5898e52c4c9a862649431322a1899050c4c7a8626553b13289d89934ec4cc266265d3313329589984ac4cd24626612313388d899b46c4cd236267513133889899e42c4cf206261973030ab981845cc0c1ae60605730300b981885ac0c3ad606196b030ab581845ac0c1ad606096b0316b1818a58c0c4ac6062163030eb1818658c0c6ab606315b0316ad818a56c0c82a6063d53031ca9818d54c0c8a9606414b031ea5818e52c0c9a860649430322a181974ec0cb27606553b03289d81984cc0cca56066923033291819c46c0cda36067513033889819f42c0cf216067d030318b9798b5cbcc52e5e6396af31ab5798c5abcc5ad5e64162f31eb1798e58bcc6ac5e64d5af324ad799156bcc82b5e63d5af32ca9799554bcca2a5e64d52f32ea5799652bccaa95e6514af330a1799750bccd275e6653af3309d799c4cbccda65e6752af33895799d48bccfa35e6791af33e89799e44bcd0215e6516ae326b571925ab8c8ad5c65d62e32cb1719558b8ca2c5c64d62e330ad719756b8cd2a5c66552e330a9719a52b8cca95c67142e336a1719a50b8cea75c6713ae33e99719e4cb8d0235c68512e34089719758b4cb2c5a65562d328b1699856b4cd2a5a66552d336a5699a52b4cca95a67542d338a1699b50b4cea75a67d32d33c9969a048b4d0a35a6811ad34289699a56b0ccab586615ac338a9619b54b0cd2a586714ac336a5619d50b0ce285867d3ac33c9d61a04ab0d0a45868122c3428d619d54acce2a566754ab338a5599f50accf285667d3ab3409959a14aacd0a4566891ab33ea5519e52a8cfa8546813aa3429951a24aa8d1a45468922a3409d49a24ca4d0a65268d2a93449549a348a4d124526853a83469941a24ca0d2255068d2a83469141a44c9cd1a64e6912a73110103c040d0102c04090101c04050100c040101063f416fd053f412fd043f40efd033f40afd023f406fd08be420f907be41cf906be418f905be414f90bbd42cf50abd428f509bd424f508bd420f507bd434f10cbc430f10bbc43ced0ebb438ed0dbb43ee90f3a444e510b9440e512b8448e111b8444e1133744add123744ed91336456d51535452d51435456d11534452d116b3458cd15b345cc916b2458c9173145ac5173045ac12028774c19d30574c11d30374c09d30b72c29cb0972c21cb0772c19cb1070c3dc30e70c35c30c70c4dbb126ec45bb176cc59b3156cc65ab186ac6da31a68c7d9b1e66c759b2064c898b2162c91832360c8983275ec997b255eca173275cc9973285ac9d6b2958ca55b2954cf5de3bb7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage162 (q : ℕ) (lo : 1395783542 ≤ q) (hi : q < 1399977846) :
    Reach weight (range 132) 7 q :=
  certificate 1395783542 4194304 634 input162 (by decide +kernel) (by decide +kernel) q lo hi

private def input163 : ℕ := 0x430a56320149d7b8138995381388183611e95933132a163313e858b213c997311489572f124ae111057088b2b8247563f2041201830cfcc1847e60823f31029f18712f8c2897c6009bd30a49e98424f4c3117a6148bd30c3de98b1cf4c30e7a62c6bd3105de1892cf0c2167862c9bc30871d98138ecc29b76634c3b3205dd9912aecc89376618fba30a7dd1843ce8c19e74630eba31675d18a3ae8c71b74630dba32465d19032e8c89874654bba3285dd1942ce8c69f72650e393286dc99534e4c223706091b831885c18a42e0c4a1706390383267dc1923ee0c89f70654f3832a75c19838e0c0a66e6052b730e91b98448dcc1246e62d1b73108db98b44dcc8216e63d0b731c85b99340dcc9206e64103732e7db9953edccb9e6e658f3733475b9993adccc1d6e668db730c99b1834cd8c0a66c6212b630c95b18b48d8c5246c62523631091b18d46d8c5a36c64113631e89b18e44d8c6a26c64d0b632285b19640d8cc9e6c660f3633675b18254d4c0aa6a6054b5310a1a98750d4c3286a615435308a1a98350d4c5a76a6253b53109da9874ed4c9256a6452b532691a99148d4c8246a63d2353288da99346d4cb226a6610b533481a99940d4c1aa68605534300a9a18652d0c2a96860d4b4300a5a18950d0c3a8686154343169da18a4ed0c8a66864133432695a19348d0c8a4686511b432e89a19644d0caa2686690b433681a19a40d0ce9f686155b3306ad998156ccc02b6662153330ea9998654ccc2aa6662d4b3314a5998952ccc4296661d4b330ca5998d50ccc5a86663d3b331a9d99944cccc9a66665d2b332c9599954accca256665d23332c91999448cccc236665d1b333489999944cccc226666d0b333485999e3eccc0ae64601732306b591825ac8c0ad646016b230cb1918558c8c1ac64609632302b1918b56c8c52b646255b2310ad918756c8c32b64631532316a9918a54c8c729646314b2316a5919050c8c7a86464d3b23249d91914ec8cba66465933232a9991944cc8cca4646612323328d919c44c8cda26466913233a85919f40c8cf2064615731306b989805cc4c3ad626196b130ab589845ac4c1ad626096b1302b5898858c4c3ac6261963130ab1898c56c4c5ab626295b1320a9898f54c4c6aa626414b131ea5898e52c4c6a96264d431324a1899150c4c828626593b132a9d89944ec4c9a7626613313349589994ac4cd24626652313388d899b46c4cd236267513133889899f42c4cf216267d03133c8189875cc0c32e60611730306b981825cc0c0ae606256b0310b581875ac0c32d606156b0308b5818b58c0c52c60625630310b1818758c0c72b606355b0318ad818b56c0c8aa6064153031ea9818e54c0c6aa606494b0322a5819052c0c7a960651430326a1819250c0cba7606553b03289d81994cc0cd25606652b033691819a48c0cca4606751b03388d819b46c0cea26067d0b033c85818e5cbcc6ae5e63172f316b9798a5cbcc72d5e6356af318b5799058bcc7ac5e63962f31ab1799356bcc92b5e6455af320ad799754bccb2a5e65552f328a9799752bccb295e6554af328a5799850bccba85e6693af3329d79984ebccea65e67132f33699799d4abccea45e67d1af33c8d79a042bcc9ad5c6496ae32eb1719658b8caac5c65162e330ad719756b8cd2a5c66552e330a9719a52b8cca95c67142e336a1719d4eb8ce275c67d32e33c9971a146b8d0235c68512e32eb1699658b4caac5a65162d330ad699a54b4ccaa5a66d4ad334a5699952b4cea85a67142d336a1699d4eb4cfa65a6812ad3409169a146b4d0235a68512d334ad619956b0cc2b5867152c336a9619a54b0ce295866d4ac33aa1619f4eb0cf27586812ac3429161a048b0d0a35867552b338a9599d52accf285668532b3409959a14aacd1245668522b3448d599f52a8cf29546813aa3429951a24aa8d1a45468922a3409d49a24ca4d1a5526892a93469149a248a4d0a75068d3283449941a44aa0d1a5506953273489939a44a9cc4c04110103c040d0102c04090101c04050100c040101063f416fd053f412fd043f40efd033f40afd023f424f908be420f907be41cf906be418f905be42ef50b3d42af50a3d426f5093d422f5083d434f10cbc430f10bbc43eed0f3b43aed0e3b436ed103a43ee90f3a444e510b944ae11238446e1133744add123744ed91336456d51535452d51435456d11534452d116b3458cd15b345cc916b2458c9173145ac517b045cc12028874c1dd30674c15d30474c0dd30c72c2dcb0a72c25cb0872c1dcb1170c41c30f70c39c30d70c31c3136ec49bb176cc59b3156cc65ab1b68c69a31f66c799b1d66c85932064c898b2162c91832360c8983275ec997b285cc9d73265cca16b2958ca55b2954cf5de3bb7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage163 (q : ℕ) (lo : 1399977846 ≤ q) (hi : q < 1404172150) :
    Reach weight (range 132) 7 q :=
  certificate 1399977846 4194304 582 input163 (by decide +kernel) (by decide +kernel) q lo hi

private def input164 : ℕ := 0x5a362e0469b6adc4b186ad84fa658d04c275ecc46a862c84ca85ec4469a8e4451c521eba011a5cfc93287e4559bc24ccda90212fcc1887e60843f3021df98614f8c3897c61493d31631e98032f0c4977861cbbc30c5de1882af0c2957862ca3c31251e18728f0c7127863493c31a45e18e1ef0c59a76620d3b30e69d98b32ecc71876630c3b32055d99128ecc814766489bb31079d1853ce8c49d74634e3a31671d18d36e8c89a7463cd3a32461d1942ee8c0227262503931a7dc9933ae4c91d72648e3932e69c99832e4cb997260523830091c18446e0cb1e70654f3833075c19836e0c1a66e60533731095b9874adcc1a56e6092b730891b98746dcc6a26e63113732285b98f42dcc8206e658fb733079b99b38dcc4266c61d33630a99b1844cd8c1a66c6252b630c95b18c48d8c5246c6351b63168db18f44d8ca206c660fb633279b19c3ad8c1aa6a609535302a9a98054d4c2296a60d4b5302a5a98950d4c4286a61d43530ca1a98550d4c2286a6313b53129da9884ed4c7a66a6492b532691a99148d4c8246a6591b53288da99346d4cc216a66903533a7da99d3cd4c02b68615534304a9a18054d0c3a9686194b4308a5a18352d0c0a968625434310a1a18650d0c6276862d3b43149da1904cd0c7a66863933432891a19348d0c9246865d1b432c8da19446d0cc226865913433285a19b40d0cca068678fb4302b1998058ccc2ab6660d5b3304ad998156ccc52a66625533310a9998754ccc32a6662d4b3314a5998952ccc4296661d4b331ca1998d50ccc6286662d43331e9d998e4eccc6a76664d3333249999974acccb25666552b332895999648cccaa4666611b333489999944cccc22666710b333685999d40ccce2066609732302b991805cc8c1ad646056b2300b5918858c8c3ac6461963230ab1918358c8c12c64605632316ad918a56c8c42b6461d5b231ca9918d54c8c62a6462d532314a9918e52c8c6a9646314b2324a1918f50c8ca276464d3b23249d91914ec8cba66465933233095919948c8cc24646691b23328d919c44c8cfa06467903230cb989855cc4c22e6260d731310b589875ac4c32d626116b1306b589825ac4c52c6262163130eb1898658c4c6ab626315b1316ad898a56c4c7aa6263953131aa9899152c4c8296263d4b131ca5899350c4c9286264543132c9d89954ec4ca276266133133495899a48c4cca4626711b13368d899d44c4ce22626790b133e8189885cc0c3ae6061973030ab981845cc0c1ae606256b0310b581875ac0c32d606156b0308b5818b58c0c4ac6062163031cad818d56c0c62b60645530320a9818f54c0c929606454b0320a5818f52c0caa860651430326a1819250c0cba7606593b032a9d81944ec0cd26606653303369581994ac0ce246066d23033491819d46c0ce236067513033e85819e42c0c72e5e63572f318b9798e5abcc6ad5e6316af322b1799058bcc7ac5e63562f328ad799356bcc92b5e6455af32ea9799654bccaaa5e65152f32ea5799652bccaa95e6514af330a1799a4ebccca75e67532f33899799b4cbccea55e67922f33e8d799e46bcd0215e6596ae32ab571935ab8cbac5c65962e32ab1719458b8cc2b5c66952e332a9719b52b8cd295c6654ae33aa1719c50b8cda85c6753ae33e99719e4cb8d0245c6851ae3408d71a144b8cbac5a65962d32ab1699956b4cc2b5a66d52d334a9699954b4ce295a66d4ad334a5699c50b4cf275a6753ad3409569a048b4d0a35a6811ad34289699a56b0ccab5867152c336a9619d52b0ce295866d4ac33e9d619e4eb0d026586852ac3409561a148b0d024586891ac3428d619d54accea95667d42b33ca159a14cacd026566852ab3449159a246accfa9546794aa3409d51a24ca8d0a65468d2aa3449551a348a8d124546853a93409d49a24ca4d1a5526892a93469149a14ea0d1a6506893283489541a34aa0d2a64e69132731301044040f01034040b01024040701014040301004041afd063f416fd053f412fd043f40efd033f40afd093e422f9083e41ef9073e41af9063e42ef50b3d42af50a3d426f5093d422f50d3c432f10c3c43eed0f3b43aed0e3b440e90fba446e51139442e5133844ae11238446e113b744cdd12b7450d913b644cd915b5454d514b5456d11534452d1173345acd1633456cd173245ac9163245cc516b145ec11730480a01db0874c1dd30674c15d30474c31cb0b72c29cb0972c21cb0772c45c31070c3dc30e70c35c3146ec4dbb126ec5db3166cc55b31c68c6da31f66c799b1d66c85932064c898b2162c91832360c8983285ec9d7b265eca173275cc9973285aca5632956cf5de3bb7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage164 (q : ℕ) (lo : 1404172150 ≤ q) (hi : q < 1408366454) :
    Reach weight (range 132) 7 q :=
  certificate 1404172150 4194304 569 input164 (by decide +kernel) (by decide +kernel) q lo hi

private def input165 : ℕ := 0x320d9d88a4cadd8993eadd09d46b5b08458b9989354c1889e50b9788a2324838f924594c3234aa090e5f0093297e45983e234d5c92366e094b06e41443f30421f9820cfcc2057e60083e30839f18718f8c20c7c62053e30e25f1802af4c1937a6049bd30249e98622f4c2917a62073d31235e98a18f4c29878600c3c30e59e1862af0c59478620a3c30e51e18f20f0c7107861ce3b3126dd98636ecc51a76620d3b31665d98932ecc69876640bbb31c5dd98f2aecc89476618fba3067dd1883ce8c31e74638dba31a6dd19132e8c81974654bba32a59d18442e4c0a172640fb931e7dc98e3ee4c89e7264ceb932c71c99338e4cb9b72658db932a6dc9804ae0c1a47060523830091c18346e0c4a27062113830e89c18c42e0c52170654fb832c79c1983ae0cc1b7061133730699b9814cdcc0266e6192b730895b98948dcc4246e6291b731c89b99240dccc1f6e66ce373029db1804ed8c3a66c61533630899b18b4ad8c6246c62d23631091b19144d8c7a26c63913632485b19a3ed8cc9f6c660fb633279b19c3ad8cd9d6c611535304a9a98154d4c2a96a6114b5304a5a98052d4c4a86a6154353169da98a4ed4c4a76a64133531e99a98e4cd4c9a56a6452b532691a99148d4cba36a6551b53288da99744d4caa26a66903533a7da98056d0c32a68611534306a9a18254d0c0aa6860153430ca5a18452d0c1a9686054b4310a1a18750d0c727686313b43169da18a4ed0c9266864133431e99a1934ad0c8a56864d23432e8da19646d0caa3686511b433089a19942d0c1ac66609633302b1998756ccc32b666155b3306ad998256ccc5aa66629533310a9998754ccc32a6662d4b3314a5998952ccc4296663943331aa199914eccc8276663d3b332a9999944ccccba5666592b332e91999548cccc236666913333289999c42cccda166675033306b991825cc8c0ae6460173230ab591845ac8c1ad646096b2302b5918858c8c3ac6461963230ab1918458c8c1ac6462d5b2314ad918856c8c3ab6463953231aa9918c54c8c7a9646394b231aa5918c52c8ca276464d3b23249d91984cc8cba6646593323329591984ac8cd24646652323368d919a46c8ce226466d13233c85919d42c8cfa06461d73130cb989845cc4c12e626216b130eb589865ac4c2ad626116b1306b5898b58c4c52c62625631310b1898758c4c32c626395b131aad898c56c4c5ab626295b1320a9898f54c4c6aa626494b1322a5899052c4c7a962651431326a1899250c4c8a86265d3b132c9d89954ec4ca27626653313309989994ac4cda46266923133291899c46c4cda36267513133e85899e42c4c4ae6061973030ab981845cc0c52d606256b0310b581875ac0c32d60631630316b1818a58c0c4ac6062163031cad818c56c0c92a60645530320a9818f54c0c9a9606494b0322a5819052c0c7a96065943032aa1819450c0c9a86065d3b032c9d81954ec0cd266066533033695819c48c0cda46066923033a8d819c46c0cf226067513033e85819e42c0c72e5e63572f318b979905abcc7ad5e6396af31ab5798c5abcc92c5e64562f320b1798f58bcca2b5e64d5af324ad799754bccb2a5e65552f328a9799752bccb295e6554af332a1799850bccd275e6653af33a99799c4cbccf255e6752af33e91799e48bccfa35e6791af3408579965ab8caad5c6516ae326b5719758b8cb2c5c65562e330ad719a54b8ccaa5c66d4ae334a5719952b8cea85c67142e336a1719d4eb8cfa65c68122e3428d71a046b8d0a25c66162d32eb1699658b4cd2b5a6655ad330ad699b54b4cd2a5a66552d338a5699b52b4cd295a67542d338a1699f4eb4cf275a6812ad3409169a146b4cd2b586655ac33aa9619c54b0cdaa586754ac338a5619b52b0cf285867542c33e9d619e4eb0d026586852ac3409561a148b0d024586891ac33aa9599e52accfa85667942b3429959a04cacd1255668922b3448d599f52a8cf29546853aa3409d51a24ca8d1a5546892aa3469151a248a8d028526853a93409d49a24ca4d1a55268d2293449d41a14ea0d1a6506912a834a9939a44c9cc54041301044040f01034040b01024040701014040301004041cfd06bf418fd05bf414fd04bf410fd03bf40cfd09be424f908be420f907be41cf906be418f90bbd42cf50abd428f509bd424f50dbc434f10cbc430f10fbb43ced0ebb438ed103a446e51139442e5133844ae11238446e113b744cdd143644ed915b5454d514b5458d115b4454d114b445ccd16b3458cd15b345cc916b245ec5173145ec12028176c01db0874c1dd30674c15d30474c35cb0c72c2dcb0a72c25cb0872c45c31070c3dc30e70c35c3146ec4dbb126ec5db3166cc55b31a6ac71a31b68c819b1f66c799b2164c8d8b2262c91832360ca17b275ec997b285cc9d73265cca5632956cf5de3bb7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage165 (q : ℕ) (lo : 1408366454 ≤ q) (hi : q < 1412560758) :
    Reach weight (range 132) 7 q :=
  certificate 1408366454 4194304 589 input165 (by decide +kernel) (by decide +kernel) q lo hi

private def input166 : ℕ := 0x51164f44f1f5cdc41a866d0472662cc4da462c8432d5ec4462d5cc4522856c04f218843993f22ccde11768ec942d7249d8b720022018216fcc2077e6047be30439f1841af8c10d7c62063e3142df1812af4c0947a6208bd31639e98b1af4c31878608c3c3125de18b2af0c5947863c8bc31e41e1823aecc39c76628cbb31c61d9922aecc89576640abb30c7dd1863ce8c71c7463cdba31c6dd18d36e8c91a7464ccba32a5dd18344e4c022726210b931c79c99638e4ca9c7264ce3932e6dc99536e4cc1a7265cd3933065c9804ae0c224706092383068dc18e42e0cc1d70664e3830899b9834cdcc0a66e60133731095b9844adcc4a46e61d2373188db98e44dcc8a16e6410b732681b99240dccc1e6e66ceb733475b9834ed8c1276c6013b631299b1854cd8c5256c6252b631095b18b48d8c5246c64513632089b18f44d8c7226c6510b632881b19a3ed8cc9f6c668f3633279b19c3ad8c02b6a615535308a9a98354d4c0aa6a6194b530aa5a98452d4c1a96a6094b5312a1a98850d4c2a86a6313b53169da98a4ed4c7a66a63933532891a99348d4caa36a6511b533285a98256d0c0ab6861953430aa9a18354d0c0aa686214b430ca5a18552d0c2296860d4b4316a1a18a50d0c4286862d3b432499a1904cd0c7a66864d2b432495a19648d0ca246865d1b432a8da19844d0cd2168671034308b1998358ccc12c66605633310ad998756ccc32b666155b3308ad998b54ccc52a66625533310a9998c52ccc5a9666254b331ca1998d50ccc628666493b33209d998f4ecccb266665133332c95999848cccb24666651b33308d999a44cccca2666750b333885999b42ccc22e6460d732304b991815cc8c02e646196b230ab591835ac8c12d646056b2300b5918958c8c42c6461963230ab1918458c8c5ab646295b231ca9918d54c8c62a6463d4b231ca5918d52c8c9a864649432320a191964ec8caa7646513b23269d91984cc8cba6646652b233491919948c8ce236466d1b23348d919d44c8ce226466d13233e85919e42c8cfa064679032310b989875cc4c2ae62611731306b989895ac4c42d6261d6b130cb589855ac4c22d6262d631314b1898958c4c42c6261d63131cad898d56c4c92a62645531320a9898f54c4c72a626494b1322a5899052c4ca286264d431324a189974ec4cb27626553b13289d89994cc4cc266266d2b13349589994ac4ce246266923133a8d899c46c4cda36267513133e85899e42c4c4ae6062173030eb981865cc0c2ae6062d6b0314b581895ac0c42d6061d6b030cb5818c58c0c5ac60629630320ad818f56c0c72b606355b0326a9819254c0c8aa6064153031ea9819352c0c929606454b032ca1819550c0ca286064d43032e9d81964ec0caa76066933033299819c4ac0cda5606692b033891819b48c0cea3606711b033e89819e44c0cfa16063d72f31cb9798d5cbcc62e5e6416af31eb5798e5abcc6ad5e64962f322b1798f58bccaab5e6515af326ad799256bccbaa5e65952f32aa9799454bccba95e6594af332a1799850bccda75e6693af3329d799d4cbcce265e67d2af33c95799f48bccf245e67d1af33c8d79a042bccbad5c6596ae32ab571945ab8c9ad5c65d62e32cb1719558b8ccab5c6615ae336a9719a54b8ccaa5c6714ae336a5719a52b8cea85c67142e336a1719e4eb8cea75c6812ae3409171a146b8d0235c68512e330b1699758b4cd2b5a6655ad330ad699c54b4cdaa5a66952d338a5699b52b4cea85a67142d33e9d699e4eb4d0255a68522d3409169a146b4cdab586695ac332ad619d54b0ce2a5866d52c33aa5619c52b0cfa85867942c33e9d619e4eb0d026586852ac3409561a148b0d1235867952b33aa9599f52accf295667d42b33ca159a14cacd1255668922b3448d599f52a8cf295468142a3429d51a04ea8d1265468d2aa3449551a348a8d028526853a93409d49a24ca4d1a55268d2293449d41a44ca0d1a6506912a834a9939a44c9cc5c04150104c04110103c040d0102c04090101c04050100c040101073f41afd063f416fd053f412fd043f40efd033f426f9093e422f9083e41ef9073e41af90bbd42cf50abd428f509bd424f50dbc434f10cbc430f10fbb43ced0ebb442e9103a446e5113944ce112b8448e111b844edd1337450d913b6456d51535452d51634456d1153445ccd16b3458cd15b345cc916b245ec5173145ec12028276c05db0076c29d30974c21d30774c19d30574c35cb0c72c2dcb0a72c25cb1170c41c30f70c39c3146ec4dbb126ec5db3166cc69ab1c68c6da32066c7d9b1e66c85932362c898b2460c8d83285ec9d7b265eca173275cca5632a56cf5de3bb7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage166 (q : ℕ) (lo : 1412560758 ≤ q) (hi : q < 1416755062) :
    Reach weight (range 132) 7 q :=
  certificate 1412560758 4194304 569 input166 (by decide +kernel) (by decide +kernel) q lo hi

private def input167 : ℕ := 0xa36d1c89550bda0995504810e7c604abd31239e98a1af4c4977861cbbc3146dd98f36e8c81a7464ccba32a5dd18144e4c2a172644f3932e6dc99436e4c72170650f3833075c1884adcc4a36e6410b731e85b9993cdcc3a66c62d2b631691b18d46d8c6236c6550b632a81b19c3ad8c12a6a60553530ca5a98b4ed4c8a66a65123533089a99a42d4cd206a6055b430ca9a18554d0c1aa68605534310a5a18a50d0c6a76864133432a95a19448d0cca168611633302b1998a54ccc629666294b3312a599964ccccc236660573230cb591855ac8c0ad6462563230eb1918e54c8c6aa64631532322a191964ec8c9a7646652b233a89919b44c8cfa064679032310b989865cc4c22e626256b1310b589855ac4c5ac62629631310b1898e56c4c92a6264553131ea9899152c4c82962655431328a189974ec4caa76266933133695899c48c4cd246267513133e85899e42c4c4ae6062173030eb981865cc0c5ad606296b0312b581885ac0c3ad60631630316b1819056c0c7ab606395b031aad819354c0c8aa60641530324a5819152c0cba8606594303309d81974ec0cca6606712b033695819d46c0cf226063d72f31cb9798d5cbcc82d5e6396af31ab5799258bcc8ac5e63d62f328ad799356bccbaa5e65552f330a5799752bccca85e66142f3349d799e4abccfa45e67d1af3408579975ab8cb2d5c65d62e32cb1719956b8cdaa5c66952e332a9719c52b8cda95c67542e338a1719e4eb8d0255c68122e3428d719858b4cd2b5a6655ad338a9699a54b4cda95a67d3ad3429169a146b4cdab5867152c336a9619d52b0cf28586852ac3448d619e54accfa9566794ab3429959a24aacd1245667d4aa340a151a04ea8d1a55468d22a340a149a14ea4d1a6526893293489549a348a4d127506913283469941a44aa0d2a64e69132731701054041301044040f01034040b01024040701014040301073f41afd063f416fd053f412fd043f40efd09be424f908be420f907be41cf906be42ef50b3d42af50a3d426f50e3c436f10d3c432f10c3c43eed0f3b43aed10ba440e911b9444e5133844ae1123844edd1337450d913b6456d51535452d51634456d1153445ccd16b3458cd173245ac917b145ec12028276c05db0076c29d30974c21d30774c19d30d72c31cb0b72c29cb0972c45c31070c3dc30e70c51bb136ec49bb176cc59b31a6ac71a32066c7d9b1e66c85932362c898b2460c8d83285ec9d7b265eca173275cca5632a56cf5de3bb7
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage167 (q : ℕ) (lo : 1416755062 ≤ q) (hi : q < 1417710524) :
    Reach weight (range 132) 7 q :=
  certificate 1416755062 955462 319 input167 (by decide +kernel) (by decide +kernel) q lo hi

set_option maxHeartbeats 3000000 in
private theorem group0 (q : ℕ) (lo : 1232205686 ≤ q) (hi : q < 1282537334) :
    Reach weight (range 132) 7 q := by
  by_cases h123 : q < 1236399990
  · exact coverage123 q (by omega) h123
  by_cases h124 : q < 1240594294
  · exact coverage124 q (by omega) h124
  by_cases h125 : q < 1244788598
  · exact coverage125 q (by omega) h125
  by_cases h126 : q < 1248982902
  · exact coverage126 q (by omega) h126
  by_cases h127 : q < 1253177206
  · exact coverage127 q (by omega) h127
  by_cases h128 : q < 1257371510
  · exact coverage128 q (by omega) h128
  by_cases h129 : q < 1261565814
  · exact coverage129 q (by omega) h129
  by_cases h130 : q < 1265760118
  · exact coverage130 q (by omega) h130
  by_cases h131 : q < 1269954422
  · exact coverage131 q (by omega) h131
  by_cases h132 : q < 1274148726
  · exact coverage132 q (by omega) h132
  by_cases h133 : q < 1278343030
  · exact coverage133 q (by omega) h133
  exact coverage134 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group1 (q : ℕ) (lo : 1282537334 ≤ q) (hi : q < 1332868982) :
    Reach weight (range 132) 7 q := by
  by_cases h135 : q < 1286731638
  · exact coverage135 q (by omega) h135
  by_cases h136 : q < 1290925942
  · exact coverage136 q (by omega) h136
  by_cases h137 : q < 1295120246
  · exact coverage137 q (by omega) h137
  by_cases h138 : q < 1299314550
  · exact coverage138 q (by omega) h138
  by_cases h139 : q < 1303508854
  · exact coverage139 q (by omega) h139
  by_cases h140 : q < 1307703158
  · exact coverage140 q (by omega) h140
  by_cases h141 : q < 1311897462
  · exact coverage141 q (by omega) h141
  by_cases h142 : q < 1316091766
  · exact coverage142 q (by omega) h142
  by_cases h143 : q < 1320286070
  · exact coverage143 q (by omega) h143
  by_cases h144 : q < 1324480374
  · exact coverage144 q (by omega) h144
  by_cases h145 : q < 1328674678
  · exact coverage145 q (by omega) h145
  exact coverage146 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group2 (q : ℕ) (lo : 1332868982 ≤ q) (hi : q < 1383200630) :
    Reach weight (range 132) 7 q := by
  by_cases h147 : q < 1337063286
  · exact coverage147 q (by omega) h147
  by_cases h148 : q < 1341257590
  · exact coverage148 q (by omega) h148
  by_cases h149 : q < 1345451894
  · exact coverage149 q (by omega) h149
  by_cases h150 : q < 1349646198
  · exact coverage150 q (by omega) h150
  by_cases h151 : q < 1353840502
  · exact coverage151 q (by omega) h151
  by_cases h152 : q < 1358034806
  · exact coverage152 q (by omega) h152
  by_cases h153 : q < 1362229110
  · exact coverage153 q (by omega) h153
  by_cases h154 : q < 1366423414
  · exact coverage154 q (by omega) h154
  by_cases h155 : q < 1370617718
  · exact coverage155 q (by omega) h155
  by_cases h156 : q < 1374812022
  · exact coverage156 q (by omega) h156
  by_cases h157 : q < 1379006326
  · exact coverage157 q (by omega) h157
  exact coverage158 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem group3 (q : ℕ) (lo : 1383200630 ≤ q) (hi : q < 1417710524) :
    Reach weight (range 132) 7 q := by
  by_cases h159 : q < 1387394934
  · exact coverage159 q (by omega) h159
  by_cases h160 : q < 1391589238
  · exact coverage160 q (by omega) h160
  by_cases h161 : q < 1395783542
  · exact coverage161 q (by omega) h161
  by_cases h162 : q < 1399977846
  · exact coverage162 q (by omega) h162
  by_cases h163 : q < 1404172150
  · exact coverage163 q (by omega) h163
  by_cases h164 : q < 1408366454
  · exact coverage164 q (by omega) h164
  by_cases h165 : q < 1412560758
  · exact coverage165 q (by omega) h165
  by_cases h166 : q < 1416755062
  · exact coverage166 q (by omega) h166
  exact coverage167 q (by omega) hi

set_option maxHeartbeats 3000000 in
private theorem covered (q : ℕ) (lo : 1232205686 ≤ q) (hi : q < 1417710524) :
    Reach weight (range 132) 7 q := by
  by_cases h0 : q < 1282537334
  · exact group0 q (by omega) h0
  by_cases h1 : q < 1332868982
  · exact group1 q (by omega) h1
  by_cases h2 : q < 1383200630
  · exact group2 q (by omega) h2
  exact group3 q (by omega) hi

end Tail88
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro q lo hi
  exact Tail88.public_of_index q (by omega) (Tail88.covered q lo hi)
