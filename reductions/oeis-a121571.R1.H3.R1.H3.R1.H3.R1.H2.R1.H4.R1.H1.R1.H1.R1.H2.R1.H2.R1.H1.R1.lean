import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq

namespace FourthQuotientCount
open Finset

private def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

private theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

private theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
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

private theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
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

private theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount
namespace FourthQuotientCount
open Finset

private def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

private def trim (v cap : ℕ) : ℕ := if v.log2 ≤ cap then v else v % (1 <<< (cap+1))

private theorem trim_bit (v cap q : ℕ) (le : q ≤ cap) : (trim v cap).testBit q = v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, show q < cap+1 by omega]

private def newCell (cap d : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => lookup old 0
  | k+1 => if d ≤ cap then lookup old (k+1) ||| ((trim (lookup old k) (cap-d)) <<< d)
            else lookup old (k+1)

private def advance (C H d : ℕ) (old : List ℕ) : List ℕ :=
  (List.range (C+1)).map (newCell H d old)

private def ExactRows (w : ℕ → ℕ) (P : Finset ℕ) (C H : ℕ) (old : List ℕ) : Prop :=
  ∀ k q, k ≤ C → q ≤ H → ((lookup old k).testBit q = true ↔ Reach w P k q)

private theorem start_exact (w : ℕ → ℕ) (C H : ℕ) : ExactRows w ∅ C H [1] := by
  intro k q _ _
  cases k with
  | zero => simp [lookup,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k =>
    simp only [lookup, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨s,sub,sz,_⟩
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz

private theorem advance_exact {w : ℕ → ℕ} {P : Finset ℕ} {C H p : ℕ} {old : List ℕ}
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
private def strictRows {α : Type} : List ℕ → (List ℕ → α) → α
  | [], done => done []
  | v::tail, done => match v with
    | 0 => strictRows tail (fun rest => done (0::rest))
    | pred+1 => strictRows tail (fun rest => done ((pred+1)::rest))

private theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

private def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

private theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

private def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

private theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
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

private def recMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 4294967296 * recMask n + 1

private def digitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digitCount n (x >>> 32) + if x.testBit 0 then 1 else 0

private def fastMask (n : ℕ) : ℕ := ((1 <<< (32*n))-1) / 4294967295

private theorem recMask_id (n : ℕ) : 4294967295 * recMask n + 1 = 4294967296 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recMask, pow_succ, ← ih]; omega

private theorem fastMask_eq (n : ℕ) : fastMask n = recMask n := by
  have p : (2:ℕ)^(32*n) = 4294967296^n := by rw [pow_mul]; rfl
  rw [fastMask,Nat.shiftLeft_eq,one_mul,p,← recMask_id]
  omega

private theorem digitCount_le (n x : ℕ) : digitCount n x ≤ n := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih => have bound := ih (x>>>32); rw [digitCount]; split <;> omega

set_option maxRecDepth 3000 in
private theorem column (n x : ℕ) (lim : n < 4294967295) :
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

private def fastCount (n x : ℕ) : ℕ :=
  let mask := fastMask n
  ∑ i ∈ Finset.range 32, ((x >>> i) &&& mask) % 4294967295

private theorem digitSum (n x : ℕ) :
    ∑ i ∈ Finset.range 32, digitCount n (x >>> i) =
    ∑ j ∈ Finset.range (32*n), (if x.testBit j then 1 else 0 : ℕ) := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih =>
    have s (i : ℕ) : (x>>>i)>>>32 = (x>>>32)>>>i := by rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm i 32]
    simp only [digitCount,s,Finset.sum_add_distrib, Nat.testBit_shiftRight,Nat.add_zero,ih]
    have size : 32*(n+1)=32+32*n := by omega
    rw [size, Finset.sum_range_add, Nat.add_comm]

private theorem fastCount_spec (n x : ℕ) (lim : n < 4294967295) :
    fastCount n x = ∑ q ∈ Finset.range (32*n), (if x.testBit q then 1 else 0 : ℕ) := by
  simp only [fastCount,fastMask_eq,column n _ lim]
  exact digitSum n x

end FourthPop


namespace FourthAssembly
open Finset

private def missing (v len : ℕ) : ℕ := (v % (1 <<< len)) ^^^ ((1 <<< len)-1)

private theorem bit_missing (v len i : ℕ) : (missing v len).testBit i =
    (decide (i<len) && !(v.testBit i)) := by
  simp only [missing,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : i<len <;> cases v.testBit i <;> simp [h]

private theorem missing_count (v l n : ℕ) (enough : l ≤ 32*n) (small:n<4294967295) :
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

private def sumN (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

private def countBits (n x : Nat) : Nat :=
  let m := ((1 <<< (32*n))-1)/4294967295
  sumN 32 (fun i => ((x >>> i) &&& m) % 4294967295)

private def missing (v l : Nat) := (v % (1 <<< l)) ^^^ ((1 <<< l)-1)


private theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem bits_eq (n x : ℕ) : countBits n x=FourthPop.fastCount n x := by
  simp [countBits,FourthPop.fastCount,FourthPop.fastMask,sumN_eq]


end FourthNative
namespace FourthPaged

universe u

private def forceNat {β : Type u} (x : Nat) (cont : Nat → β) : β :=
  match x with | 0 => cont 0 | n+1 => cont (n+1)


private def strictSum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x::xs, acc => forceNat (acc+f x) (fun value => strictSum f xs value)


@[simp] private theorem forceNat_eq {β : Type u} (x : ℕ) (cont : ℕ → β) : forceNat x cont = cont x := by
  cases x <;> rfl



private theorem strictSum_eq (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
    strictSum f xs acc = acc+(xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp [strictSum]
  | cons x xs ih => simp [strictSum,ih,Nat.add_assoc]




private def denseCell (w : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => FourthQuotientCount.lookup old 0
  | k+1 => FourthQuotientCount.lookup old (k+1) ||| (FourthQuotientCount.lookup old k <<< w)

private def denseUp (C w : ℕ) (old : List ℕ) := (List.range (C+1)).map (denseCell w old)

private def dense (C : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => denseUp C w (dense C ws)


private def limited (C H : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => FourthQuotientCount.advance C H w (limited C H ws)

private theorem dense_limited (C H : ℕ) (ws : List ℕ) (k q : ℕ) (hk:k ≤ C) (hq:q ≤ H) :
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

private structure Window where
  offset : Nat
  bits : Nat

private def empty : Window := ⟨0,0⟩
private def expanded (x : Window) := x.bits <<< x.offset

private def trim (x n : Nat) : Nat := if x >>> n = 0 then x else x % (1 <<< n)

private def crop (x : Window) (hi : Nat) : Window := ⟨x.offset, trim x.bits (hi-x.offset)⟩

private def shift (x : Window) (w : Nat) : Window := ⟨x.offset+w,x.bits⟩

private def union (x y : Window) : Window :=
  if x.bits=0 then y else if y.bits=0 then x else
  let lo := min x.offset y.offset
  ⟨lo,(x.bits <<< (x.offset-lo)) ||| (y.bits <<< (y.offset-lo))⟩

private def row (xs : List Window) (k : Nat) := xs[k]?.getD empty
private def limit (xs : List Nat) (k : Nat) := xs[k]?.getD 0

private def before (C w : Nat) (after : List Nat) :=
  (List.range (C+1)).map fun k => max (limit after k) (limit after (k+1)-w)

private def next (w : Nat) (old : List Window) (after : List Nat) : Nat → Window
  | 0 => crop (row old 0) (limit after 0)
  | k+1 =>
    let hi := limit after (k+1)
    union (crop (row old (k+1)) hi) (crop (shift (row old k) w) hi)

private def run (C : Nat) : List Nat → List Nat → List Window
  | [], _ => [⟨0,1⟩]
  | w::ws, after =>
    let old := run C ws (before C w after)
    (List.range (C+1)).map (next w old after)

private def need (n k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,z)::xs => if j=k then max (n-z) (need n k xs) else need n k xs

private def needs (n C : Nat) (opts : List (Nat × Nat)) := (List.range (C+1)).map fun k => need n k opts

private def merged (pg : List Window) : List (Nat × Nat) → Window
  | [] => empty
  | (k,z)::xs => union (shift (row pg k) z) (merged pg xs)

private def missingCount (w : Window) (n : Nat) :=
  let l := n-w.offset
  min n w.offset + FourthNative.countBits ((l+31)/32) (FourthNative.missing w.bits l)

private def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  let pg := run C ws (needs n C opts)
  missingCount (merged pg opts) n

private def forceNats {β : Type} : List Nat → List Nat → (List Nat → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x (fun v => forceNats xs (v::acc) cont)

private def forceWindows {β : Type} : List Window → List Window → (List Window → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x.offset (fun lo => FourthPaged.forceNat x.bits
      (fun bits => forceWindows xs (⟨lo,bits⟩::acc) cont))

private def strictRun {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, cont => cont [⟨0,1⟩]
  | w::ws, after, cont =>
    forceNats (before C w after) [] (fun prev => strictRun C ws prev (fun old =>
      forceWindows ((List.range (C+1)).map (next w old after)) [] cont))

private def strictCount (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => strictRun C ws after
    (fun pg => forceWindows [merged pg opts] [] (fun xs => missingCount (row xs 0) n)))

private def picks (r : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,e)::xs =>
    if (k+e)%240 = r then (k,(k+e)/240)::picks r xs else picks r xs

private def lower (infty : Nat) (xs : List Nat) (k : Nat) := xs[k]?.getD infty

private def lowerNext (infty C w : Nat) (xs : List Nat) := (List.range (C+1)).map fun k =>
  match k with
  | 0 => lower infty xs 0
  | i+1 => min (lower infty xs (i+1)) (lower infty xs i + w)

private def lowers (infty C : Nat) : List Nat → List Nat
  | [] => [0]
  | w::ws => lowerNext infty C w (lowers infty C ws)

end FourthWindow


namespace FourthWindow

@[simp] private theorem expand_empty : expanded empty = 0 := rfl
@[simp] private theorem expand_shift (x : Window) (w : ℕ) : expanded (shift x w) = expanded x <<< w := by
  simp [expanded,shift,Nat.shiftLeft_add]

@[simp] private theorem expand_union (x y : Window) : expanded (union x y) = expanded x ||| expanded y := by
  by_cases zeroX : x.bits=0
  · simp [union,zeroX,expanded]
  by_cases zeroY : y.bits=0
  · simp [union,zeroX,zeroY,expanded]
  simp only [union,zeroX,zeroY,if_false,expanded,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add]
  have a : x.offset - min x.offset y.offset + min x.offset y.offset = x.offset := Nat.sub_add_cancel (min_le_left ..)
  have b : y.offset - min x.offset y.offset + min x.offset y.offset = y.offset := Nat.sub_add_cancel (min_le_right ..)
  rw [a,b]

private theorem trim_bit (x n q : ℕ) (h : q < n) : (trim x n).testBit q = x.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,h]

private theorem crop_bit (x : Window) (n q : ℕ) (h : q < n) : (expanded (crop x n)).testBit q = (expanded x).testBit q := by
  simp only [expanded,crop,Nat.testBit_shiftLeft]
  by_cases b : x.offset ≤ q
  · simp [b, trim_bit x.bits (n-x.offset) (q-x.offset) (by omega)]
  · simp [b]

private theorem before_get (c w : ℕ) (after : List ℕ) (k : ℕ) (hk : k ≤ c) :
    limit (before c w after) k = max (limit after k) (limit after (k+1)-w) := by
  have h : k < c+1 := by omega
  simp [limit,before,List.getElem?_range h]

private theorem run_correct (c d : ℕ) (ws : List ℕ) (after : List ℕ) (k q : ℕ)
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

private theorem forceNats_eq {β : Type} (xs acc : List ℕ) (cont : List ℕ → β) :
    forceNats xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceNats]
  | cons x xs ih => simp [forceNats,ih,List.append_assoc]

private theorem forceWindows_eq {β : Type} (xs acc : List Window) (cont : List Window → β) :
    forceWindows xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceWindows]
  | cons x xs ih => simp [forceWindows,ih,List.append_assoc]

private theorem strictRun_eq {β : Type} (C : ℕ) (ws : List ℕ) (after : List ℕ) (cont : List Window → β) :
    strictRun C ws after cont = cont (run C ws after) := by
  induction ws generalizing after cont with
  | nil => rfl
  | cons w ws ih => simp [strictRun,run,forceNats_eq,forceWindows_eq,ih]

private theorem strictCount_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) :
    strictCount n c ws opts = count n c ws opts := by
  simp [strictCount,count,forceNats_eq,strictRun_eq,forceWindows_eq,row]

end FourthWindow


namespace FourthWinFast
open FourthWindow

private def crop {β : Type} (w : Window) (n : Nat) (ret : Window → β) : β :=
  match w with
  | ⟨lo,x⟩ =>
    if n ≤ lo then ret ⟨lo,0⟩ else
    let width := n-lo
    if x >>> width = 0 then ret ⟨lo,x⟩ else
    FourthPaged.forceNat (x &&& ((1 <<< width)-1)) (fun v => ret ⟨lo,v⟩)

private def unite {β : Type} (a b : Window) (ret : Window → β) : β :=
  match a,b with
  | ⟨s,x⟩,⟨t,y⟩ =>
    if x=0 then ret ⟨t,y⟩ else if y=0 then ret ⟨s,x⟩ else
    if s ≤ t then FourthPaged.forceNat (x ||| (y <<< (t-s))) (fun z => ret ⟨s,z⟩)
    else FourthPaged.forceNat ((x <<< (s-t)) ||| y) (fun z => ret ⟨t,z⟩)

private def cell {β : Type} (w : Nat) (old : List Window) (after : List Nat) : Nat → (Window → β) → β
  | 0, ret => crop (row old 0) (limit after 0) ret
  | k+1, ret =>
    let hi := limit after (k+1)
    crop (row old (k+1)) hi (fun x => crop (shift (row old k) w) hi (fun y => unite x y ret))

private def build {β : Type} (w : Nat) (old : List Window) (after : List Nat) : List Nat → List Window → (List Window → β) → β
  | [], acc, ret => ret acc.reverse
  | i::is, acc, ret => cell w old after i (fun a => build w old after is (a::acc) ret)

private def table {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret [⟨0,1⟩]
  | w::ws, after, ret => forceNats (before C w after) [] (fun prev => table C ws prev (fun old => build w old after (List.range (C+1)) [] ret))

private def pop (len x : Nat) :=
  FourthPaged.forceNat (FourthNative.missing x len) (fun holes =>
    FourthPaged.forceNat (((1 <<< (32*((len+31)/32)))-1)/4294967295) (fun mask =>
      FourthPaged.strictSum (fun i => ((holes >>> i) &&& mask) % 4294967295) (List.range 32) 0))

private def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => table C ws after (fun pg =>
    forceWindows [merged pg opts] [] (fun xs =>
      let a := row xs 0
      min n a.offset + pop (n-a.offset) a.bits)))

end FourthWinFast


namespace FourthWinFast
open FourthWindow

private theorem trim_zero (x : ℕ) : trim x 0 = 0 := by
  by_cases h : x=0 <;> simp [trim,h,Nat.mod_one]

@[simp] private theorem crop_eq {β : Type} (a : Window) (n : ℕ) (ret : Window → β) : crop a n ret = ret (FourthWindow.crop a n) := by
  obtain ⟨lo,x⟩ := a
  by_cases h : n ≤ lo
  · simp [crop,FourthWindow.crop,h,Nat.sub_eq_zero_of_le h,trim_zero]
  · by_cases t : x >>> (n-lo) = 0
    · simp [crop,FourthWindow.crop,trim,h,t]
    · simp [crop,FourthWindow.crop,trim,h,t,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

@[simp] private theorem unite_eq {β : Type} (a b : Window) (ret : Window → β) : unite a b ret = ret (union a b) := by
  obtain ⟨s,x⟩ := a; obtain ⟨t,y⟩ := b
  by_cases l : x=0
  · simp [unite,union,l]
  by_cases r : y=0
  · simp [unite,union,l,r]
  by_cases eq : s ≤ t
  · simp [unite,union,l,r,eq,min_eq_left eq]
  · simp [unite,union,l,r,eq,min_eq_right (by omega : t ≤ s)]

@[simp] private theorem cell_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (k : ℕ) (ret : Window → β) :
    cell w old after k ret = ret (next w old after k) := by
  cases k <;> simp [cell,next]

private theorem build_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (inds : List ℕ) (acc : List Window) (ret : List Window → β) :
    build w old after inds acc ret = ret (acc.reverse ++ inds.map (next w old after)) := by
  induction inds generalizing acc with
  | nil => simp [build]
  | cons i is ih => simp [build,ih,List.append_assoc]

private theorem table_eq {β : Type} (c : ℕ) (ws after : List ℕ) (ret : List Window → β) :
    table c ws after ret = ret (run c ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [table,run,forceNats_eq,ih,build_eq]

private theorem pop_eq (l x : ℕ) : pop l x = FourthNative.countBits ((l+31)/32) (FourthNative.missing x l) := by
  simp [pop,FourthNative.countBits,FourthNative.sumN,FourthPaged.strictSum_eq]

private theorem count_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) : count n c ws opts = FourthWindow.strictCount n c ws opts := by
  simp [count,FourthWindow.strictCount_eq,FourthWindow.count,forceNats_eq,table_eq,forceWindows_eq,row,pop_eq,missingCount]

end FourthWinFast

namespace FourthWindow
open Finset

private def rawMerge (v : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,z)::xs => (v k <<< z) ||| rawMerge v xs

private theorem need_member (n k z : ℕ) (opts : List (ℕ × ℕ)) (mem : (k,z) ∈ opts) : n-z ≤ need n k opts := by
  induction opts with
  | nil => simp at mem
  | cons o os ih =>
    obtain ⟨j,e⟩ := o
    simp only [List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | mem
    · simp [need]
    · by_cases h : j=k <;> simp [need,h,ih mem]

private theorem need_get (n c k : ℕ) (opts : List (ℕ × ℕ)) (hc : k ≤ c) : limit (needs n c opts) k = need n k opts := by
  have h : k < c+1 := by omega
  simp [limit,needs,List.getElem?_range h]

private theorem merged_bit (pg : List Window) (v : ℕ → ℕ) (opts : List (ℕ × ℕ)) (n q : ℕ) (bound : q < n)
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

private theorem run_merged (c d n q : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (bound : q < n) (cd : c ≤ d)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) :
    (expanded (merged (run c ws (needs n c opts)) opts)).testBit q =
      (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense d ws)) opts).testBit q := by
  apply merged_bit _ _ _ n q bound
  intro k z mem t ht
  have hk := ks k z mem
  apply run_correct _ _ _ _ _ _ cd hk
  rw [need_get _ _ _ _ hk]
  exact lt_of_lt_of_le ht (need_member n k z opts mem)


private theorem missing_eq (x : Window) (n : ℕ) (small : (n+31)/32 < 4294967295) :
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

private abbrev B : ℕ := 340250525752

private def primes (n : ℕ) : Finset ℕ := (range n).filter (fun p => 7 ≤ p ∧ p.Prime)
private def offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
private def weight (p : ℕ) : ℕ := p^4/240

private def BRep (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4

private def Reach (k q : ℕ) : Prop :=
  ∃ s ⊆ primes 764, s.card=k ∧ (∑ p ∈ s, weight p) = q

private theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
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

private def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
private def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


private theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

private theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

private theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

private theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

private theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

private theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

private theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

private theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

private theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

private theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

private theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

private theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

private theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

private theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

private theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
private theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

private theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

private theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

private theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

private theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

private theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

private theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

private theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

private theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

private theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

private theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

private theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

private theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

private theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

private theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

private theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
private theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

private theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

private theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

private theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

private theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

private theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

private theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

private theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

private theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

private theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

private theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

private theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

private theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

private theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

private theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

private theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
private theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

private theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

private theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

private theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

private theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide


end FourthRep

namespace FourthRep
open Finset
private theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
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
private theorem count_as_sum (n : ℕ) : (primes n).card = ∑ p ∈ range n, countVal p := by
  simp [countVal,primes]

private theorem powers_as_sum (n : ℕ) : (∑ p ∈ primes n, p^4) = ∑ p ∈ range n, powVal p := by
  simp [powVal,primes,sum_filter]

private theorem prime_weight_at (n p : ℕ) (h : p ∈ primes n) : p^4=240*weight p+1 := by
  have hp : 7 ≤ p ∧ p.Prime := (mem_filter.mp h).2
  exact large_weight hp.2 hp.1

private theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  exact ⟨(count_as_sum 402).trans front402.1,(powers_as_sum 402).trans front402.2,
    prime_weight_at 764,by decide +kernel⟩

end FourthRep

namespace FourthRep
open Finset
private theorem bounded_card {s : Finset ℕ} (hp : s ⊆ primes 764) (bound : (∑ p ∈ s,p^4) ≤ B) :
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
private theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


end FourthRep

namespace FourthRep
open Finset
private theorem rep_iff {m : ℕ} (leB : m ≤ B) : BRep m ↔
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
private def primes : Array ℕ := #[7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]
private def atPrime (i : ℕ) := primes[i]?.getD 0
private def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data




namespace FourthWindowCheckpoint
open FourthWindow

private abbrev Saved := List (Nat × Nat)
private def pack (rows : List Window) : Saved := rows.map fun a => (a.offset,a.bits)
private def unpack (rows : Saved) : List Window := rows.map fun a => ⟨a.1,a.2⟩
private def seed : Saved := [(0,1)]

private def fronts (c : Nat) : List Nat → List Nat → List Nat
  | [], after => after
  | w::ws, after => fronts c ws (before c w after)

private def runFrom (c : Nat) (old : List Window) : List Nat → List Nat → List Window
  | [], _ => old
  | w::ws, after => (List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)

private def strictFrom {β : Type} (c : Nat) (old : List Window) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret old
  | w::ws, after, ret => forceNats (before c w after) [] (fun pre => strictFrom c old ws pre (fun tbl =>
      FourthWinFast.build w tbl after (List.range (c+1)) [] ret))

private def advance (c : Nat) (old : Saved) (ws after : List Nat) : Saved :=
  strictFrom c (unpack old) ws after pack

private def finish (n : Nat) (s : Saved) (opts : List (Nat × Nat)) : Nat :=
  FourthWindow.forceWindows [merged (unpack s) opts] [] (fun out =>
    let a := row out 0
    min n a.offset + FourthWinFast.pop (n-a.offset) a.bits)

end FourthWindowCheckpoint


namespace FourthWindowCheckpoint
open FourthWindow

@[simp] private theorem unpack_pack (xs : List Window) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp only [pack,unpack,List.map_cons,List.cons.injEq,true_and] at ih ⊢; exact ih

private theorem strictFrom_eq {β : Type} (c : ℕ) (old : List Window) (ws after : List ℕ) (ret : List Window → β) :
    strictFrom c old ws after ret = ret (runFrom c old ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [strictFrom,runFrom,forceNats_eq,ih,FourthWinFast.build_eq]

private theorem append_run (c : ℕ) (more prev after : List ℕ) :
    run c (more ++ prev) after = runFrom c (run c prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w more ih => simp only [List.cons_append,run,runFrom,fronts,ih]

private theorem join (c : ℕ) (prev more before after : List ℕ) (old : Saved)
    (prior : old = pack (run c prev before)) (bounds : fronts c more after = before) :
    advance c old more after = pack (run c (more ++ prev) after) := by
  rw [advance,strictFrom_eq,prior,unpack_pack,append_run,bounds]

private theorem complete (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (s : Saved)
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
private theorem reach_iff_swaps (w : ℕ → ℕ) (v : ℕ) (L H : Finset ℕ) (sep : Disjoint L H)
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

private def low (k : ℕ) := range k
private def high (k : ℕ) := range 132 \ low k
private def pivot (k : ℕ) := weight (k-1)
private def down (k i : ℕ) := pivot k-weight i
private def up (k i : ℕ) := weight i-pivot k
private def initial (k : ℕ) := ∑ i ∈ low k, weight i

/-- The cheapest `c+1` omissions and additions bound the price of any larger exchange. -/
private def cheapLow (k c : ℕ) := low k \ range (k-(c+1))
private def cheapHigh (k c : ℕ) := range (k+(c+1)) \ low k

private def checkBounds (k c cap : ℕ) : Bool :=
  let l := cheapLow k c
  let h := cheapHigh k c
  let lc := down k (k-(c+1))
  let hc := up k (k+c)
  decide (k ≤ 132 ∧ (∀ i ∈ low k, weight i ≤ pivot k) ∧
    (∀ i ∈ high k, pivot k ≤ weight i) ∧ l.card = c+1 ∧ h.card = c+1 ∧
    (∀ i ∈ l, down k i ≤ lc) ∧ (∀ i ∈ low k \ l, lc ≤ down k i) ∧
    (∀ i ∈ h, up k i ≤ hc) ∧ (∀ i ∈ high k \ h, hc ≤ up k i) ∧
    cap < initial k + (∑ i ∈ l, down k i) + (∑ i ∈ h, up k i))

private theorem bounded (k c cap q : ℕ) (checked : checkBounds k c cap=true) (bound : q ≤ cap) :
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

end FourthExchange.Limits


namespace FourthExchange.Balanced
open Finset FourthQuotientCount

/-- An omitted low prime advances an index which initially equals the cap
minus the number of selected high primes. Equal counts end at the cap. -/
private def Mix (down up : ℕ → ℕ) (P H : Finset ℕ) (c j q : ℕ) : Prop :=
  ∃ a ⊆ P, ∃ b ⊆ H, b.card ≤ c ∧ c+a.card=j+b.card ∧
    (∑ i ∈ a, down i)+(∑ i ∈ b, up i)=q

private theorem initial {down up : ℕ → ℕ} {H : Finset ℕ} {c j q : ℕ} (le : j ≤ c) :
    Mix down up ∅ H c j q ↔ Reach up H (c-j) q := by
  constructor
  · rintro ⟨a,sub,b,bh,_,balance,wt⟩
    have ha : a=∅ := subset_empty.mp sub
    subst a
    simp only [card_empty,add_zero,sum_empty,zero_add] at balance wt
    exact ⟨b,bh,by omega,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,by simp,b,bh,by omega,by simp;omega,by simpa using wt⟩

private theorem zero {down up : ℕ → ℕ} {P H : Finset ℕ} {c q : ℕ} :
    Mix down up P H c 0 q ↔ Reach up H c q := by
  constructor
  · rintro ⟨a,_,b,bh,le,balance,wt⟩
    have ha : a=∅ := card_eq_zero.mp (by omega)
    subst a
    simp only [card_empty,add_zero,zero_add,sum_empty] at balance wt
    exact ⟨b,bh,balance.symm,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,empty_subset _,b,bh,by omega,by simpa using size.symm,by simpa using wt⟩

private theorem step {down up : ℕ → ℕ} {P H : Finset ℕ} {p c j q : ℕ} (fresh : p ∉ P) :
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

private def Exact (down up : ℕ → ℕ) (P H : Finset ℕ) (c d : ℕ) (rows : List ℕ) : Prop :=
  ∀ j q, j ≤ c → q ≤ d → ((lookup rows j).testBit q=true ↔ Mix down up P H c j q)

private def reverseRows (c : ℕ) (rows : List ℕ) := (List.range (c+1)).map (fun j => lookup rows (c-j))

private theorem start {down up : ℕ → ℕ} {H : Finset ℕ} {c d : ℕ} {hi : List ℕ}
    (prev : ExactRows up H c d hi) : Exact down up ∅ H c d (reverseRows c hi) := by
  intro j q jBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (reverseRows c hi) j=lookup hi (c-j) := by
    simp [reverseRows,lookup,List.getElem?_range idx]
  rw [get,prev _ q (by omega) qBound,initial jBound]

private theorem one_step {down up : ℕ → ℕ} {P H : Finset ℕ} {c d p : ℕ} {old : List ℕ}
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

private def runRows (w : ℕ → ℕ) (c d : ℕ) (startRows : List ℕ) : List ℕ → List ℕ
  | [] => startRows
  | p::ps => strictRows (runRows w c d startRows ps) (advance c d (w p))

private theorem high_exact (w : ℕ → ℕ) (c d : ℕ) (ps : List ℕ) (nd : ps.Nodup) :
    ExactRows w ps.toFinset c d (runRows w c d [1] ps) := by
  induction ps with
  | nil => simpa [runRows] using start_exact w c d
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply advance_exact (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

private theorem low_exact (down up : ℕ → ℕ) (H : Finset ℕ) (c d : ℕ) (hi ps : List ℕ)
    (nd : ps.Nodup) (good : ExactRows up H c d hi) :
    Exact down up ps.toFinset H c d (runRows down c d (reverseRows c hi) ps) := by
  induction ps with
  | nil => simpa [runRows] using (start (down:=down) good)
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply one_step (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

private def highList (k : ℕ) := (List.range 132).filter (fun j => decide (k ≤ j))

private theorem high_set (k : ℕ) : (highList k).toFinset=Limits.high k := by
  ext i
  simp [highList,Limits.high,Limits.low]

private def bitmap (k c cap : ℕ) : ℕ :=
  let d := cap-Limits.initial k
  let highs := runRows (Limits.up k) c d [1] (highList k)
  lookup (runRows (Limits.down k) c d (reverseRows c highs) (List.range k)) c

private theorem evaluated (k c cap q : ℕ) (checked : Limits.checkBounds k c cap=true) (bound : q ≤ cap) :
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

private def Corr (c d : ℕ) (table : List Window) (dense bounds : List ℕ) :=
  ∀ j q, j ≤ c → q ≤ d → q < limit bounds j →
     (expanded (row table j)).testBit q=(lookup dense j).testBit q

private theorem step (c d w : ℕ) (tab : List Window) (dense after : List ℕ)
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

private theorem propagate (cost : ℕ → ℕ) (c d : ℕ) (start : List Window) (base : List ℕ) (items after : List ℕ)
    (prior : Corr c d start base (fronts c (items.map cost) after)) :
    Corr c d (runFrom c start (items.map cost) after) (Balanced.runRows cost c d base items) after := by
  induction items generalizing after with
  | nil => exact prior
  | cons i rest ih =>
    rw [List.map_cons,runFrom,Balanced.runRows,strictRows_eq]
    exact step c d (cost i) _ _ after (ih _ prior)

private def reverseTable (c : ℕ) (tab : List Window) := (List.range (c+1)).map (fun i => row tab (c-i))
private def reverseLimits (c : ℕ) (bounds : List ℕ) := (List.range (c+1)).map (fun i => limit bounds (c-i))

private theorem reverse (c d : ℕ) (tab : List Window) (dense bounds : List ℕ)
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

private def lowWeights (k : ℕ) := (List.range k).map (Limits.down k)
private def highWeights (k : ℕ) := (Balanced.highList k).map (Limits.up k)
private def demand (k c cap : ℕ) := needs (cap-Limits.initial k+1) c [(c,0)]
private def highDemand (k c cap : ℕ) := reverseLimits c (fronts c (lowWeights k) (demand k c cap))

private def highTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (highWeights k) (highDemand k c cap)
private def table (k c cap : ℕ) := runFrom c (reverseTable c (highTable k c cap)) (lowWeights k) (demand k c cap)

private theorem correlate (k c cap : ℕ) : Corr c (cap-Limits.initial k) (table k c cap)
    (Balanced.runRows (Limits.down k) c (cap-Limits.initial k)
      (Balanced.reverseRows c (Balanced.runRows (Limits.up k) c (cap-Limits.initial k) [1] (Balanced.highList k)))
      (List.range k)) (demand k c cap) := by
  apply propagate
  apply reverse
  apply propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

private theorem captures (k c cap q : ℕ) (bound : q ≤ cap-Limits.initial k) :
    (expanded (row (table k c cap) c)).testBit q=(Balanced.bitmap k c cap).testBit q := by
  apply correlate k c cap c q (le_refl _) bound
  have ix : c < c+1 := by omega
  simp [demand,needs,limit,List.getElem?_range ix,need]
  omega

end FourthExchange.BalancedWindows

namespace FourthWindow
open Finset
private def missingSum (x n : ℕ) := ∑ q ∈ range n, (if x.testBit q=false then 1 else 0 : ℕ)
end FourthWindow

namespace SevenCount.Tally
open Finset FourthWindow

private def slice (v start len : ℕ) := (v >>> start) &&& ((1 <<< len)-1)

private theorem slice_bit (v start len i : ℕ) (hi : i<len) :
    (slice v start len).testBit i = v.testBit (start+i) := by
  simp [slice,Nat.one_shiftLeft,Nat.testBit_shiftRight,hi]

private theorem add_slice (v start len : ℕ) :
    missingSum v (start+len) = missingSum v start + missingSum (slice v start len) len := by
  unfold missingSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [slice_bit _ _ _ _ (mem_range.mp hj)]

private theorem pop_eq_sum (v len : ℕ) (small : (len+31)/32 < 4294967295) :
    FourthWinFast.pop len v = missingSum v len := by
  calc
    _ = missingCount (⟨0,v⟩ : Window) len := by
      rw [FourthWinFast.pop_eq]
      simp [missingCount]
    _ = missingSum (expanded (⟨0,v⟩ : Window)) len := FourthWindow.missing_eq _ _ small
    _ = _ := by simp [expanded]

private theorem extend {v start len a b : ℕ} (prev : missingSum v start=a)
    (ok : FourthWinFast.pop len (slice v start len)=b) (small : (len+31)/32<4294967295) :
    missingSum v (start+len)=a+b := by
  rw [add_slice,prev,←pop_eq_sum _ _ small,ok]
end SevenCount.Tally


namespace MixedRowPackage

open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint
open FourthQuotientCount.DAG.Audit.Data
open FourthExchange
open SevenCount.Tally (slice add_slice pop_eq_sum)
open scoped Classical

namespace PrimeImageBlocks
private def valid (b len : ℕ) (options : List ℕ) := (List.range len).all (fun x =>
  let p := b+x
  options.any (fun j => decide (j < 132 ∧ atPrime j=p)) || decide (p < 7 ∨ ¬p.Prime))

private theorem covers {b len p : ℕ} (options : List ℕ) (checked : valid b len options=true)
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

private theorem b0 {p : ℕ} (lo : 0 ≤ p) (hi : p < 32) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=0) (len:=32) [0,1,2,3,4,5,6,7] (by decide +kernel) lo hi large prime

private theorem b32 {p : ℕ} (lo : 32 ≤ p) (hi : p < 64) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=32) (len:=32) [8,9,10,11,12,13,14] (by decide +kernel) lo hi large prime

private theorem b64 {p : ℕ} (lo : 64 ≤ p) (hi : p < 96) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=64) (len:=32) [15,16,17,18,19,20] (by decide +kernel) lo hi large prime

private theorem b96 {p : ℕ} (lo : 96 ≤ p) (hi : p < 128) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=96) (len:=32) [21,22,23,24,25,26,27] (by decide +kernel) lo hi large prime

private theorem b128 {p : ℕ} (lo : 128 ≤ p) (hi : p < 160) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=128) (len:=32) [28,29,30,31,32,33] (by decide +kernel) lo hi large prime

private theorem b160 {p : ℕ} (lo : 160 ≤ p) (hi : p < 192) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=160) (len:=32) [34,35,36,37,38,39] (by decide +kernel) lo hi large prime

private theorem b192 {p : ℕ} (lo : 192 ≤ p) (hi : p < 224) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=192) (len:=32) [40,41,42,43,44] (by decide +kernel) lo hi large prime

private theorem b224 {p : ℕ} (lo : 224 ≤ p) (hi : p < 256) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=224) (len:=32) [45,46,47,48,49,50] (by decide +kernel) lo hi large prime

private theorem b256 {p : ℕ} (lo : 256 ≤ p) (hi : p < 288) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=256) (len:=32) [51,52,53,54,55,56,57] (by decide +kernel) lo hi large prime

private theorem b288 {p : ℕ} (lo : 288 ≤ p) (hi : p < 320) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=288) (len:=32) [58,59,60,61,62] (by decide +kernel) lo hi large prime

private theorem b320 {p : ℕ} (lo : 320 ≤ p) (hi : p < 352) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=320) (len:=32) [63,64,65,66] (by decide +kernel) lo hi large prime

private theorem b352 {p : ℕ} (lo : 352 ≤ p) (hi : p < 384) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=352) (len:=32) [67,68,69,70,71,72] (by decide +kernel) lo hi large prime

private theorem b384 {p : ℕ} (lo : 384 ≤ p) (hi : p < 416) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=384) (len:=32) [73,74,75,76] (by decide +kernel) lo hi large prime

private theorem b416 {p : ℕ} (lo : 416 ≤ p) (hi : p < 448) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=416) (len:=32) [77,78,79,80,81,82] (by decide +kernel) lo hi large prime

private theorem b448 {p : ℕ} (lo : 448 ≤ p) (hi : p < 480) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=448) (len:=32) [83,84,85,86,87,88] (by decide +kernel) lo hi large prime

private theorem b480 {p : ℕ} (lo : 480 ≤ p) (hi : p < 512) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=480) (len:=32) [89,90,91,92,93] (by decide +kernel) lo hi large prime

private theorem b512 {p : ℕ} (lo : 512 ≤ p) (hi : p < 544) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=512) (len:=32) [94,95,96] (by decide +kernel) lo hi large prime

private theorem b544 {p : ℕ} (lo : 544 ≤ p) (hi : p < 576) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=544) (len:=32) [97,98,99,100,101] (by decide +kernel) lo hi large prime

private theorem b576 {p : ℕ} (lo : 576 ≤ p) (hi : p < 608) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=576) (len:=32) [102,103,104,105,106,107] (by decide +kernel) lo hi large prime

private theorem b608 {p : ℕ} (lo : 608 ≤ p) (hi : p < 640) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=608) (len:=32) [108,109,110,111] (by decide +kernel) lo hi large prime

private theorem b640 {p : ℕ} (lo : 640 ≤ p) (hi : p < 672) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=640) (len:=32) [112,113,114,115,116,117] (by decide +kernel) lo hi large prime

private theorem b672 {p : ℕ} (lo : 672 ≤ p) (hi : p < 704) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=672) (len:=32) [118,119,120,121,122] (by decide +kernel) lo hi large prime

private theorem b704 {p : ℕ} (lo : 704 ≤ p) (hi : p < 736) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=704) (len:=32) [123,124,125,126] (by decide +kernel) lo hi large prime

private theorem b736 {p : ℕ} (lo : 736 ≤ p) (hi : p < 764) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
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
private theorem index_iff (k q : ℕ) :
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

private def items : List ℕ := (List.range 132).reverse

private def smallFast (k cap : ℕ) : ℕ :=
  strictFrom k [⟨0,1⟩] (items.map weight) (needs (cap+1) k [(k,0)])
    (fun out => expanded (row out k))

private theorem small_sound (k cap q : ℕ) (bound : q ≤ cap) :
    (smallFast k cap).testBit q = true ↔ FourthRep.Reach k q := by
  let after := needs (cap+1) k [(k,0)]
  have nd : items.Nodup := List.nodup_reverse.mpr List.nodup_range
  have sup : items.toFinset = range 132 := by ext; simp [items]
  have exp := Balanced.high_exact weight k cap items nd k q (le_refl _) bound
  rw [sup] at exp
  have seed : BalancedWindows.Corr k cap [⟨0,1⟩] [1] (fronts k (items.map weight) after) := by
    intro j q _ _ _
    cases j <;> simp [row,lookup,expanded,empty]
  have needed : q < limit after k := by
    change q < limit (needs (cap+1) k [(k,0)]) k
    rw [need_get _ _ _ _ (le_refl _)]
    simp [need] <;> omega
  have hit := BalancedWindows.propagate weight k cap [⟨0,1⟩] [1] items after seed
    k q (le_refl _) bound needed
  rw [smallFast, strictFrom_eq, hit, exp, index_iff]

private def highFast (k c cap : ℕ) : ℕ :=
  strictFrom c [⟨0,1⟩] (BalancedWindows.highWeights k) (BalancedWindows.highDemand k c cap)
    (fun high => forceWindows (BalancedWindows.reverseTable c high) [] (fun start =>
      strictFrom c start (BalancedWindows.lowWeights k) (BalancedWindows.demand k c cap)
        (fun out => expanded (row out c) <<< Limits.initial k)))

private theorem high_sound (k c cap q : ℕ) (bound : q ≤ cap)
    (checked : Limits.checkBounds k c cap = true) :
    (highFast k c cap).testBit q = true ↔ FourthRep.Reach k q := by
  rw [highFast,strictFrom_eq,forceWindows_eq,strictFrom_eq]
  change ((expanded (row (BalancedWindows.table k c cap) c) <<< Limits.initial k).testBit q = true) ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      BalancedWindows.captures k c cap (q-Limits.initial k) (Nat.sub_le_sub_right bound _)]
  exact ((index_iff k q).trans (Balanced.evaluated k c cap q checked bound)).symm

private def tallyPieces (v start : ℕ) : List ℕ → ℕ
  | [] => 0
  | len::rest => FourthPaged.forceNat (FourthWinFast.pop len (slice v start len)) fun a =>
      FourthPaged.forceNat (tallyPieces v (start+len) rest) fun b => a+b

private theorem tallyPieces_eq (v start : ℕ) (parts : List ℕ)
    (small : ∀ n ∈ parts, (n+31)/32 < 4294967295) :
    missingSum v (start+parts.sum) = missingSum v start + tallyPieces v start parts := by
  induction parts generalizing start with
  | nil => simp [tallyPieces]
  | cons len rest ih =>
      have checkTail : ∀ n ∈ rest, (n+31)/32 < 4294967295 :=
        fun n hn => small n (List.mem_cons_of_mem _ hn)
      have checkHead := small len List.mem_cons_self
      calc
        _ = missingSum v ((start+len)+rest.sum) := by simp [Nat.add_assoc]
        _ = missingSum v (start+len) + tallyPieces v (start+len) rest := ih _ checkTail
        _ = _ := by rw [add_slice, ← pop_eq_sum _ _ checkHead]; simp [tallyPieces,Nat.add_assoc]

end MixedRowPackage



namespace FourthWindowWitness
open FourthWindowCheckpoint

private abbrev Segment := List Nat × List Nat

private inductive Chain (c : Nat) : Saved → List Segment → Saved → Prop
  | nil (s) : Chain c s [] s
  | step {a b z : Saved} {w h : List Nat} {tail : List Segment} :
    advance c a w h = b → Chain c b tail z → Chain c a ((w,h)::tail) z

private abbrev Accepted (n c : Nat) (opts : List (Nat × Nat)) (blocks : List Segment) (ans : Nat) : Prop :=
  ∃ s, Chain c seed blocks s ∧ finish n s opts = ans

private theorem extend {c : Nat} {a x y : Saved} {ss : List Segment} {w h : List Nat}
    (path : Chain c a ss x) (edge : advance c x w h=y) : Chain c a (ss++[(w,h)]) y := by
  induction path with
  | nil s => exact Chain.step edge (Chain.nil _)
  | step first rest ih => exact Chain.step first (ih edge)

end FourthWindowWitness


namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

private abbrev reverseSaved (c : Nat) (s : Saved) : Saved :=
  (List.range (c+1)).map (fun j => s[c-j]?.getD (0,0))

private abbrev finishMixed (small bigSwaps baseline n : Nat) (lo hi : Saved) :=
  let final := union (row (unpack lo) small) (shift (row (unpack hi) bigSwaps) baseline)
  let width := n-final.offset
  min n final.offset + FourthWinFast.pop width final.bits

private abbrev Accepted (small bigSwaps baseline n ans : Nat)
    (addHigh omitLow normal : List Segment) : Prop :=
  ∃ hi down lo, Chain bigSwaps seed addHigh hi ∧
    Chain bigSwaps (reverseSaved bigSwaps hi) omitLow down ∧
    Chain small seed normal lo ∧ finishMixed small bigSwaps baseline n lo down=ans

end FourthExchange.Numeric

namespace FourthWindowWitness
open FourthWindowCheckpoint FourthWindow
private def weights : List Segment → List ℕ
  | [] => []
  | (w,_)::rest => weights rest ++ w

private def compatible (c : ℕ) : List ℕ → List Segment → List ℕ → Bool
  | now, [], final => decide (now=final)
  | now,(w,nxt)::rest,final => decide (fronts c w nxt=now) && compatible c nxt rest final

end FourthWindowWitness

namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

private theorem append_from (c : ℕ) (base : List Window) (more prev after : List ℕ) :
    runFrom c base (more ++ prev) after=runFrom c (runFrom c base prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,runFrom,fronts,ih]

private theorem checked_from {c : ℕ} {a z : Saved} {ss : List Segment} (chain : Chain c a ss z)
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

private theorem reverse_pack (c : ℕ) (xs : List Window) : reverseSaved c (pack xs)=pack (BalancedWindows.reverseTable c xs) := by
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

private def lowIds (k : ℕ) := (List.range k).reverse
private def highIds (k : ℕ) := (Balanced.highList k).reverse
private def lowWs (k : ℕ) := (lowIds k).map (Limits.down k)
private def highWs (k : ℕ) := (highIds k).map (Limits.up k)
private def lastNeed (k c cap : ℕ) := BalancedWindows.demand k c cap
private def firstNeed (k c cap : ℕ) := BalancedWindows.reverseLimits c (fronts c (highWs k) (lastNeed k c cap))
private def firstTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (lowWs k) (firstNeed k c cap)
private def finalTable (k c cap : ℕ) := runFrom c (BalancedWindows.reverseTable c (firstTable k c cap)) (highWs k) (lastNeed k c cap)

private def denseRows (k c cap : ℕ) :=
  let d := cap-Limits.initial k
  let lows := Balanced.runRows (Limits.down k) c d [1] (lowIds k)
  Balanced.runRows (Limits.up k) c d (Balanced.reverseRows c lows) (highIds k)

private theorem dense_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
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
  rw [MixedRowPackage.index_iff,Limits.bounded k c cap q check bound,row]
  constructor
  · rintro ⟨a,al,b,bh,card,small,wt⟩
    exact ⟨by omega,b,bh,a,al,by omega,by omega,by omega⟩
  · rintro ⟨lo,b,bh,a,al,small,card,wt⟩
    exact ⟨a,al,b,bh,by omega,by omega,by omega⟩

private theorem corresponds (k c cap : ℕ) :
    BalancedWindows.Corr c (cap-Limits.initial k) (finalTable k c cap) (denseRows k c cap) (lastNeed k c cap) := by
  apply BalancedWindows.propagate
  apply BalancedWindows.reverse
  apply BalancedWindows.propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

private def upper (k c cap : ℕ) := shift (row (finalTable k c cap) c) (Limits.initial k)

private theorem upper_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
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
private theorem heavy_rows (c width j q : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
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

private theorem heavy_missing (n c j width base : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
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

private theorem table_with_heavy (k c cap : ℕ) (ls hs : List Segment) (heavy lstart hstart : List ℕ)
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



namespace FourthExchange.GlobalLow
private def slice (v offset start width : Nat) : Nat :=
  if offset ≤ start then (v >>> (start-offset)) &&& ((1 <<< width)-1)
  else if start+width ≤ offset then 0
  else (v &&& ((1 <<< (start+width-offset))-1)) <<< (offset-start)


private theorem bit_slice (v offset start width j : Nat) (hj : j < width) :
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


namespace FourthWindow
private theorem expand_dense_step (C w : ℕ) (ws : List ℕ) (k : ℕ) (h : k ≤ C) :
    FourthQuotientCount.lookup (FourthPaged.dense C (w::ws)) k = FourthPaged.denseCell w (FourthPaged.dense C ws) k := by
  have hk : k < C+1 := by omega
  simp [FourthPaged.dense,FourthPaged.denseUp,FourthQuotientCount.lookup,List.getElem?_range hk]

private theorem filter_dense (C n : ℕ) (ws : List ℕ) (k q : ℕ) (hk : k ≤ C) (hq : q < n) :
    (FourthQuotientCount.lookup (FourthPaged.dense C (ws.filter (fun w => decide (w < n)))) k).testBit q =
      (FourthQuotientCount.lookup (FourthPaged.dense C ws) k).testBit q := by
  induction ws generalizing k q with
  | nil => rfl
  | cons w ws ih =>
    rw [expand_dense_step _ _ _ _ hk]
    by_cases good : w < n
    · simp only [List.filter_cons,decide_eq_true good,Bool.true_eq,if_true,expand_dense_step _ _ _ _ hk]
      cases k with
      | zero => exact ih 0 q hk hq
      | succ k =>
        simp only [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft]
        rw [ih (k+1) q hk hq,ih k (q-w) (by omega) (by omega)]
    · simp only [List.filter_cons,decide_eq_false good,Bool.false_eq_true,if_false]
      cases k with
      | zero => exact ih 0 q hk hq
      | succ k =>
        have bound : ¬ w ≤ q := by omega
        simp [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft,bound,ih (k+1) q hk hq]

end FourthWindow

namespace R86Local
open Finset FourthQuotientCount
private theorem tables_shape (f : ℕ → ℕ) (C H n : ℕ) :
    FourthPaged.limited C H ((List.range n).reverse.map f) =
      FourthQuotientCount.tables f C H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, show ([n] : List ℕ).reverse = [n] by rfl]
    simp only [List.singleton_append, List.map_cons, FourthPaged.limited,
      FourthQuotientCount.tables, FourthQuotientCount.strictRows_eq, ih]


end R86Local

private def localWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

namespace R86RankSplit
open FourthQuotientCount

private def mergeRows (x y : List ℕ) : List ℕ :=
  (List.range 6).map (fun k => lookup x k ||| lookup y k)

private def keepRow (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range 6).map (fun j => if j = k then lookup xs k else 0)

private def ref (cap : ℕ) (seed : List ℕ) : List ℕ → List ℕ
  | [] => seed
  | w::ws => FourthQuotientCount.advance 5 cap w (ref cap seed ws)

private theorem ref_append (cap : ℕ) (seed xs ys : List ℕ) :
    ref cap seed (xs++ys) = ref cap (ref cap seed ys) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem ref_limited (cap : ℕ) (ws : List ℕ) :
    ref cap [1] ws = FourthPaged.limited 5 cap ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [ref,FourthPaged.limited,ih]

private theorem advanced (cap w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k≤5) :
    lookup (FourthQuotientCount.advance 5 cap w rows) k =
      FourthQuotientCount.newCell cap w rows k := by
  simp [FourthQuotientCount.advance,lookup,List.getElem?_range (show k<6 by omega)]

private theorem merged (x y : List ℕ) (k : ℕ) (hk : k≤5) :
    lookup (mergeRows x y) k = (lookup x k ||| lookup y k) := by
  simp [mergeRows,lookup,List.getElem?_range (show k<6 by omega)]

private theorem kept (rows : List ℕ) (k j : ℕ) (hj : j≤5) :
    lookup (keepRow rows k) j = if j=k then lookup rows k else 0 := by
  simp [keepRow,lookup,List.getElem?_range (show j<6 by omega)]

private theorem ref_congr (cap : ℕ) (left right ws : List ℕ)
    (same : ∀ k≤5, lookup left k = lookup right k) :
    ∀ k≤5, lookup (ref cap left ws) k = lookup (ref cap right ws) k := by
  induction ws with
  | nil => exact same
  | cons w ws ih =>
    intro k hk
    simp only [ref,advanced _ _ _ _ hk]
    cases k with
    | zero => simpa only [FourthQuotientCount.newCell] using ih 0 (by decide)
    | succ k =>
      simp only [FourthQuotientCount.newCell,ih (k+1) hk,ih k (by omega)]

private theorem ref_merge (cap : ℕ) (left right ws : List ℕ) :
    ∀ k≤5, ∀ q≤cap,
    (lookup (ref cap (mergeRows left right) ws) k).testBit q =
      ((lookup (ref cap left ws) k).testBit q || (lookup (ref cap right ws) k).testBit q) := by
  induction ws with
  | nil =>
    intro k hk q _
    simp only [ref,merged _ _ _ hk,Nat.testBit_lor]
  | cons w ws ih =>
    intro k hk q bound
    simp only [ref,advanced _ _ _ _ hk]
    cases k with
    | zero => simpa only [FourthQuotientCount.newCell] using ih 0 (by decide) q bound
    | succ k =>
      by_cases within : w≤cap
      · simp only [FourthQuotientCount.newCell,if_pos within,Nat.testBit_lor,
          Nat.testBit_shiftLeft,ih (k+1) hk q bound]
        by_cases reach : w≤q
        · simp only [decide_eq_true reach,Bool.true_and,
            FourthQuotientCount.trim_bit _ _ _ (show q-w≤cap-w by omega),
            ih k (by omega) (q-w) (by omega)]
          ac_rfl
        · simp [reach]
      · simp only [FourthQuotientCount.newCell,if_neg within,ih (k+1) hk q bound]

private def projected (rows : List ℕ) : List ℕ :=
  mergeRows (keepRow rows 0) (mergeRows (keepRow rows 1) (mergeRows (keepRow rows 2)
    (mergeRows (keepRow rows 3) (mergeRows (keepRow rows 4) (keepRow rows 5)))))

private theorem projected_eq (rows : List ℕ) (k : ℕ) (hk : k≤5) :
    lookup (projected rows) k = lookup rows k := by
  unfold projected
  simp only [merged _ _ _ hk,kept _ _ _ hk]
  interval_cases k <;> simp

private def branch (cap k : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (keepRow (ref cap [1] lo) k) hi) 5).testBit q

private theorem split (cap : ℕ) (lo hi : List ℕ) (q : ℕ) (bound : q≤cap) :
    (lookup (ref cap [1] (hi++lo)) 5).testBit q =
      (branch cap 0 lo hi q || branch cap 1 lo hi q || branch cap 2 lo hi q ||
        branch cap 3 lo hi q || branch cap 4 lo hi q || branch cap 5 lo hi q) := by
  rw [ref_append]
  have agree := ref_congr cap (projected (ref cap [1] lo)) (ref cap [1] lo) hi
    (projected_eq _) 5 (by decide)
  rw [← agree]
  simp only [projected,ref_merge _ _ _ _ 5 (by decide) q bound,branch] <;> ac_rfl

end R86RankSplit
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x308022000001402180000400080000010258002002c0000818800080000003906402124001400100444c2002090000002101000a8000022000004800000000000000050100024010008a400000980101010023120600d34002010040800280200a800400101108000208004005000040000410000482081000110008800000000013840a02041100300000004100010082000e020080001084028401040020400a0104008024010420800808002040201c00028011800808064000005000100e120c0004600000004058007900880062000000002000809000c01c010003e004240001000000040044000000000000810000040700500840010e4000008042400000008a230320000000100092000100208d180000024088010051000080000000222000900000045102240000005030608a0080200100010002004011044000000000000123240080045000c001140000000021000000008805100220002100c00000810000c844000010000400020000010044000a03e0a20080800000101000020000040240100200024200010040011000082c3240062100000080004198448000002800000080202c000000304040420000d201880342801084000000000401a00c90208000208080041c104000000488100080000400000006a0649000002000002000010204800080802c840aa6a012011060000000080130408400008000010011113c4084200480240000000c00020080400000000008182a02000000820081000404002204224000e00610840000002081080490020019080000800800800021020a28400826408010000300000602281c0e4000041c002080020000000002480320040500440000002012190300010a001486000021000000882006010884140044000104000001000084000e0026000081088c006070024000440810001004041108440810848220200102000404003100490020c0868008208500404200000c880004000840900280012500410012822008180888020981020430080422080090008120400100002462000048000300100009400240c10000004010304200304c00040880000800000010600908000006040900000200000021000080001000100108000004990100070241004010524001000009ca0021004020000c181800120000080080820800200000004200002011201100060100614102000224400003c0204008280040a004001000812040026289504000010100000900000402000010400c22020000009000001210900204580040041000831000008200d22080408100100201000180040060091002045808080140024c000401480000840000061002080000000904250000880200c000800002a882044080600080040010404000020000001130018449000002202000188000800300c10400002080824004a00200502c40000091802008000100000000002c00000004000a03000000004050003010292010c83320800000000140302000002240000850000400008180008060090020100401002214002002400101014000001020000000282000011000800040080340800000a008080008400201008000024000000080802212849004002400800030014020900808084a92000001530002600600000064100402000802800404022104000b00004020000200802a90009808c004089210a00200101000840041080880019020000c11048024140012400880000070098280020000081408c20590c100000900012920100840000016414000602000800201401010002800012000830102008000020080c02420002000800c020014000a0001200812080092208600800a100408418520200080221040a0208d008810200008800041008001a08020042000004058002000220000010a08c200c00011830080142108004100220460010000000820200818a0010008020004204000240001088000000000a200080028b30410002000010458000000302409854800240100002000208316000080802820400804600080011020000900002000002104840408200220000040980058226200c90800800001300004100100008400838000000081040112000800b0844009000100000004000000100100242100068010010008119004008000000500c0002812000400c004000000001c00a03008000480940012220800260010004000242090210000000020008020005012490020010000100001080800302000000000005003012000010c0b001000040041806002000008000011081820402100206000080100880808080301010005000211000000390a40000009092000100010014000044000020942600810a00005082042010400010809100040000108025840050640024453000001104200300482220002800080008801010009004520000140421040180500008000012088022800002000c00c8010000083508200600002020110208022008000400020609800001080000000e006000010000184208024020002101c20020008800001101c00100009000410000011820008204000700080a0000041000124080a00030001810800000000184000000020620090c02000204100050230008020208020020100800060080130c900c050008038010882000100204090060200080000054021898e00804802008002d9440020000880040000000800080230210090440000000002100002a00202000c00000a00080080002210032a008200080002c000200090000800004104041000c880000001200a08400100010208442000012104008402000080800008220008880044104004004012c00020a0044060000420000001003401200120000000a02410020801008049420010000c00404c002001020028241100080012000000222c080000904001028080200008020004000040200808200020418c014000504c000000000008102006042001104101c0004002008008080200000040002280300100805048112481001000414000204c020002820200000640100808000500020200110000000482d40120040312038c1924000000100004000423880008801022a22008804040040880242203440210c4801402107804900e88020888520400b20480220482621000140082244000200088000010014806040c0020090408a0000410020c00c00000200000402008000001002420080000080484110000884000002091004000200008820051040800000040840012008051c0401040010004000030021001800400004808e020000608000c0800401108128012025061088d40400041010060050c000800220810410000000004a0320c8285400032003000ac0004000080d0a200800002049041006040008000400010110cc030410621000981180060480010122008001000883008040c0000008000010000400c00400000cc0000040900089024103000800c0400120400020820010aa100422600200128000046100609000004900002800042000000000000006040100d00002502200000e008104008800c00a2000020008804a1100082410100610011820c064018c4462080400020000a800200400081160480801000404400020a09000801400000100040000020082200000001a02000000000050a008102006121818002c00011010040222002000380000400a128080101000040008e000480a1000210805d400000000c120010402000a048000080cc8920400000410000ca00008020c000330200004c010081425c8044004412005000810801500b040424c07000004080440022081000200112a1825400204204044008010820020008004002001080002460008094028800010003008004480040000180080200010008009001840080112001204a00220c0021288000000e006609400002441001040004501000010102300000005020100001006441800c4002000000400a32408000880240205108010500160000401800003201904002c082600800220260080000000104000000608c04181000084898880012820d00440100088c4000402400109080420104900044040200201001986644a0001420040011038a04a8822420044091005001010000a00000200000600200030034045806c830163000000401000100004000040040000a0001031008992480292114000008021080000013000410108010201200000040003040680004400420301880800400a2810840006020002486a00290408900000002080000e42004100000080020000700108110810010000200800400100000018450100000008400000003208180089200001800884021910900020104450420820400008000181228000080480004000000001480a8000048100000011000800402812000848000408800280041000020040009000408240300b00411300018408000000c000000000401802000c0008040820063402001202000802003302800086251200b4900054004a528020014c221002001800803301a001008080010800200000010842000410110300c40020802000900040200040000800000203042000404800200420000c0002090184400440010924404404000008480100c0a006000000200600010400400104480004000001400006200003a4000400841000002041000012000008a40812d2001002a82000000504c102000000140100301500004024000020881801002200301400c000010450000d020200001100c90460020000404131040200000040200001100c000000a000006a000208010018000000044002040200004002008110020010000840085000104c0040112000220008804201000420402010002030008408008108444004040004c800090010850aa0040042080090040000e08440c000c0011540082000104008037201020342004000008030004010518820840800204004408900002000001124c4006810001000026012008000800001020000100000040000008000220000880007008300018800020100010000040000000000662040000400004040002101050026005081388880402110020000081820800208600100010000000010828100884204034002428818812020c2080008262000108000009000021c0008480009020420c014500014c06402001182100600000108444400020080080004000401000800040122a0018100002008900420402405120040000012000002000420204018004044843000080021012a08000a2002200180100410820010020810020081000802000000080148042016200000001000000000000001010108010a1040000000408a12000000010052801102104800b100a0c000aa0800001810406201000024008252000200c08004000004310410880000000001004000010000000800400000101102000080000c202040030400a2101100000000000010042400006200010040000c010000000040013240200040021070100049414080820000006201200088000560040000000000421b39004020004a8000a3080401708001808850121000008060101010044064c200004040048800201104080000020013082220010844023202302400a000400028094020000001208008084000da2000084080001200000044001b0082000000400000000000181004080000030000010209020040702000000210200020160040004080008000640208004a40001222060200010620400040001081001400c020002000c050000404001800000880020012085120000800000045440000c80104910000010210064204103402000000180020940040022880010000000c9000180000a00124000442013000004202140401020800000100000400000120188000c1044008010048000060000008125a2200020000000002000a08410002100000000c00012001200004900121044000001110080802400041d0000001080000001040000400080000000805008088000a00800000130110000048004402001810204100000c220008004c8100590142008000005100400006000200090460101090001040000080200888008c40000400280980208a400002000018020200100000808100001800000800611022140080000100c18200040000842a80100048300000220060a000020c04021804104200121024400009000440020000000000120000482e00040000404400300020003a0080100200020cca720000080110c040082088c00648800040020004e034886810000400101000820840040c4001a4500101800414110048e1004400200000048010002a1001060601480a1004000022008003208002040170820008001004009000602800084290006649020080208001800080a0881407020942002204000010048400c4008014008000040000805001100700001080420020101084001c008212009800018006001a200001408900630c014000000001200411800400610000002008800210009680010100843904008a902080884820000030090a0a00001200100400c20300800000000410058109900401102d00442100004820d8042200080400a0006002008044000100400100c002200000040069048000000002002020001000806004000210c03000100020080301020411000d0800080040004002000010001004800400a84000000100800080001422001804002000080100000048030008220420200002040802002000300580358081009408020830600400400400001c400001023000180430110240000080460040000800884200500000100041020002000000100008000000400000500082008020000400020002008200c0080000010003202801c088000220022008800001010009104144020000000000003c11000000200105200804180280020a00004c102900000c0082000600c04c04880041033813084000000692400083200080c40040248140c4804820119000020062a101400b4000032020000000002400040045260000200000458100009c01000020c000200802000c0031041001084800004000d00609800a11004000c089404142021088808820180100200002720018000000042800300010010192000088c1c010040100080008090088440020000809000740805400318849581000100028082045000814400000040000008080441b0000108041008000c00420922850800204130000000c00020090064030020810000800050020009004800180a0800404000022004011006408000400000010420010040201020002000104100100720906c00200800480804003411000408000000040000009022080052010824008004002480003005000000100008084000000819000c0180008108040020000014000006001000192480a3014208200012100600000400043005100000400002000000c20400410010000601020090202089010010000000082000020000441300100001040802849049c202001000000100402000000c08208200000004002002000000888108080004000440030010030240024000844184410509b0040102008000400510400021b022401403420880c80002200192004008002410400004002208122001122108180028804404088000004a0328000a024100228012040020847020308206800001c0000008011008800081400000000420a010001300060600001080010404000000204808000052c04480440024198000c0801801184000302000200040040801100045040010600200481104840000008060000000000000c0124000200008108042040800240200462500001020090400420214208000200a000100000000402100004000000a10000024000800091004084060401c00400040000100040608100410500d02000100100010280390c000000c600000880002002100520400204020000000020003004100280048400402020020002881000800100001000440040204000000406010100008804001020504040520200078042009000005208000400005c00000040004000080a80022010c84400200000300483050000000210800010000000002000000024400640140028004000c000000020a010201c010010000010041000005400180220e002120408004b0412028000118200400001401c54302088000001008000002040006040332000020a100809008024c0000110022401009002000020100004d07008100022111210084000100004420200804000000040100480008006810000000181029000800000200020800310000706085000000800103c0400248001011d414040800001244002010b0010c400020a200c410000880042880004801140102000000008080444000a1a2204001002002500008a0450020040008c20101080800060022024000240101000000a0d0284020088c0a020011500064002022004849000000200c03401804020a020000004021200000000c0000040008000002e04801a000c05000040268420205180049000000002000006203000c441004080784821400461a2888098c0240000048100020123000000087000808080a800404230810202200000080c4000001621820800000088040408004000800d28801009000008002048001000040422001000202010030010900000400200082050004a100000110040003006900100008208000a02042010000884000801c0020000012000245a000006000010088007400300000004481240010400001a40000000840000200400020080201000890000200040840200000001304040200000020101410300082010000026090004c820051100001126c081000106002234200010000040224014042000014200008000c820800404000000a04020448240001a4140284001008580c0024020019008c0180000000000100030005808082201600100c04000030020041004004080a0040140c60188100024802011000180400004900884000120800044020113000206084400020000802262201396314564821404c000c1040240306c9060009210000200c022024200400000411000048203082046008000020008a00080000000910410001010000448240100000208461408120c1484044408001000001084000b0015802201140048088200a24000080420120804080504000010b0062c0000008029402a01000100011440500000501200001010000401800201101080027202084608000c00200001040001800000480000200008080200090000009040403420000000211004090400000000800000124000308908500440641400a6c13040028c8448000000044801100000a00900080c02001500001040028001841108011020a810000a40000860c0000001018000821000000b08012a001000000085a42029b22000424011012000500c020000010030800080901220060244002080688440005020404300080020010002000007048020910000120c4420210000668010040001009000080108008010a01004408000000800009000e0250001004040024000001000400000580810100000000024084000010008008000008001800042000100090040104011a040a18020800000000840180240a008805911010200080204440101018000002210412a04004000200008800000040001140140408000000410503400002040120300230008830450001000011080000420010000090000800264504000026080021080004400020010042010000200100000c10b004304400300024804c000100011881c80086180100000401050441440402071180114d080052000200211041120004000111d2010100027020001200800200021092d038002220080004086002088000c400004003000000040120080400400410501a20800004c20040103424011002185001202282028800000488001800048400100208004000000400002a40100020880050000800810084021000400c00000208086480880300000008200800a00040422000404000042060c0000200201000140408020080420000000000821009040002004b090000802000240010000001a008823004040100100004012010000000c026080408000400010400000020200800003261008800010100400000c1001008102100002040000000024440800600200002000442029011000180681200084990000000088008000000001004c000015002804204080008021000001000050480208100210204061009000000100402300000004100820102804158700400000a0202000049000080500200002200300000108028460010000060004010008000680908c2010001400412000000400040a00010014100800001200500a0f00042c000601010819000002006140024808542401000800000000020010000033080002414100000100580000081870010000820000400008000200003000028218004004000000020020816103208a800404100481100080000070a0400a00002401004040004120300040220002100085100019000000000001000980020010101000000040400000280090801000018880064000080060000202800804c8000008327040420000440880001142110a384840400000010400840000000002000008190100008040000200144040600300804210404000d041020000589210810c0042008000404102200100040210020002880200003a30040a00800040082205100100180000010021000042002260008a101212001001014044103301008040808000000100004002609080420010040130009005808000008a4010a6200420020c000400c2010084000020018042001000005000800000408088002014200008028012100800001080600108300231021400ac00003110854480048012006822411c00400060088002080108a080000000bc001020003a080005840812a08200412040011000002024030600002280001000b04048200a000000118404020000021020006082a4001861000352880430000000908a00c0108000044044004002000008200020000c20201011001000328020000200444a21053000000214302008081200070001008400300010080c0042888804004010c48000800808029000012000028021090000002685000c080c4010221101000000526003a04001000000400000044000018220000840806000000c001200c029000a2b1000088a0a4004100081104081000201822200102000006000000808000864044411000a402089010194400081260320004184208180000230c002008050010031000a00d00000201400040401040080400000000010000624881040000000040280000100250801200004d040000408001c030000000024c02000001220080428000120080000800009001002108010310400000220000008049834001880004840021080080c001008000a880602010a0002209002000100400260001101c422060a00000a8200000000004040440090b00008108000140040080910420000700a4e0008400100404003140002200200028004408004001000444020c40000c002200e00010c40001200001044200028100004800000002000c0087000000020400609000128400002000102048000000200001040b53000114180000009801400220000009000021020000040c0808024000004410440a00000040c00a80008000005080200000000216210100080040000900883200000014a090110000210080080224401301186040030c00900000000013040462810401200144040080000000680050c050004402021091224082401302200000322200001440040020ca0000400000100000002040a000088240210000860400c0204201300411000816c0801000010000100044008000010040004088800220002490200800800410000588184960001004000880052102800016000200008202811040001000400400000440422040000080080002002080800c00a80040020a40202240804088201902080008004500418000030420010100002024000090000085036000222800081010234480002022040890002010001900001420800080200018410060080000401110110100808200820448002001000c0c00010a00880008004010008042e0a00000080010058000c00000404011201608200402c0000241800080100648d000001200803022104028900041108040a020080000000808008000000680000600204100294080020000200408002401000000449410000008220012003101004004001304800200000206008108000800000900801042004800100000000040000000006808000010000100080020468300009220408c05010000023111000a004c22a800000400101110650200000400009180018004020005041404415108000300024081000404000000202008c0450027801010282126818420c002090c0002900249018080000049001005802404502c01144000200104040081004030002800000000002104208012200b40000009001000800002000800306010001012102080200200410040c000000000003000000210080500600070000004080224000602024c000010944441220088004c5220000006040000003a082184002002080180c200200803290c000500600000040400200010000022020800048003409000000201030260504200041400008040a008412420701a0040000010060004042003000000450200400400402404139000000010210208c412020020000000201040e808024100400130a40e0002000089cb06012304c101004001408400401040400802000300110014c084800220080010041218800802138800508202121000010310012284000045020020004100105000201130405400500806103001040000c00aa00002000211860100008100060000200024c00084210a3410800008004000000c02820c0300000000400124810000000400040000008201000001400440200000081880000020800400308900600400486010a0a800008a0118080c41480c80001200130010200000094204100014040000000010081004420500240008105000002800c0004700a10484000052108a0040400220890800241000000800020200001200100000110280000120000140080481100008061210090000204200680020088008420042090045882200080000418240802304010040006001004400410400000000000201502004100081100200103418019120400280020280084000204021884001001038124043024000200000221a920440190408010111344020a110010403857000800400090010000004808040082008006804280008200442001033010002610336008001010001800004100000000084000228420080088009802501120400320010001010004010008801404801000200080000080404848062000099908204100400a10c412a0040102400004004004024484003000002204008200210090260440102044000401000408800401204893000000400000a05880004102000922800240980480001028c10008311200410501040000010040202004084000000080042040008210201141420020cc0a300800081042000004040005c00820000a4208a1281004000040000080088020001101280840210020312002182040180000208000011080406400000009020200840000800c0800209b02c10004111124400009103818038404471000000004241210878018020020040004004102200202600e250000a20004060008508112009000000a2800b41004010c010200205020100c0010209c201a080104088400c000501028880404081000094a0000020009402080100400304c1022000001080200a02040000080184100900048062600008001400840400048804c40c4000010804101108c080836800810048305081201410a480500048800091024401001001202429200a0002000010009044010000410000082080022000000082820003000090000000014082a400000c080004e000501140000601008800400100032060000200004009020000001480000088300010200048002404001c0101080020010004420000001040080400000400400240010060b904040040100808000128a80101022000c101100000c400102000000000000100000100090000008844210000a422600010000801810000210044602460100000080c4e000001440400001188004c42002300000808025a4101100004004000004000000110000a088000030008204a0080000002004200000000c044010031020000000002721200c0000004005040001401280000010008230080000020012810000000202000000000240014210042082900100009100a000000200a8002000080000264011048400004000501300002004028044000060004100806000412240004100001401000400100018200000000d0020010844048000080000c1800080200400000408040000404e800411202020004428000800240105080140c003050100080000000030024c040006100400040001101002002190051102000204002008100000411020100402042444080400022200058809802212020980904c0002042000003000820000000240000000040400004608801400110011800004004100800000a220010a000040100040100000040000010024020864801f00100010300000208000006093040000001104814c00000001000042c00080011228010802a0010800020000230200244000208018200a00010820000000012108190004c020008404e22000000082880000020020440100000004501004801400130000850100080440114300080408014088141900000c002108000018050001820400000000a0c012600410011000481000301010008244008100000000000080080c080e100009000d3180091000012008000040000004000401158900020104102008032021000a0020020003c850c0004000000009425c020c00509022c000004400008000040800480000d608000018009020901080000314001034402400008900810008200001000001020000004185400200100c40248000040188140822208200080004b008010012081200200080600020a04841448012001001304001001a24884024008014100810860042300d000005000204804080200260001a40000081004004024000402040200c1000008010000801807a24bc20001100404280008200080560000080410204820108040040821208380848180180028030000831004004104100e100800400220210008880004882020a024051102000023010064001004112004900804500040090000880100000081202400401002000180080204240080000110801014030000610008a0202000010408c060000251040002800000100c003000040000d5800014000040005030012a0880000208114000004402091c0006000032488009d00816890000088004410504040010200008000242402018200003104000100418022030805015024002080100484220024000400340803000c80840c012c08012282908000100800240400000004005001000100000000208220c02060000980004000101031a000400021001c412030020021000002000001000800481020044000024404808200823210d40000180400200089082080000008288c00d00080000e808c000002000000a8004000008020010811020052000000000000201000404000000004091008004000800a08010040060008070008000000404000500480200400046130830003002182006010000032000106400044188800410008138000882004400450000211813000820048025030806081908c0812089090000810040004402200000400900000400488120341821201200c04461250a400200801c0101002208020000008103080048080000300220090001402040000042480000842900a8028008810021006002020008300010024000002002002000009200030020000000451340181000004208680005000001000000000000a00001022001022210200200010400880802004302110090010010000880026010001100080040400001140c00022250010040090903c000d040030010404a007061008401801000408212480000000002448000080800005000084121080002000400010000000102800000000900220010e2101100000000100802c08184820000000050108000400019001000000100004000000000040a0028000000018000401010800098a09000000001820002880000000600821080040400006000048602220000400830040120000c240006200032038004020114202860051180440c14010004988100000000a08000600200020000180000220000000060800984000904000210020800010120000002000010510000800200008000003000040008010050001080000600000400410400000000000010000000010a04c40008004b10200010000118884000a0040000a000220009100410000000100002200010800c010234000000000808000404100444c00040180000006017000400c004010408010822c4030404008020021002000024020010100003c0042000000300000100301020040020000044000000000000802440250404802260a9206400001a00000000000100051981008140309010000041400008100000620028032004020061802018020502200090280000010080004040000020881000381104002810010000288081803184001000040021c90004410c0048000000000c02000180cc24000580080080018410000420040002080008000000001000840404000424080020830000002000a2500800088002001001404800400200801100c8000400000402000822800080200030004028020021000003102420808410002001200100100004810090250200224000308041080110402008824042400010004028000000000000040900048100000010c00602d820c0090000080200000808008001200200201000240840042040000000804000004000000800200204080014008120011044230024082000004002000000830008020498000000060000080900c002000a019000001204000014002240800410240000180888004000050005010002101100000000000030440003400103040d0401038a480000000040082040451002180008202004200080000a0126001854008200a00a102a0040010006100000030600000400002a401c00811200080000010000120010001840000410084000000880125c2000401000000d00882040000382008000010000046000000008000410640022500000c00018008108000480480010008010100800290104880086001004001408002014300040881d98000082020000020840c0084200444010006630000c079400c38046400002800000401100000209000040020102c000008004401800000020801101201800000000022005040010206200800c0080a80300040000480404000500c00220028040020061812040000020100000030001000100000001008010040872200c41800000000000a00008001000190000040000290810000042200000342009009000080c900220024461010801000009b0000810080304006100008201420c002900208814000002114f08040060000403008006802004c2000000100020008ca000880100d0000010c04800202800080000068100028020000822401000404008101402080000000000022108000110040008400000102808000000009080006010024001020000e48000080041480204000240013080802008002b00b00000aa0088000000240000442000020040008000080010011040408000008001001100008500000200400040c00008001000080200040441080200302400000008a84200000000406802c08200100d002400000001802208010000161704040018800002440102182480908111008000802003006858100204000800004000a00000000018060838000403480100410400020220440010000000001002000000c0086000400012a00000a000002801000044a9200010008100503008080401601000240520000110002010401411028000084c042080d0006c100202800002a101118080c0024881801c00000130a400084000202400300a002400080200c8912100000000008002200020000020101290449204222a1000000040000010000040200002000000080208400832408000080100002100400001402000000000d8060080002024000840100180500c20000002000000104112800020080040c0010040008412a00180102100400080ae00b0000020008004001010a402ca000000009120328009500024006099000002800108082500320000060000a010132041000020c1041030000000200500808024040003000000281008a080000032101020c002000001040080414000000404010029088804800088080c000120000180000000010040000080002127001088c20410081800006408110481848050000142248002e000010a0c00000101804000008000000a02000403001180000004031658098000010001800000000201b00c100406100210c2000020023000800822002100000040002a1004000108100000400480000000210500142004c0400044101a808040180310148010060000101044001000220020400001020880898000204d1503400000008018c88000263000001904000100010040406260041000044315000404008001060108c0002a2000000400040000c000100088020000040000022403800180000e09000c82420808204002100000041823000010400100810400a908000000c0010208000000a108c10140400a0008000010004032004908c0028001800140240022012008102c0602d0008704010012100580001000138408000004001044022888400111000002439120000100013010c08000001202002e8200102400070004502000940801400210200c88005000009398402c140219200c0102020200048040802028905200000008100c00a2008100808000280010041840060a000200060100000090088000001400001000000100000002c006210800241100020100084204009402c01102810204000200510060031084249c12020040082400688820200200249060208658400000200c000010000f0200489004000040000000001801100201000100ca0c0002080000404004200100040008104090041020000400020088080280132000440008880046004121808801020001000001c02280138021050820000824004302000400aa0000000300010145820a000000802001030400806c04014408100000400649204209a400084000000008100308101428d00000c22a20010000006049000801000001006080000180820808000024008022400209001c052210410a008400420803604826180080000a00890000000000002100010801021500000160006440200058004a00002014202a4030020002010054000008001018801c00820000220120b04109046010080000960008000041000100000010000848108101084800048000810240088040001004000800041000180005500004050c4010104001008a04001000401040008102011000802280008200501001114022100a04040000828002808400801041408a0008400420091004002082001004c000c004042002106002200100420200600005084000001000001000000e000a520038029082001006000000020d3008400090018100080000302020106001010008204410200041080080000e80000400020130080004224008004080080400802020080220882040600000080401002400004100000000000880400020404010080c00001026800000000000900008002021000008002040110908400080000080040000800028000410002400308000008040311240a0100000904200010800802800040014802480000013421000a404410240102080201018140150040000008040000080501050c214080223048c0000000808808800c0004080201000020011240800280105600000060008001004049000012a019010008451100400003020000440401024010c8002200118100c002020820000300680200081090c5002081800590402018000080002073008083200010005000d40004080080011006018202402400c02200488904000688018408000000000184024000801440000212200002404004000000000800002001280000040044010800a4200c010004c22e00c801000029000200000040010040990048028121001800d001100041000002010581000040100140000018002080040800000040281d84000200200420808022000010800800601200809042000000801100000110200000c024924100009804841000e83000000040002000810480044200000020005b80106400101080200220210000002100001240b80800090a000180801042401000444004011104089406822020d030020002200a0c08000115180110230201820000202000202002080000008018050000803000800040200002488008000400009200004009300001110040804008024020010801040801201000000082008218440180104000000000120000821040100040000400080004120088802080008101110000200040040009320910968800420330e00104000200004000008020000404040300502000c402010408c002008108201233000090004110100200000008008002826000162200d0006000403800182412040104a200201010a408020220000888302080a900580d009122011100020002000042a086009007094102500030400000a010000812015002000002184400110020424c4800080219060402200001100054c04000000800000a00101c0044029081005000022e9080013c8000582300130242030000082000000011604240640801a0010888804534200008012001000081426000001080a4441002481000080228148100c1a014001018001044000c00000208100022b0408080001400100c0820020000080006c1240000400060014800080000d0010818000040023580305040802081a00441080910048090200000450020c460000031000080002005200c20021002428004180000003204808000031200000040c000810000200270100040104224007508410400c000880600c400114000c4400200180280000000830020984808300080480a4026241a054060484300080012000000800c0262a004580410413402883908004015410218400019180001880042400410000000201000144242208300008800020003000000001122e000000104000105148800000000801100040c04408004012c62100a481082091200c0060080010401000004200000200208042b0024198500000b41281404000600010804012200008108802004400090d002812d1000c0800020621000100004204000260000050000000400000f018128880680010641000481204000004a043060d10008002018960841a000010008001024010200100082080011810268221a000000000000112200000c020108040000800010100080222a40230401001006102081840820642080000008000000000440420820002a000240000009000c092c0220200032000200180000000231000000001000000040000004150890800000800008040040100860800880144010001006020020000020000802100000080400200010050080400004000004206012800a400002041700000400020480c002208010009120050300002004004400300800220401200088120200000001060c004801010800946022100000e000000010000c0060008212400400000080400004000208000048000060010ac020020000010004002100018000e00c00c018004810805040004499680100220400220013090001034601000410001820190030880020014080010000c03106284041000200020801020002484000040210609822440022004a00009104008201901220040000120000220000808000004000090a0459040000024210040010041c000000000000000840000141808000009104070ac812001050400e000c020000018800802000020000000140304068000000b02001104100001c0050061014008304a8200100020006020200000381040000001c0094d0000004104040320229020088040020024004052120000b01c0080000a100080005942090480044191048982400130008102000140000050109000c120018004480800000ba00802201200044c500d0030818080260000000001000a02001200008005110300010040400001800200913120a400001202201924802003030100082080102018601200000c0010480944062491000004c280402208083800000b00001010900084010004033603114450400480a0044110004210008820091208201c8824100004100300020428020cc1481088110280064c0300020388420808000018012000000888006000a0302012020002032000c40200401080780800000090000060022000086002100880000400240820010006400100808004430400009512020000210000040200141008408100802108000000022000064088606a9900085012404304150040020892800000100080000100082030b100321000c0201000000920020004240000200222800432020122044205004101000000008004090002108004210000040040e10410100000440c0085ce8000030200f048000000040002500000060320480080003000800042000000582080024200020a4400000418001891440006400004808c08410010800220002001001241100008240404100082006804a2020004d12100010000001820a8020008820201000000020040000010004800048800030801004800008040400420501004000013020044029604020081400420100300000104b20858001040008106000880802010801804100400003180000008c1040800000000418002440000042010004000018f0048080200016100000440001000900c0410801000000e221040005002600101300030800202300010894004800000000020092400000000490000010012060083410082300401240090a0280125019004c00020020904180100000000b00020e020c30035042016110000800241a001400004008001400081000000130200001000800090004008281a40840200000000a480000000111808312000a1000104048200810050c086200020349802010000128202402021410c02680000011800000000211024800033000080700000004080020008006010000e000080020804100581240422000a8222c19400800800810000000648110800000080000800004408500010268830001080402004600080009800800300415a20b000200000290000800110040001404000001800c9022008100008140618000000004401201002460000240000050204009000108a8400022180010060020c00000004002008204000200120001801c4070000900400a0201100808a00c4012095080004220018842806880200200100000010080800000002001108a2200a62111144441210018051060202000000140400024c101081360420018044024005000c10c000002020013800040600020408050340200082050420006804400380402b00c808201350000000080000200490020822010004800010001100011904010911020066000018000488820100002091004004304044a0414220000400090000020090542042009000000102080880002000104000050050310010000828008880000900859320008001c0204402000000142a00180480024003412c48204010501900000020408228401800000040000022400000800009800004400080024100010000844a800018440805000200020400410040800080a024041180000200010308821000204c01000140004898025848006902000000002002000100441c00000018600000000090000c0080020020005222206000001002041000000400441000209008241041080041000200980c00000260220000010001826000880004e100047020900441000046c00221100000204084001800000000200000280800408000900010004820080204008000c002004000000000080080200000008004a41000002244002620210100832412000000044002200000010c800260010008001c0010000002068023000020020000150084c000001000862080040100108004105000002c0000002a030b50140060220010400005804841020022004000060000002030010018235010048044800a0010000c080000840100050044110002014464c004420041420001000080482204120018810080022401000100200400a0000002083188143448402202800080008040010050028040000000200400311a012024608401190000000a00160009200500043100844000000120c442200208a008100000402804a0082086002000080006601100810008450354000800002000800000d20208c00200280040080100800020100020002001228c0109040220800001800008444128000240120011032050038a4342c00080104080080026400088001040000200948480204220001c8000800210408b006020200000666442000104000021400810c00000084200000034051200c110040000040010000120001010040800400c0800000000020200002100840000000820600210810862821500010010802000c024001220009004000004040180011004a6000192280029201010008081204082400000800000200b000820022a9001001000400001043004403204000080810000811440844200009400800880100402004002004018000440410310800000610206010040400141003040000040010608011201012080104040a00002410c00c1300000c0a802008040001000003010018a0448000a80512282080011a01820504040180300000252d800018421000001348006011018a48040132801000002461002000000a8200008008202201006000000042482001004402a00003140002000000002802001220804402880002001000408220000000009004008018801000c6220090400000008805008a8040310008038004800000020c04002200000400000802009010504100481e8002000500410008920843200008100005308800010821260101042002008110000b00020000ea094088820200003020002004800000140000200000008305288011001028440300040084000144248418c002244051008101000020002000611000d928080001090dc2488020020606000000000000800320000045202404828101004040002000c108100104401204900400204100cc008030018841020000000008c007a80100008400d1802200600000b80620a114410420000040c010007204040a000000240900200060220352000100002000000900ce0000044400180060890008000000520000110000260180000608020012010084211000000020444a610002801002840a04048041000080081002001802000001e902012300801511080000cc412208028010000140020880080408040c52000004000003108024c000006a000000002408800400a0e000022424020030034088080216000805000690000b24420052050000008024100000010ac04200000920400000442000c800000b080800004001200300400000624188000200801090bc00004100110c08804c0001c0004010200201000c00040210040080008012305110020843c000224800000020008090000000000910140020000801000000040104040040049018080000041810520014308001128110040820043080001022008800880010400000404020007240008020e10014409004500000810480080000002088000d01210c0000241020000000e004012080840030000008000004c402086002102000610218c000000000e3851014002008009840c4200090800800650000049004000000022002015080800018800954004000c000001440000180880240004000300000020221010440404096000880300000a220400200cd060002130501200012c020002085000400610c00000090a842020022260200088004200004311c3980008104000600c50820050040100040000004100008000014024000000010600e004020100240004002008820002a402e800000028020480808400060002001080a049018000004000000009201890002001080092220000140000101200000008000100000000080040024000008050000060800000013201300800008048012088008410088000c40200010920140102528000000418000000000008000200100000020004c120c8024018000100004800004c00c00040120110048882400002882000282a108009080010087000150073246a401000120004000800600010000140410002208200d0810000000000004082604900820200200100014083040000044004000000300080000810000060000202092000c022015882000640c0070000024004020001200001840260008000021c10400184001022002000801042401001040420000000040086108230800002882000042400000432088488000001005112c04000a400144500090001080100ca81002000140c080208000408010273a1000800262080400802040014000401010400020000002c010a0004400010001000280484001141204822200808000112240102602000000088484809807000808100d088080708020800400803040500000002014840000001c008001420461204000004000226000802000800082008840000300082003001102000010006c020100000000800000049000a00008008140030260080204000010004000006208001030000000080043040400114800000002210080408002040110026004808112801180441010101040810240250000410040000000000080440200000c20440002048208604900000200000020008a44000000000254d59020800000801684404640f24489080090000000100202004020080805000180800202031882203090c230005000000012000804001010040990080046000004860060014c0080a125402201080404088000500000800128820008000020200080000000202110000020200404000126002010410601028240003009040000400040a120044820000c008000010008003000a802089001000300201020400020080004600004118000024920420000060008204008000000222000400040000441022408400000180020c2000008102000440000000802020020080002804549048000200000060810040008006010000000c00001100000005000088004035200010211104c00000200600440a2000b000c0400061880450220300300000420813040800124092100110140000058830040040012900008001501c208811090212000000080218400000004c0283000d0087003104001040404000040030000200100088c988000008006041c5000009142020c2008481000008012b0190040008100e0190022200880005440400810002022824100b0002840880824001002902a40100050800442006000104000e22800000806000041004000802010a3808284089108010001000000030400004000200000020800490920480208a0818805880000000844880021000092004002000c08012000400010000180200100040000040022089804002200000400e134241a100010090000200a000990140000320086140188a00088026062000000840000610020008002010104009042800000200004c400004045020100000006000400800802418020008000001e30000210020040200200440000000c0241100a00d41802098400c01442d001000062c41120808900103a000100408201a4380400000a144050080226110000888000301800041c0000010204001100401050004000008203880a0080000004200008244340000400044888808c0040111022014008108004c10204022405080040015011005080402044004000800024e1026000a1b0410000008528000808058004404201002424440081a04e04021040b440898040d000051002001000a3300a40080001210010001000000801004002040901100000401900000004000122400a4482000184004210203401200040000001241a006000a8128004000044415400008400000001c80840080200308002b00400006008887400200810400240000082041904020c00209800400000208081000244011064000106981004004400621200080480000880002000000020080003200400c004044400026a00000a000008900400000240900000004832110000000412000040000043280005000008051000a4040000000841860004122800002000400620004400082004400021100838001800080100000300c00040c421220b80008100001020c180040180004b0211000020812340200190000010005086800480004480000010000100800000240000008400080020c00022400210108030880040820000002007000004800544a41a2410800140a008210002c01620084008084000020421000800020300015000412302400244ca000012040000001900100081000120404200004002001000894900218000040080000a0109004000010040020002620a00200002000143801804000001000800048000084000008000101064040400005151c0000030004009ccc040080004000a0010082202206493a00008060712000100000040001000c04100040500000008600800088000400c00398a18000200020c001000c09241c042022102000900080000010090611860041008404b00d0000c0004040c010001100800401100e0010002033000882200020000a029000200201030801418030044c80004b0191940290021000004850022080000840104000210100508002040200080026011000c082008812211104400902a82000012000002010040060c82410840000020008020c40040260000048128000003040281002009090008000204000a0003800002480004c000079c804040000420d400402000010820341000022400000a3011000b000110002008a001000203401000105480004000050a001008800800002000082044880240022040240300020071c400040100800000a240160400000604000401024e0000008010408106101004310000408800040180081200018018002212010200002000900000a80480110060040a01a0e0c0c0040c5402200408000b4002200240a060220400001100349098008004000204109001000201981400018112000000800002a81144600002202010078a4900240004012200140000004048410100400c0a1046008120800602100004d10340010020c400010320c3014002a0000820024028200022a8181083000008040000410011000022000d0414000004023103000021205400b0140020501201244010290030022c005002044101880200014000018340041000080140000500888006110000110480018400b02080800082940500104c00020088030000009504008082401008010e1235032009003814020800022000100000020010042886000001008000a008008200a41a6202808022088002000801041020b080202520500a0000200021015008000000000800821404324100000124031a08000020c22200000004780100010004005a0001000c00240801000c08008103000910a010000208484c2608000270069000101080804120200000920040000a0008004d0009100108100000800040800001000880200200540000148088041020000010c20500121480001000000010010200002c50c0000420000089000003400000384904e000080805000402010182000300100000408020000002048000010000808000040000041010004223108084800001111080a000404204000444480220011c4140001000100000a0804000c00000811000001a000c01081040100200182000a840d0000104000000200600040440440001041008000100210000401003200824020308010250080002100000808002000321100401440001100800120000000015064182a08080840800010029000000000220080000000200880004c810141102a0000000000004830402009100040140025000182021000200008002000000900060000010188804058800001000491190188080080004200820041090042402000c04224081420c80050000110880432402001050000003080004800020000000004008118010008008820640820001064480048000414000008000400100201088000008100000880800000000800611000000101800000080020044050000092004002000200400800402008100000022101000000c00a0388100401c08011811000042400201200108400422012000035121048008004000110020000500200100099024034012045420820640110200410264020840054080008908002012004044401040840100080000007018804006001200000c5001000108100c20104001c280002640000840104400200002000200004010080008404200600190a35010181004880006081e0400180100028000044405401015400a800001200002008602002000002090004108000202000220800a92202000cc440038802041400004300008a000c00000d041000200000005410440100088004010800401000882000000004cb000084000a0100040170100084000104810008d0202084010408800030809008000400210008000010100100088004108012101040050290800402080021010801206010001208802400100908000422840004590044000008205820400001000022008000100240420200000100002008e2280100200222040c000046404011000c00050003002480604430002002000124c4100c10700042280001804801004480000d00002a008004106000108842060000201808406080000000c90020245000806080000018008004642003000000043049200080080b484020008000030010000062086000216a0410824100088c1a0000000181000c020004103644000400824100402008000480100040700086000000205000400220000300582a002180104800a80000a800801481040000000000224028000801104840800080240418408024120002081000818004210200000000012588004042302d002140802001c484000000800801000044000200000005280041200150020e00200400a000122018000400c01000084000b203089204c90a002000500600600024101a008c012003c20b0020004001800143081045900004000b10920c00020088000100000a12001080881004000050000004401000420504001200104000028000400002001000001008100400018240c04002220000100220020000840402000808002040410060008000400004400114900100208000001000000220400001483408010460400601208000000000c00800000004100003000400501000300000240200000211030004881000801200002108010080082088020010204821006002004a000800000070004500000000020010000483000000042000000920000000000180086004010000400000011080800010000620120040020082100858000410001860011cc800108000c0600210000000040811020804042080000100800000000016000106100012c4800080100000021048210011040000141800000140040968010000040020100004000040081800a002c00080000000010000c0824000200002000094e000480604d2024000010010400002600000484200010200800050009000000c0440900010008004206010020800020400610000040800990808000880000800c02120008000d10440220000002840102004000400000000040480201008000008004102001100880005080004080000000a0080000001b5018092448040410a20802801103904022002020000000004400cc400000900064000040804040110800068000020502800120208080008024030100102012001210820c2800000000008308040000001000080008000440508800001980000082000100010000008030160005101001c10800000440084006004000008008021830010008002080208800002000240102000002008000c04000240300c80a04800100002004000200001c5800460020082404000200001044410001c900080002443000900040000040012400018262041004400000004000800020210140050204102108800000004020202600040200400098400101000043010041000001e8004010000048400801c009700820010000008000259210010000000806010a08000010000000001a3110010008008600a00000122040a00800810c08024000000000000000000cc020d04000002c0021224112212000820040000002000100c2040200000000048046a00480000001040950400080802130d010000450000001001821001480080018200000100004841004011208004203003004180040a00006010040102001002000002808188a40048018054801124001d0000800501020079008000602819080004cc02000000008401008000400060200010001034102004810a344002441480008823004000c0000220060808000000318ca0e000400402100040902320918000240200001419800803000000050820000300040018220000000060820100600020090000004000480000048049820809100000000088020400a30000004488810c81a0001028040008280401400001001625040280000a401000000420030e08000040024080004000000410c00c010000200010000041340000008110841102084300202000800200024020400104000000018008c1000400000000004810120040000040000200808240220012800240009104001702c8260000008000004400040c1a00000020010000000002000100c00000020204ba02400810092000200020018244002008000400102008100840c8010140008000001004380801040000120a0c00f00000000081081000c0001000420000d10201122044830100044621100008401c0100000010004008080007863000500200204a0180001002000218668200202140240072400004129804800000009200800002104000100c4810100280000c1146922420000200e90002800200e8000016024002700101d8940060000400900502060080402680008030100500184022011c064000010801000800042801004800000102001000000800408904180020000001882080280000002020030300800c00900001408402000020000800004401000111404120000025dc0400100000080420000055810880802000900000000000000080000200000000a04001000184000080200018408010000002000a0500000c64080042012488104011000041200c01040040039204064013819000802000420000400118c2002048200300200a008888000009810000e202006080b0864802810024c4200001048000840005021654016408a0080000048110028000400000c20002207340080100021104c2000001100000640080861008040010e4098000a0210805102145a000802402001000120900600500040080004000008f984280820000804c20000001000820000000008010c0180108b040200080850004200000801100084812e00238000802003010000c48434210000002024081d10000400010008000400200000000085814410002000840001221c00089020241000040020000084008c0e0020008008200814489820000100110000451220002080801a02d04440010600c00020022800060100006008000001000120044200100010054006004810031004400100108001081220080004186000018200820e080242001142482620b140602000e900204000800100200b01200000400810144202081000003c4300028010a48000000080004100400120008000222221000004000168141004208001100304000020190088021084002a0408040010c00000405101100044400004e210408a0000046800000200410080101200010001a0044022000022004000011004012200080004803058804014c080419d084811124220010804001002002030200000490000110000090040000402000401000a01004004a8029008002100014100080000449010000040002152082010c006c00034000400800182008080000000010040010005081008144000000800000020a22080044004000011041c12884000000810409020400006060041001001002000008000000020120008020004122800008804052a20002834000028080268253000118000000600d1202010000200200e508280020001000400211009122882020070000880822080008204001802080920080404000806000060a0080000800040a00800000a00000080000110002201000c0004100003002204830019440c82000088008000240080100000802000200002200c611030030008204001000128000a08000000040504088080c022004500108400248070080005019000801800e22000023014020004500108866008812807a240000028000a8000000540240004002002400000800810200940244301008120200000000204000000400a0850049000006800014800000000010040006000010018408020041001000500200004c800042004102400001801020008058048802001a0208105a18000070b12022a0048020202118a80404009211008b0240130880004000041499210810001885048442004210110008240000741008508880a4a0308326081002002940002040011100820860280000502011200000a004600000a010094000001000010424080000088040109000806006000320812a016200240924c0004000202400000c00148ca81a80000001290c006240a0010010040401000002800003045a52100000a400300000041000000000034050269000040002109000a00200030000040c008003190c0d04700002400000a500110000400060000080580044a25041000400045108000480000110180010200002015006441020040800484300000090448a60890120100004000d002104091000840020000200100100c00460050800160041804002206cd12008090000180008800000030004004100205412018004100c0208008001a10104000280300484800000000001000088001280020090201880a448873c002000c1402002000098064400420040000120100020801040000104500120000200800120002028806200600220010c1182008990800014100040000004000000019010810000220b00000400100061020000000c03804080001000900000260a20904108208022008010c0409004182028502c61000002120c4822a41502080000140288400000c114054904010000110003000104082040212000000044202008000122800241000000010000820008881c9000048100008018082001880000801000610400b2800000000100508010820004040000000142408116110080504003100000c94400000000842340206010600800400000000104010190009080a0080220104800000004820ac8060000004048504080230000800c1022000a0000004100100441020c102000004040032000005000002a08002044200010080000a004020000040248820009400000040388000110000200080c0004010008a10c40500820000c000048200009000008012481048002101040000820120100080041230000000000041000009020104004409100c4803082000000200c01121100060030000000444a88001480008840600000000000148100401a00400000300008180c00001010084049004000041010000600000000044384008080000c00440000406801210030000a608118001800420920001081404c2c000100600001800420202000200c201a004d00000000401000082000040022016b182401008305400800c0002b10800400001a0100108140c0000020000140c000089025a8000220016009020000110001020083100100200102508c24000000289505015c208808002008c0440006000048000020400640800008140010b20010280000000800600000004322200801000002020000480100040000025040000100084104406400000000108802010000004000c04801061c400041920010004001064800880022002080000104000301225200688200780a80040022401010c00c500100851000110009482000000840881480800400182001c004000020142210001000101000300100151000040420003005800685010000012400270001000080102010000012c8002400000308a42011004000c401011104000a02310008802200040800000008000000002000000804000022008300051082804002c42004000000080200c0002006000000004400810010000110030008220800002001008000a81000600340a0830000108004400c110000e0180002110022000101040800c402024a0100c001002508200800200020180284008005080800023018000500180124020800040441130e0a000081882000c200004000010900000090100180080002010801400806000200080088000210000801000220009212040000408044008100000001000228030080000002014002100d0100000084984020400008000283082081180000000a008110801000406040e01404000000000801a0802000088822002001000800020000470040100024d00a400a34c000000000024031040181208000010000c010000201400c0004000820000261d030001a040840006083202000320010424804400000808000002000408040002042020a00800404300110894000820040108008000208424841040140000080204036008222100840088000c002401100400092450300000800020102000013008002c00080c40840382200008000010405800081012000100000024844120088484202019200401e00c3001680024230000801800001000080102213440080020000001009080022008209060000000000006400004002011000c20840002100020008140010820088101042000890900200230840280112000000000000408080802022204104110000211008018000403400000000012000402000005000088000000012000008800008460a50080100220008c0404212e90810200050140194008040810c800000160202012840c0400000850024a0002200021e00800080150800002a30220908040400101c2090404000181000008400010a00000000000981f2201442401a004020c01002904a8209026011c21d0101920011008018026880200020040010010882001000088000210022010a000000070050c008400001001404081011200b00080000005040190800020a005006000010811000800406008026400034000802020060015200104804012a20102c100001041800900000000000acc04010400000510005081c000c840221200000008001100000024200201530008400040800224c00600120000d40000100080100202002c41800080000080204002000020181800040010200400201b218004208a04000a000080008083050801105404010008044110100441408052300000091000020000080708000000100c02000400081000050c201808008000028040800001c85004200010020204140000000001008548001000440800000c000018450081c80210020010810224a101048020004830000804c004240410300c190a01824200c260a1a0010010000111008000081001620901028220800004000420000402820424480021800880000000020812265807009000644012241a00018200480a0048000d000110004e24800008842d5b10000100200001008a10040100000606088204060000c41040000040800304080010100024810000aab00000a000000209020428200060100003000012028000308820808d0440000510012108800003118020d180013608400084000000004018004120200005900a120c88004a2f8000002004000051000304830028080300204200044000006000840110408080240004450000080210088820802a40000040010263008100040241000110041c0100004dc040404100090b209505102001000038030200100000000820030000802020040003002d0001613804001040608b00181018411940c8002090200d100000442600024000210111240800020071001201304100041900e0400000010014000000407608050090000001000410008006005000002434200800400804400080080000018004800400480000c024800009800002080030089040010404001880608220080800010402250881090804230004000806600000080980456200110000404040209040020408008a2880200111008002894900201802403910b8411a89400200a10b40c406408a208281010000000801e00820001100008315010000800000000000081000400a040902103601274000010000004028002c92010a201c000000010a010000000000000000044402080080080012110002110144080000008004000a090228c110000802090002020204080c2000002046000820200080040000060040000000400000000911000000500180000010200100080000008181080102010808080008020000000288000008014040830411040000300450001c104000200020920c0410000000c440a004018100808024000240100804201018022020408131000000008004001000480024101210043000014018c0600440210014200001002011c448840006102200002082000812000441000089008008001010001804010000181200d8082111804500c40000800d9012a8000850000000080048c0460c200001000021c021004800000008200100a004000200400100000060b04000002208000a0800010204018000000009180000020a000000400c04c001490080200000000804080400101000c000200500020012600020008202a00c0c340200c486c0201000027200114090c420000114400100086001401800400200010d1808800800040002102200040081008640110004031040002888000080100400530450034000113801000000040201000a800201800480100c00800000168400002040024401100908002c810c108000920e0051180083204b1000000401880028004028464210002808040940208000c001800000000a006001000005c0840118011050500881098906580000281410c0802000440120030000830088100044000001228402918000100000000060880d52000104089000000028204000c0003001208000800013404c06080281020010048830421201409202440204088020000001440002008001001018000e120872c00424a020142000800146001100202000021808800080008092010a10c022011400c0842000948014208801010810045096000900ac022200000002860800100200000080001000001000030009880800004000002000440030040c02040102088000000000c500028040c1002080010c10025400000c03001008002800088100101440008900008000000002201800001000416208004008420000008280080180100000040201111088605400008008020200200d120000800440480c000042882000808408000828000c408204138844007401000100121100000880832001210c812100402000190802011800000200000400009a049221841001b260040001a20545980000b840880180490404118800402200802000000008028c40800009060000000000001810004400201000004010000004064ec40208240800180189100004a4402040202a000c480081040008600000260110000000c0004080000740200080084021102104000010a300010000022504c0010090000412080c02000b000188044810080098420002240000980000c0000880800850040200120200020a200000201002034080102880000001408100200028300001060000813006010210108804000003000012900804012210000402008500820000400000040481048c0100000080480030800000403400402004400a042004400340000004100100002200002080000400094002028400001040120043200088100280204408008800240001080802040304090008001121010400001801b022400080480003010200440100900004402000000800030c2000441042441920601042040002311a280802400800008a1068002000115001860088400110202000020000001400100008110001200422440020100102092002038000010000100200010000a00200c000080000104522c5000012004010002000010100048000004003088912480d1008020005030202000488102480a204520c4100100008060010004030a20803440014086200090143490602000042800081000088100000600002860000400002001021064202402000044480a008000000001222020040460301009400000880001200a40040008090418000001800000004290480900400844144003040100200402e08202112a00400cc200090110005c000020000c061444020004800201890400020880520001000001004201840040c200822100101080042000500000600e00032040020110200210400200000000440500000002001228001000442001300201000800005000023090802802020054800600a000004020004008500a022000000280080c000200200080080040014000146008010400000000800000000000140410000000040001008482080902200001008032080008015100000000800102008010c84004410020001440050000004a0002220a900800000024804000020300108281804012c00000c00000500100120040001400000004080300402840040020000080018100010080000020004080c0048202000080000480000a00802441300084808128020000000000000020000002100014208001200000021804000200001b00412841090100108010000048010c0000640010068040008093021004800300024040001001090004016000100201002c08020c00840400000095320041800011000c4414100201000800000040001600300001800400000011000a0000402000000c0080000004406008000401200481200400000190004010008010000a12401920080202240100408861802001000060110200810054208100090081010820080c216820040001000cc0801200280110202020b0088020040000010a430b20008082cc10002001000d020000140001000408320190484042006800000806010000000001080100080088408041480004da504010002040022802200001004000500d0004018408011a04c020010000010c62083108120400108a84010280031824044004bcc0010008105004512c1000c1442e20024140020404000010210000000086808404100000080000248000000400004110282800028a4244480488310442802000002401a02881c0220020001106810a41200100280840a2010c440408010824802002002090104080400000160040000480c880088c182000110409042a29020200804001800540004c00250010410001200003008012400000d008811c10801004b804420000814400020aa00000018081a205a413800000408801c0202004012200c42000010408080600764008020820060011000112000101020c20601a210d1002000000804024010000501004d80000110008014000228000002a01e24d40200002440180000004544040208010a400000011460080320080008102000800200960040000000080484024011800004231090080090000842680000400900081100d008012c0000840046811108014020c010019204000000c410c088020c10008910808803001008508230a08a100a0022081000a0590041201800180440241802000001000100000410248020000027004020000004208000001000c8108010000a01000c01000100600410040000000040015000088003e00200804000001100818208300080000001804000040188c401400f000200210000208820dc400001a09008000001000800404000200800400008420800841242001100000220210200c2200480280040c001814040220508100414108800008041141000900822214200000b20098926011104411006008a0800100042100200800000008064005410001a00000400000022000006001000640c00400040a000000022000108406000101190000000001102050a80c00408000400400461004008009080021a40800910009101400040400002000a0008110000912140132110808040004009000000400c1100008004000802808000240008000400001200c00000104099010808200c820a0080400040040100020820014020400000000200488a312800208810a820402000200000040000220002408004414000210000000100800050050032182020090204605008e000001044c0040800000089008d002200202080002000804902008e00100181010960114040400054400100000a011000008006002302001000210800219005820100402805c0aa00400840804440180008198008000000800c8800060838000822284900084808130201100a020200c00800080480000000200228c900100058049051081045188002509205422221020000002044010060448052003809104400002800020011005080000000006300000901040207241008040000032012844002002000110080000460000021444082150008002500050c0404008000898400009200800004120208032000030000200000000004b00208020400a000100800400080008010810880200001800000400001005210021108054908005006000400000609049000008240200000080000820041020008812102000030024610100000004420484008004000601000c00080010044080000010200b210028020010845002002400820c82000120280002005120202840002420001b840680000800104000208220810088044800200000001401000c0000000401a2001044000200102081800070000000000422111028800440020000020010024084004002401800640000000102340000000002601007080a00000242200080b00080080200028008800050a10010002cc00001000100000100031000011060c00209110102000400984c800000002c089020003180800208001002a0020800200008890400c0800210000004b000009400202600400000030700001404000442010280808088000000402c00340800020022008010c01c000282000000000410040030108000801140000040000130250126808001400000202120080088004345003002020400100008001898100020040114002411810008c040230080a4010280008100012521011040004062092290108804015600421cc80400510082802005020400024920a230800408004c420800000508009040800002cc0300080000400100000408000461a201401000402240000200000200520000c40000004000503301a0883000028100018000800400000480d284041000010400020120100806040022009408000840a000200080000000c100a04002000108843000110811080400020084086004000400002802100401006008002001a000054000413800800000107088811040904045000080042000002010200601000020cc00c0000020004020400400883a00002081888008260261a00081000182000904000800000100002000180114040060406100005000500300400001484800080070007000200000000a0a2111400a0020004200000030400001204000400103210080040000408002000200019204410020e0804400608040200801200288380104a00020030100040022000a0505800280900000414000060010a00843020000045098c000259080a0040210000008010010c000000060001000200000240240908300800080000002006200290a02000400a210088a401010042210000202204412c0834c00200300000050800100800000894008004001001000800000000000280204100020250c00082020102d020106482002010482c000001020d10400004400882004318400000244001600142100100040090880060000100000000002306200820008400000008000260082801090440060400810004006c000040800a80000804061a0002000800000084000080030030000020802044000080090040200080099040204008000000020a0301888004001014070000042000000585080020000168000001020b020040a00208030000002008004008000000020041100000207100204000010100006510220040800040206002002a08600000001086598210220418c0000200000a024400000100c0601102500000000000041004002400000000400201010010040a06491080000c0210000a040004061000005000000a002090408000248013000012405800099010040000401050002111400108c00a20040102800302c1000160040250280050000000002060021002000200080800020020020002000334080200030401200ac1010000000004608200d43000008400000108108210000000400404144808002000920403000002500288101000030a04010c080008000022000000000e0090004c8082a21225800080800044918004216060211004a4401030000008400813100208020800001401600041284181080440012800802007000000208000000000410000004002001100002010208600c001002c1000000260001401a080c02012003002000000000800102404110080000008012a088408010668011c20000821410200e0000029009040401012004881000800000010204000080000020c580802089000000e0000000010268010c80004480240201980010090000a0000400406840004082001000220820006862018900080004500220080008000000400300040000801641420000014080002140002c40000000006008008190211838800110140002080802000a2e030800800400000084401120800050000000c8000402400024042010000020001000812204090000080280001000012000800081084802008a912041900800f108000020000c002803068000100941041b0000100040001000200000400000000400b08308234810000900601a002401012821206806000a000000000008000008010c000004064000024000000088404000200418900080000130108000200001203060100000500424ac000000000041000800000104040104200390003220000010011900112208218600010000000040802c1202284082404908084820820140410106643206010910e1140501014084022709250080180000804094408042100000820000409800000000000002000806843000c000080001004000400200440009400020008000006008d00010000000101000200000a0882304000024106203440041d8024010001403d000800101002203102100000c000330940000c0200000206800004632040906800410201090838050c0342001910400300c000428021a20620000006093214040000012081884000400200310400060000020c402200042184080008c00109800a082401031200c0010000008000303001205000444210020008080100020000003224a00000000440020260100246300000010000040000220000000811c40041040000004128000d0a042480000400200806000000041810c1002040000000000e2002000101004c01048200420800082000000800832003000c800400000080400400c1000005040000000000018000402100002124041101000000000601008408080000000440000008003082011286200180110a0820004800000100402201800400400014a80840201211091800080001000070c020000600382c0000000802c8c8830001020000a00041000194000020000008801002000059000082002300802000040002110000040044000002410840801000006d00100400040492001880081022ca20200058c40d0120009000880200880020c0400100000400200012070094004410224008000040060110000024901000040001a8228000005a0000080000d006400208800004d000400410088000080008000010200400400010018042014000801082028000011021109000888000000000c002c420400820080812400906940000018800508442000082000180a00a0048092000021092028000e001200041040980000080000420a698104000200c08014080002012418000400200421802020026300104481000001080800640d0240018422c60000100200000200000800804000000000114010c32800002001200180028080090010004190056002020000a104081202800c00080040200100000300909108000000105048000000000000110441220082000000002c8000000304050010005a002101040084000090480000042008000002042000043188182020012200a080000400010200102001c021800006c1220004001004025100000000201401400400024000099012000130040002000805000100428000010520040004820008000800800000044402085244010000004200004a06002d4100120840404010092000005881320040822000002080200000080091200402040000500080041202460000030100009304000a0084126004002000208080004001062000000030100018042240010007386002000a0090080888200000060100201880064080001098a0c080247002480204000408182040400c6200210400040000400a2408002010008005480011100000284028010000020480001001280240008e00200840082022008020300130080091000820008000004280104a0040400002102801000680040830084504a300500000118120144008500024200100000a0008102000810010a02c114040602028800200080105800000020812014c0000200013080101040012000000002090000000200001000008002008020089001004082020002084000800140000c4000000811242040180102400204400029082100001000400800410c50c00008062065014080004900600e0000084000800080204a4200001400005211102100c0000220040040014100048008800201008a000802400a11004000000100108048040041000000100022700401420000084008880020820122c0440000200008400004080000000024020000000400000000001000020102040004000080003000802040200008c00022000101041000088b800000406000200100460400860014040208030020000810042000804000c110000114c0032002003088800000000000000020100000004205050821400001882006181000000010ca0044006000002008800405100840c10240200485008010834480048006081080000110280020412402404040004248000822080015080244000048608404030801006c022012035a202000200080002804480400c808420000110020420240201048000000900000082000004e00804400200010040009000202000808040001a4008040200010408060027040802044500000000000028404214104006000240000002980202040048014014100004800044100008810100000060000000040002020a0020002000088440080210000208a44408240800080d0420000001006000910200000010022000008106020011000006000000a060163009002100190000120004008640200102008000b0000900000a2201001000a5000220004021040224200100000024410000000804432100018000002481b0006660018020440400085001a000011402208c20000000002100080504901204000405482000c8011048000420000481101410288240050100050010200002080354000004460000c0300202108008800402005a024400010085108400b820000200400044000010004a0384009082080140050240440020012c40800000012001100060100011b30080080001004008810430260200080400080400000060090004000808882340120004220008110100004024608308844501800b04804420020500044500a000000448802010400008008400000000a41c0122018024103a210004440b08400000081100c0120000108100008210040000001081002084000500000200480c010001104884000001084880200108080040044120009008110a104003004c2089206004800204430a0000204000156198001221c802180170208100000800a84110000800000000408006009908130000082402c0300180040820044280002002410110a0108008802610000400800002000100320000100080620022000000000200800108200081061000000004120060000000000320904011000708840059000004183000140008000820484001213912000044320089080060000982080000080000080080110000402000004001431001006804022080002002000011028002402190000180000001000400044221000208110110c4100218002018008000060012060000300010040430040000031000000002000000510048a200081800088210024014400004000080400000000000110600000081002280000881200018a04092000082540142200008c09e0108101109010440120040010000025001104882000c001202803c00000008020001004408018040201100208004e05000044c0024011010000000aa03090080000020a28008000000a001c00020000020110200220004100409004c182085004206001020804048240010000840c20000082500084400008080010000200080c04280008022000100880010080000608000291008000406188820800200310120082412000020020424000408000804401060140880580200020010250024083900040100000c0440000a0600818d0086004000442809202b008844000400180084882000040960900061024004304018700110020c000401800042029088000021406000040007080102018510880040050100188010202000081a10c10a0000020490004400200000040a011011006081008100002900200020000048048c040000018038011a020a000e5002040042022228000100c2a04146018001102208c1010010220002001802020c0280114820004000101000800008250980c100000200400800480041190008024009020800004082820091000011000030914802020000200c104002010003820004000200044008009012000000252014c000066000000180004400008231040622811006c88284000001400760981600000004200640810004020023800000000000244e809820000c0110000088000133821000000811040088218000080038800082410200004200a4010084400104014000010081002004000000080400902005001008004000080401020000820120100100a0000800820020001808040c200800000200000000064030000040000120800010001000000400220002010000002403018110010000000000044040010022a0c008000620000000420010089000040000015004840020400d048004000001000000e00022100040002004008080c446018018050040000004080016400000010000c1008002000201020030000804000106080806110840050000582000090000090846060602808c00a04019800040c200100c008000c000008008000841600300000040018428008001040001000900010000200844020080040240006000300001802002804101184020510020040000009000000000410200800004040080080044400400021004184001000000040001000000800022212002000900001205a0000204000001000420000001a008c00214009408a003500200000e1000020484004080410004004800041309000011000444c0000600082014000004004001004008000c002008800008010000812000190000800400002800000800000010000c0004080000002008808540000010a00200104008000040001057404814000100100000100200410181048002100100000800050712880020080100810401010000000012004041900a008000100020c304000040c0000040200081020000400200028000080004420000800900401000100000000090020000010820100000027014000c000640081180c0064230002480402002010000300900000002480042242244008040d1002000140008a000300020000210104444024029008049000844020001604000000991024800024013044804800004001800400422000000020804000000800c1100000300000000a1004020000000010000300801005000106404046008c0c000000010000020002482008400401900a400400403000108688020200790040000800431400014100002e000100000000800000000000000008000000020008686040000000401a0800545024204400000208006400000088004000000009000000020100304600050020400010840004000000020200000001c3218012800000044003a0010020000080000000400000308000d0040000008008210412040800c0028a0002386000000200040480001042883008400200f191000001490b0804080000108000002220c404002020800804000900080100401011100000012101000c048000838224880002000080182081120810018061440032006102020800504a00641066180000008008101000008041001900000108010420c10000000000000080022000b00000000004000000f4602001800044050000200609800004101840400080008084400143031008840200020808650840408020080010440000008c01000446012141a300001100045000400010408000002081010000040028200002080200340a080160002040800000200001100502024104008000200800c00480400020000080008310001008401040280200018008420000180080000000000040a002830018080000012000900600000800c00040060805080080020c002200808c10ab0040860084000000000800000028011000004000008b08000440010002081548000018001c200520010100422088084000800010080022000042000004200062002000420041001000088004200054414041d0180304010001000630000082000080200000400040120032200006010008080c026820000001000002108080080408000c000061020010034401004008100218800f01000c000840062002b0000a0000902100c00200040010200042020191080000000400e441026000000280000080248010000080802012200000f00418020404241400400000810200030004020200000a080a0000004c000040008100810000000040103c00800001400000000222300038008420020404000001000084c0080060020003298002200801318258881051108041002080004880004c0004088810000820400900200440900b0802820501009000000060a0100448104000020000800d0000000111056212049008801242a000002800114020400d200000800a4402110010001014000000108000a4040040002080800080141c0000000296001084000801c01200b0400820418004840080a009024820a1000aa100000d38001200220084104090000424000010001040000004000180000820588840800010101040802412000300002400910900480002146800202000000509208110460020001029040001018014849000041000c840020200200040000200080020040020188004c81201000414890210000021200142000808800420401a000402000c01000000110110020420420003800080028606c500008214245001000180200061008508008080000a236400010010540080408204400820000080003020404242080010800102000000008040428178970000003001012008240800009810400000204110000020001000080004002000a043000420604180410210000100000060010420010000000020681004008300801640008c080020000c508c200108d082048800000445040004100088004201010a0000080088000200041170002c40002000810a0810000021008112401810000000040120100100044040024120000004989009400209124040080c080200183000000008200420824402800205110c88280400820091c2008001008100000100110040082000002440810c004350281c40420008105000284b089b0000041022000048004200400902200400320000001a060001009040020460004004000000800d00820e08000001008046010001008d20500001080040200000905008800000210081800080020e00000460002190000082000080004122012042000986408040040000401000080040c820091020040100300400c00680050020000200004000804008810406200080120449238100098000025000080009000a000080000001200000200a2210001000880400142001100041028040029140000202008c00010081020401240100008111c028288100000403074010204004004109101500041021011088000a040100042880003008000102208002000100040030008068c103000c00020000000104001004000101a98090000000202000c4440320188000c0122000008040010900000081004042300040204008000408224c12701100044080141000000430006000088100000a0cc01a000b12000000448884112020000020000080000904180080008051000010400180080002288008602100220820600000004004000088000080020080080008c2141000020001204005404400001502005802280010000800000100804102100000400242001000808008c800031062222022090000000015481600400200000001001041008013004004420200000401022ab000814a00000804020040061004190008010000001001004900008050000000000142044298024412028020201020c0000241020080000000032040b0aa00200002021016028010080007000d00408010808000084011808000106800821000000421008000010280140884080408019418000103000102000004e2809000c201002013841000103640014261c00a0004000100201008021082140020000800004000201984088000600b00a90200400020c40004820148802085400081002d0002830010000240001000408819800000000400040000010001c0000001040008000020808c054404002181000c20001000000284020300010081002000810002005000908c000d02080420000004080200000c10040200402204402010412260c0200922200220040400042004080040300000c804200200a2804a05020250002084004080910400022830100000800010000800066000100000000000401100080146080608008c000080008800000012b1000004602800800082004080000040000048410000045110300404400c2000000000c00030c00000044810802020900401204108804003001000008110420000000800008000000000280042800201000002002120200c00080800000080060410200010e910010200000000240000120400a0200341100140040300108200082008040000802010218200c806003000410202000301080448e040110004028020a0200000e004110008a000080800010000d0000402004201040822020810000001220181018000000a020409214001001082000000100800600001000002000006080008000851a0028208000006007043808000a0414000480008800104091005c200010004010400000002040006100410020030011400104a8048820000089000102008050040022400900c820c800a0510500000010800000002406000000ca60122006100800000008404a061001c308b800020020004201c024002000000000006c002a80044410318002000001024100000020008422400a254832004800800000088100000d250000000050400802082000004400800820400010008944019020200006090000a28000a000040004411004000000281404082442010004010654c41019012000841000220008028210000140400802800018540024040800ca4022308000000000020052010100000200900420a080008850480443003040080204002010b000200008083000c8088a020404088400116189085500020004200001320000100102044040a000804208100000000a0200108000828306041000840040080100000008000a4100000400204034018000408080008a0001800008010800000040108800800580001108100299000000000840800800040048110c0058b00c022004b00908514009800c0120200010016804001003404040080300481018a5120000030880040200090000000211405208202001000004092020200000082280001000442084800200884020400050000847060020b08002004000080840c800c020090460902004000240000201022010001004201008040000000003a200008000000180280200380110040000846880108480149500088002051004020022104100290000001401403000000080000200200040002080003c4006009000098000080212000000000650400404020200080010021210006820002102040058c4840200140120404000a080c0000080080800002010110080008000000020000020020400100001048002000020000800000800100100000100098020400000a800404002000844080000100c00c001402403100001680040120104000200081200000004100508480400210803001000020080214011004090000844240210a80090704800405901020180060000090010452100c1002400040010000090400980019460830400401000000180100000c0002801000004000010020040600000300c82000010c00014062000801000000102004018820000803850009000a0204200000000004010001000e04015104140010000100400800c00080880100a0148088404044201010000000480001800c00040200042018084068010505000402000122c000a810800040000010102409080200120300008200004009800c00002109080410600100000043081004080000c0860080000004200100404009042000020100000000000000040020001000c801064010008b000000000000040400201280000020000004000110009000080081000a0000100001202008080081c0004140020000000022813018c01400000100204100121180000a20022015200418600440040000040208060810008001c08040009000018000380210908040000000852208b000004000003000000040003680180048200000140009900004402d84000100201120400710080000000812000100002000201a1808080042269800800000180040800060021042000000003111004800c000003a08a0002a40a5940801040000b000002400200000882301100091020042040a0000000020010010c08012200264010c0081020080004200080000a8c8040300000108000813020081800080000100400400008010800001a015401004804002020c0048400028000000c0060120010010854002404c284601020040000086080009000a00040140000000006040408808021040040004000204302000018008120409020080004043200c0002d000028048820020229000400c8000108044004024001080006180a0042040200004010100602a02400020000000920080200041810000004810000000020110000808070060006000004018300400400002140040400000408421000400102102800000100500001240108040000000010000025600600884944020100812401002010013400802001004010000800010000080880000001000420501180088800008000180068001002300204002040a01200c0483220400190000801881a04040081111010019c00021000008044104148000e400020219810202800082010004204010008008000810200084cc4040400800040000021340010108090000104f0007004018020020400000900004420c040100104000000090400008082024008800400200080144000044112100c34000000000043000105200020080000008004001a00084248284400800000000060110000100e2812009448000200800144008040180081100c040004208202002000041040080121000000004060820209800c1008604001000401011800008000000b00000002080000100000801466000000801008000c08020400000040030000000018020800410e000002020002021800100000200020028420008080088002110002000040481001828000246016001000330040820880100040300000000008420401046830402400020d50c4001086000200a0100800084244a28010180002801002000000400060898000000002903000100402800000180180140001080020210011090000046400280000048001011242000012000004b88850040000c0280898080c08040282020180680000000010419044000000000002448160a01440c8028811080808020003000000400801008400012e4200980048c00048000041020000001418003c480008000440021051380480000000404800020002000908300c0000008401a20004081004038001000000040008102600200041021a0020010000401100000040010044000020005810b14040000204000000220000000800000c002001000004400702020400000860005688000000090030020822000822400200009420a20004441442000c006000ca80011800000020004106860e352003c0548040008120400a4003820800b110000b044204124000810884040010140040827000000300030002600020808588200060100802100908180000008000400182240000080b00400830089080c42010100024d80280050011002000000490008000491800420001000010000800008220600000830004000020e400100000a810000010050002902840020002448081000020080002242910800890040024000800080242001000b1000004000818400500031001063002442008c81800000080804010100100108000000280a2048080000000080810600120c0000004020202800045002000020400000020080008100180204015000c01050820005004100000008224002003002003000400020100309010300001024004801488200801a000001000002900c00488000000008001068001801000000010008d01000000180000680000208052844224d838440904100001300100010000110020843008200004002300c300000404880003c210000020001828500144008060010010002008100008004a00020044830000046020000000206019200c200018000240006000124009018001150991080900136012818002621240000150080100080408890040018000100212090229800408040000024001002000040880201040004018206000a2005902000424900400400000100004000810800c80008004819000380194088b0c040000000002002801000800d08002490000083020000000000608804600008a1118400810008800010800d082001020680c3804004000001000000440802c020508c800001002400821000042110400402300d0000040024281040c000400c4084020700342010804000400081102080ca00c800028004444000000114041440002100000104011108603001900209182004020090000040010814244500002100221004160a00000500008100800000040000150100004240000020110060004080004000001401a000038324000e04200a0030008040a822026001400120854009012100000023000012111000008004084024000000001000310000102400042c0800c440100200114c80800002060000082200008380402600049004448008200120080008080000080004020001480001404010ba00cc00000000c88842001044088110020002800c010000010082040204011081681440208040012406000200008000a3080180000105060000200000484822208408580600001002050244000008a0020800000000000000200000c0200440210028000002120012102001210900290c006441100ea1b400a801810000018000000002100002a84014000240021080802000140604000c021013001100030368200009004204026083460000022048100012c0004000208200080210400080021104003100208000ab120880000100020800010082008c80800320100000000000400011000000000000040160401000000006040c000004004441a000a3014605022180108800610400001888066280000c0460022402008080010428060080604002000002004a2000000800000062000020800400000080180041210000012020300208000164400010820881201000100088440a00010210000800141820000348000020012000000200000400000020130c413200010800082100005100024240010000000004212080020000000010008880040041010200004400100910102000080280408064028000800000000201104800040000900048004001000400804c000400000021001060a0218000400000001006401000048000110200c0000880000200182840044320010400028000a100000880002029804004290901120112ec000200000021212008920402340800000001400800020003202490100000000001600080940500028110088100410200d00040088a180000000040420008000000004900b0400062222022181000100081240c030b100008c0022002102800c4410004040012002240800a0080120a042001080008000c0800880030020104210000002080020844016430900100411000006039006082001000024400002001c800100201110101000514c28020400020104000384a004010001134a019300411008011420800300100000010410a007280410041004000120081000000240210804003002904844808020820100022400188a804120000201040803520000020080087410201400022c00c020140000000001040090800000b2200040000220000a2004a000111004002220008444280088a2019000020190010880001040c00104000000010081800040000102106200012000040848c40208014010020a800001040040902000040904400008000000000000240000220d0a0200800400010001000000002080100080610030040010202101012008822204409000008400028008002004106080000000200801000001240911000004004001205010000002000806040020000110028800008042800002000610010800400000000002000402810001420000802000000080028090000000042090040100440a22080408130020000008000020800000020000001000300040005300001000000081800084010000700110800001040008819001000221002103044200c9040800000010000000000110800a294400004002422130000010000512004c800060800000000084002001000152020030004800000020001824000000408504022040850000000040832001009400112088200240000090000010006210010004000a00000200501082181108080400800043880000102120800c000000200021001600110080200004002048020844802005000081284000000001204820280000002080008900100848c0000200c00100800000080408004000018008008000008802000800000000160080048804200080008008440224841004094008481800020029005001900004600240100c0224800c00000000a1060180e0001004090120408218200001000000047080111802710040060041001001062008a00082084005022403100410000e002000030400402000020040088220000104428100088000cc000400010081000484060001080888000002000000920000025004203111862000010010100414400c0000102000000340040008080042008188022800000a0a6c080000180008802042000141204500020000400001012000040010405401840000041001000040068a20010081430012100022b0040042201044001012009100200c8a200801041020101200009a000800488402005000000110400310442109a0404000088800402c920081110a48022010080400100020400041220003044051a0000004020008082002200000180080101000000010002c28000020094040104402408011290000000020001000700300781100c110000811aa0430d4202000000208800890188088200301014050010008101c00800020441820491080809000442000434019000000e902002044140204a80304400000c1000000a04401200800003002020080008c00c000208008200420200401004100001004420000001080488004000010208a604122010014002000000a000000280100080210010801900401020100089208201020800000880206b1411000420881400900008920c08800008020080000000604410c00800040400000102008080a20800008800410100804000010200001000001004044000000000340000100200130102000040a000300040000082854000900800000208000000a001820c002903440060400004000106000a80110400802a84080000000198500800440000044040a08400001400000000800024040010288040d9000000000400030000060800045010084100c80200041124000300188d0000000e000000c00000000100026201028e0100000401301102411000000820008100092200000000c8000101041050030040000194000000000020a00000008000008024410002080022008004080000010000000000017002001000810000002820000000020002008000228810000c32101000c00204c206004080e0002089488100800600320800400200002002082010201800140410005802000280020020040100808280880000500000998020100000108284010020010822040000000004000480000020001000080108000020200080e00d00080000080024402021480241000003000008394650120000012100100202a0888008a180c24842000212010000409208401040002a8020908408860081504881040d0210005000002000000204800201802a40408000008000020050030829804080312208200c30060b8018111a0000102000002000200411004f0700040000000040000002802018c002000000011028012820880044280281280608000800000010214100308003060101050040008000040008a400100000000024021080000100040400020800029000008000480090001004400100010048052200c02c0002080000000028010824021080000a421000082780000800620900000080010080000000c010000022220014409084000801408a04c0021840010000100129100020000000000000200800000002088804000000000330500000012040820002000000800000881801a00002000000044140430000002c0600004012000004842800000026200300080a80406114000098000020000010120002200100000010250124080824140002004800006001820002011040112000200100013080000041408000000440241001204112020202208012044200842800400100000088000005010000400802000010080200100842040000022000008000ad00400004000611800a00000208b801082080000300030440120000006000010430000c040006083008000480000000010400000010800800c05080300800c0800000000000000002100842804340000090008000044000000008060100080080000130140a802000220100000004200004014010400080084086004104104000c100200000840011010004208000c0040000e040092110008004a000000030002a200210010a020401004810014000201004301000a02360a81982008100018320004228412204a80020880204c1000008008108600002200100050c81802140004500011c100684054010040002904c002c800011200000000c0d800700040280001202004080088008004211008842009000800020000021108001022b14002004200004103200580441240010100404000018041110022018408000040350119120400000000206080202010a0000001110800040000000004106014690080041008002084214001004c001000801001003000002060000012820408a0040228080000280002002800010000009000140400801288000001020000008200430190801000220680280010000102040040801000001000040000280200810000800000f382280000081024510e2401a0008004000011804000380040003040428001080101000201006004000600310a000000008800100200600000000015600c18300000004000220001000082104110008600080090040109044200008000010000a000400230101018848000138000480020082080880000400100100001824020040000304400000818000801000008260010210010408402041008000784001100110002013020400404000480480000308400088000088218100400000040000000024400000000003801008004099304404ae03180080800400824881404000200a120040309000111400804100004040002482008000a806110c4900469014208002c0008605012000200000c240102602040000014240116000a012040800001420040200082124010000802454400422822001040000000680168000101217200008900002400280804e0000020000a400880020011000100200f140008014500000a8020110200400100012c0080110020044011001000000082000800404a0000018304810400809040c10140000058010000020402a040800020000040002200010a403024000c1800440002083140000800130000409042000108080c400580a4000003002400510088000000000000004000100400000400400820000080080000008c0002000640000200c4022004004020000020004000000020000032c2100241800885000028022090002000102804400620200080002860821000000000410012000000081009100002221608200000002080004a0000000900090204028a0000000280000102020804020813000204a08800000400080400061080008000004004800002482920881040000200002000040640000040040081400900400404100080000107007090020012600000e001000122000000040180030028000004000000080000040000010c124010001900800010000000005c0400008282000020020080000140418220048300400020800882000020130040008400031000c0000000008800000010104102000200040000480020398002010000200000800820889a000800000000180000418200410000000085000001202004071010004040542002004010208880008892004000101804000400000020440425020010008510c012028000000000a09a205040000000000880204020800420004108008210800200020800080000125100008004460011040806106102088090404028808440000002005100600800002200494602280108000020400007002508082988880000000011000008042100000016800e011000020c00820001004410040880800091000000a0000220640004180005021004034000000202002800800008000400004000002000440900012300040c204aa2200006040002040800020400008211005104400004200800401090810064022181080020804008000604002c000003c002400242800084002040010050000040081003101010401008800800040100002a0801c0000030080044000000004081000b0500840002051048002000401004c00440040000080408000000080008830202344090200000220118070802000080204c00208101420000093000020004000820d0b0100028100000408002840a00084c900a0400001010802024031004001001000400004401100108105020c030021041084100002000124280100010002402020a120026900120080841060020001041005002000100002140200000001041100004002c664002400000a0900208104000020000431145002e006000804e8440004550605004206200000000059840800880040000100980000062001104a84400115008c004600300002302008104010048118002090020820c00b0200800040000080800082000050100000040801040000404002000020000200405e40102000040000420834010002010180080004008e0014200012440010000880880000841020010008048003090004004004208a601914200000001900a4200400401800c0208400000820001040008c020020001104014300228000012400900322820008102000c09028041400100080020340002820020020021184003012020920010200100020100000012020800061021040080041511008000c101008111010c2000100210c080100100c50a00c8658000003000000402204c0000000103444400808002000800c40006000044000340533088001040403081000c80080000000400400010840480005002300800001340081100040008010010010100002000100c28100600000009400128010408204c000040100040010a800018401841400800802a080008100000000200800281822000001044840000020080001248220019020140c300010400806002002400082094028000c0000000000200c008000008060022443201400080840100100060000320002001050004910408010c0013400010060203040020c00040200100008024484020148001082300c08c003310450a0044002401014000000021802002040004028088061020055080005000302204009004000044000000000080001040011c400100840002100020000100002000898000000002004080a0210100280802000022c0280000042802040001500002050081a41000300080008000000100808304000108200b404130000000400800100008100004100000040040110000000020820400c1800012020000444031001100140c020000052a100443001100002180400000410000000111080001003c800010005801000002208046000001021074440120006004000902a02480270444089041184104022010211c00500200100443481480020000004000040000c02811600822500002000102004004114220006800400010900900044400148040000a010080080061052000000000801010840040006080000406000080086000803004040428600020a41002880020402001250000482940188140410211000820000030006010002000300804c044000040010800d710800104082024040004008244000c10894080010201000858220020030000604000101806a0080028400000a3800000020042302200240048044020a0304420d10010000090002811000008000e200040000004080048200ca000468820001044048118000400620022880008000004000040011043000800002101100010288a420600980000002041011002001008020004400000008000640006015210448028240e00208120121010002000802005188000801604c2000889204000401002000040209000e880003003000890400c00000840028003000080001042a88840820220000050400008001c10400200100008000800460020000098808016084800004090240000004020408002401402000082000004604008a0018422a2000408c0082080210108020061000068244006220390001000280190a80802400000180180201000888200900280800a040020000008004404042248090004002011008060400001004443420400000c12c0022800008040821c00801b84001200500048010020001000010c1000a4001804102000010000104a80000900000630048000004402801215c081c0500020001250029800480820808004023021820200104200100404002011000400000400100480041024000088044030000c8000420140201040882200000801002020c80100a00408000000000814000100100940258021021c80042015800480411063000800001110000228110064110802000064a00000001025940000940d8001012100031040c13004010240000220040010220020202100202600100920400a01201110084004000111080402009000100210c0942200410200e00400850080002a0000080840020220080824108e209a21100220210000039040102003104000000100010100080145888081c440930000080010032080800004004400000800010010030082004202008000412d00001010802200100010108c304100040018264c00481004080001030804401443240214100000050206540820004000d000802004180040b00440860000061448003000200484924901828086c209360000900b1002008000082000202940400500229024481000000000040200051400000800000100880050015c5000892200c000000000408a01000102091200000200080000401004cb024649020000245105400400040010018001814000020102208004010104800e005800c5030012800430028010000040100310000908280011058000002000008040043100020800041086090002480424c002008800001024048040000000d13220da1400084210000000a12150800840090401000200280048200020020081040002002033204c1049808004010c00920007000080004100028000010088800003140800088c1c220430600c224f20c022000040680911000100014500204408000006000080c08100c0000000080000800408800400000002022198004210004c1000042001208208000804002002080024008000020024400004800440210000001801006010c00112020400080008c4010008000200c0040100000004000c200400024802002002000080200100221050008121009c00280080001080000041010110400402080818428100800840200580200208488808826001000008008202060002400020040000004006050002800c20022308100001100000052428a00002000021000600400900080082300000c10002400438040200002000000544460124160034000800880000800210310214a62000000009000804004c1041a901048408108050c1003091400840500c11a001001900401000000000220110001086022081400c840030080000036100001080c02440000c01040a00004080800020200000004a502000000080200220822208043288100048008084600011200050230200010000412820002200081003004250014008200010054200000202004004441c800004020000800820010084a00019008418a3010000000004089800024000111011014001010400840000204022010000300822100a402250821000240009200100b0400020400408000000080008002400500020000000015a080824008042101444180000010201018000120005084484008404001000b003900402000040002c000044082c812118480004610000002280049082010088208408010007000602684240488000208800012020810004000084000401051000084100202040800a482128003000021001800206c00220c80000201820500144001001001408810400008a0036104a00041141000c0221878088c0000c1060c00843000108000018812161000081602000100000004400001000324402060020400204000000040260248010001090c00303c10046020724c000400800004010002420800a010240021004209184000a00091005820440002440204500432040c000a1001218000060208a010008a004800a00082c2000010008004000000001208180008008a054002000000d4004040808400204000000020000000044008620000453a00000200108010000800000224000004000004430000080000000101100000002112011801642402901002205040008400040a60001009000a00500000c000800210a4019000000110005000000000120001000409240000058032802480014801200040d0008004820400200000000401300820214840014008004010606010221110400a080104808c800208a008c52008e20002043201800400000000120c900013100442000004012601008001040c00a009402d0900000002c200000120000008032812003486001000110c0822140008010122011a0041140000224582401003000390024800c00a0010804001200011400000080000000080100510000000006501020080040280040904440062002242010002028218d08000020008820204020024009204000104084a1c411402010810002820003800200080001241000080000104028802000000001020000200018a10000044020058c7000820600900ec8600010000045234011204800804800101408041080000930840002080003084003002000058400000129104080000001000004a820450044100405082380400000800010140000000013000208000402808480090080000808040130000c22820d214000010002300a0000000050004040100208001404600800080080140001000800930000400012a080502149006000200020000400060000081060200010a1082008400a48470a0082a005042884f0060808801104018000808020002428a000804822240802280100480240080a0008200888010080020812c800c20000000080a0200000840142600300204020c501210100080021061084000020900000000202120000a16008040008010800a00280114000480000210010043000a24000808000012000020202808180008040008100410b140029800b102000047020000130000800200a00400060020004080514012a48601c00050110100040208000031040000060006082100c0c2401008824c00000820540000440100010000014800202420a0120800000927414080008020400000000082001914000200088000008110802027a001201c06040c28408080001120117040000000010040000605000810010080110c002000000063850d08000110890800104c01000c008800110600000280080600596010220402000040043010080100448080060000000220110008019c09010300001080020000008010a04020000001006088305400100448200d9000000112000c02400000010080404a04100000840200040380200000480100a10000002111400000000001042800980340212104188084000000000d0700022080218c0000100020002040c000400000164080092a400900124104004020030101582100201058002010c6002f100000010222010008820040601240c0040a1100800000008000109448020011202100806001601801e008c20410004c400000000000c83000000000040005001002084406740600000801000300000204000222000900400402c0a0840800005008180180130000018000000000200000008050000000c00880008000000442000040000004000008100108020050080018240800001100100008e20040000204000100c0800400000000a0400082011084001245200b004002001c0e04880004202011024068140808062840000170000008002821000008040008c41110080000211100000400182c00090800002200208240980000990448000002800408000480100000c080c104000401834a0040814008a2c04201600010010210040444000000000100004a48011230400440020010000c0002c0120204020000202009034012544000000081a8011008c0403000020089020410024501020400100017204004000a8004886000201104118040000041080080000400200000040000044000400110062825820800009100002005810000c904010000c00a000002801000140080000010242800012000241000008a4000000000002008040000a00003064581041094a4a0b00101012308044000028000041d00100c010084200200062000860004120988084100000001400821308a182082c00102a810126088053480000028422000004009004102808a0808000004000400811043020080922502000600200422041000040044000c000010061842008800204a02040020000810030084020a32c41001204900000220c205720500800d0082c04020401050000204200c000004800a0833428000002a0060008000024020028004100210000004812040a601401816380080204ea011004904c04090281010002000000004080200018008a1004ac2100008080000420011000100240000010800028120101000020220080204000046104300000006160400000000030405080908002a018000042100400c5008000920000006000040000100c0050031400218000a11200200240441200040042108022010a0b40004004408c00200200050002800080000004480400105401102002100000011428001600404082886495104000001041000002004802200006028040000000049200001820c88000c0004000624000818008440000000002b020026002000a8000040000a0b104412010010000480000000041000654400000800001044480000400200c10000805068000000019680a03401020c400000801a1000680830100280004080204850280108040130200420098102400024401965400880100900120000222022020200142980402c80b0006000000c80080001880c001002000000051180008124018240800020010048902040000008102440000000080002800008000000000200020040004a800000000200000494244181320000008080400210040c0004012004816824001080086080010100c0088800000880000c280900000110614000000100060006000001081100000200084a24428002000180040081008048820b810220100201c004108010c80004012c04140020360800404484020009001280034011320800000005100080800900000800002203001200084008808000020820903610a00208000449a200000000041c005010088920400000244300408020c080030000000c22400002000305003440400840020004050404020a00320100803043404060114008100802e0020100091a0044404500006200004c1010090280418018000884e04045014000100200020888800104012c904440004208101000060111180400000410086000004800002820084080004001005202210000001340450803430000000000000200000320200884808000002008040100020800030c402000510a6040800410215000c012c00015800810208900308102320092000200c812304280008090008010001822211800440883050000910044042026d05c0000e2008100889c04401021401400400180081200304000108124840000001003000d090082000608260040100440000001005200000822200100001400222000045260000010004004800b046004048008420820400060200a08000024600010002060040c000400220001008008a0141001000000004402800880c04001100900240000184002000800000080000180389320141000001005003008000a90220020420402140211480804100000000480408201008c0222003040000005500000104002c000040200003020610018004804001001040080001005308432000064800042000080018508400c00200018404040204114300000002042000c02400044206c000000001d009000000311410000002900118000000200102214c020202004080204000104100400608008008400088008011001c046008100a088c242402000000080020000004400200122d000a044002004011c0840000000200212000043000840800400280100708080a40004010421810008000c00621400800000042003000910000010048500004c404100004800000000c5080013018000001802840801880a08000488000020010020000000000004820110020110c1008000001120c01420080000081000000010008200962808100100000c20000c0000488284880001010046000103758004805108204000002003d801800080101840308120031168040052100803a80010040300040142948012000028600231400008450000400004400000001008100a0400000c800420800200d10082040190002240000005000848c240000900007080143a05182020160001040080416000224800000200018b00080604520800008040001000000158400014180080200000802001c22002ea80588054a120080404020018000005802040400010c800401600200460040041000040010000200840801001000000014e1220a88004040210202000000004008a1a048106000003c1020040059060004010010014040084020300d02200000248440054001825000c10a0001201000c1801c072083800820000000902414000003880015840000058200610a204003424800800000040000004a000000000000004000444010001003125402000290000080000090088000400010118000002000000302c00000e200100412000120912858000004000405800e21a012d000068020800000408002001101002020089010008034b204020d00000008089004402803200260080e00010009060183054088064000600184260c48260d398450802180300020018001200041a20402040c022028854083232804102000000048045000009429000020000000000000000220408d1844204000040c046002104201e0802001004400384000211080050000011080800002408000001004000008022060200a100200402025004042000400140001801044082200100840108050002090200402011100202080001000162000400000080028018b000020098030000000004000000180608441020800080000500440400400801000d009a00a0800020040602001408028000000300e0000000200000284000030101c10010480120010080104146490000c000060101000003500402000a0029042408100804410001000210e0110018000c000012800005000000404000c0022000910004820402260c00c02008010180400080000033009002400100000206060000019009002004012010801001208c000026422400014060802008014200003088000006140e910200000200903040040004000400800008030000000c00000001008191000000700120800150003010040204402008022000042081000000004000080040820000000000000030100808024002a24420800010202081100100102010500108020004411028040482100201000610c00000000090004480008800200009000422142004040000088200248d00400002128b20004210418d000c0042104034901400012041804004a0080018201002000003c0000042040815800410178c002008210c0021000002000a943000220e003014010200a10024002a000020010040000c00431220800000000040100080001211100001400001005c040081422000100400220000090420c62000098899028010000000120200090300685008000241800420002282502004a08000800001004000192200810000002008040020308020009c00101850200105080304400500902004480004042524018008400090100820004400008008450010020000008a0000210000894000001040000001510001010800004001110420026800006056204a04200000040010040800000004121008000600008801000008102000504420400140400840800000000100015400008000c400100021010014044000028c42000400480906408000200000402804101011000802000140000000180020000004208a101000080020000041000081312c8900020800200080a88800001818820480000185080a80080000018000822683008140440448000408022009a02110000d0092288000440030210060501480042008800042180200800180824590000182886000180483422603100040080006040202011900400103008400403320088080c0000521100480640092190008200860056c40002400100002080000030000008020c800120802800100000124080080001100c03021010010198020030002202c080020005085a062403102180d000882088100488602029c05000020800494408004010800810800000800400040820020168c28002011000020100000002b0096004010009044000041381020000040021008808060004002007d8100004144048000002000800842801020100680000200030040060043084000000000110000401520228808000242504100840094000400080a000412a8a0404000802501000002200102044018008102008800405c240831200105200980004108600028800002005133190008818200132220202000002088090418110410030400024000004810804010400482004110010004424000410800500040080050411020010010844000200200008860a4080402840022010130010294220000000c10801300081000003044400000000503100480c8080012a090000002008a0010060004400004008000420000904080000000c204c00010010000d010041304110004002006000004810000c000880810242000c404a00080200808028241000820002022010030000e044010008800402020240000a0000021020001122410000481b0020222001000000202c800004004010300a00022408000011800040800101002300000800508bc07480000c038010100021000c10240200101080028014020880001012a04040404011210800051020008010800840808128080028444014504c00029400080081840302100000a40480000400041000204131000220c01080281040041020218040000a0200184080001408800000040001018008000870000000c140202882000084600400001434004020001100400080210400a00000101080008002000600000440204000824000260800c00400200002008c000004000000080900040c202000020000000081000040004008100204008480004801b00000248010400142240020004120415000420200828884112000900088800001000083380084002000480c200020020008246000a22088000412203000028022800621018d2000400008006002811041800c082e0841080400036010212000c00010200100408000021810800162c003800050000000033008a008022204020f0003002000044210208000015014001200410a00200200c1a1c00000028140004000020021304040022088185106120010055c5c000402082030c00200210000810400040140000050020a00c004180104000001400222008124010400001800081041082118885c000100000020c078021c110088408400004049a1000020401880010000141200804600405200008001000000204000120013006822000100300920080008c404020043050080028000002111200c00601420800000c00070c0800481220001b800006489188320042c01030400080107010000112c90503003800180620200000400000020010000400002002400c800254102080000040860110004804008091401002040008a8000820025000000000410000810015022200840080002021000e00420221409100104440001010004000000200104c124105701104c008014400408000000042000814001008088048c400220130420c000228000008806441a1420011240118008864038926000802a0220600000c2220400000001000140004080094010585018418001082020000044008000100008000412081004082001000200a1000100008025204000000000041804404800009004000000261004110208300900220140012044004008210080200c0b0003808801101040210085004200810040405c200cd042004812100882621047800084000086110001000900802000a00800480120020c081228000021100060180018083004c000008001400000821241c002002002a0110040802059001001082000100003024c921800c404400a20780000480240c9040000002000588086028200581484464000000224010111000000980246090040000408000e0903088080004810008222008080200005800000000e1114012018001000005000080204440010100000800012440002210708008200c0000001002008200c800018541e4082088032219220242024801000010089280430040020010002512200108008ca2001044100004301040500020800004000104006010501004c1040080080204004208001082200080000344418060103400c03080202300a10000a108108800090701009011018247032a0021f40080200200080002014021022084482000004400c2400011015000280000040830440410908022804000009c0204424a000684008404800100809000112000301220001008520800008004000d000000000400400841012000040102000040008a224040008a00b0228010600804001003000000080000540000020000081080000985002000000030040080180200404002008000000e010008009000000500100128004801000000042900410000020002a401240a020000002000004044040008c4222007000006404210001a100000000a1000010044010000400400c02080082000280200900080a340010400221460800058080108002401020800200390008000000820015000400020c1810080004200004208001000100800000c0116400000028000000800802200000000a180005500c3806080001200100c904600004700100000020004020000808001040a0650328114494000000000100000201000010080000021102040043000800410005042080000000101100400288821060010210810403000008440020010848448c2001081000000050100000010604000002812808280010300010200802004000180102011c008208000280060000000000808c0030120000809010310008820040040000000c04001008108040004802000300040000100800c000040000020000000010000204650000000200021241a40202210004802810440013800d0000800400000011006800c018400054020a80600101000008010810000220000000000806200104210084003040112004000040002000200000081000044280120010260400104012000122002140040800029a240290080000000080024108011012041c0600000c200004010ae20190720730a000b008028b006064020004200000088000011800020248420140090040800000400802140200080080108204114019809410d1010000008244226003040805922802810102284000020800024010009000004040008000201202103208001010a11048004126a021045000088010018200c402240080880504241000080024000a20810008002000904284008050110000a10000006000240000221028800441100103010010002030001000000441a04000020226000010088000000494008604400000200081000040340080000400400285002002040400000022323120042000001808400030449109000000208000100201004023002009100200008110280000020800581000a80008409914200c020021000000200180004400410010841240083801000040807b20082480804ab018600ca16002010401102000000000014801000880022006310c921404204008010401000a10240500000100002400080020800030041802610206888c00400840c180000001108188804002000a808000460001018840000010088001004021c2002000202401220800480401a010c000a812a08801a0802200010000041040801001800000c004000002000020004000802002004148080026220000002000080b04002904209010014c00004024008000c04000800040088000012048c000000070000108100000402100000004010000c100010100000820060220280080012040110840802000008000d0040090008002002110000808c10200000148010040030000000048400a808020a03020610048d00028000800040044082401000800c014018820000f0100220048060802400001620001080080204040a1820085006201200481601040240010064006800004040002c10084384c44068804208084400406500300100480c0000000210042680000840c0380400089101a00880124006082126400600a410200800443020244104080110224401024020000000184241046020090c200400200020200020000208108020240001843004000020300c00204001000840082001200384404000000004484070082404018002400088840060000081920018000061093060022003340000000080201001040006300000100420000f00004489080100803464224000012144004000800000020002000100388018100618400e020000001601806815100009004200230000000002000001841002004a900008260c602008211484e0000810040000028080880088419301042a002008108000020a2120105200005a028000004000802040000804840210100008040016120048014de2020010400020040080810800008010008002e8000900008046410088004340800010a0c5004000200000420004000684106040078001a0488010210d70280000002009004400210280a00438240001004040030c10041885442040002002005088300c120c0a51830101080184200400c00020002000180100c08000002c00104441008080d04000002428300000004000008100a001046009404400860000040302022880030001800410000000002200890830085400080102304040000888500830020000080488404002004099020083004080440200008c0004100800100000e82020300d4010004400d0010004000548850022c04080000080100000101400600d2008000924800200010512042048880080a60c030040000024000000100202a000200002022a014009000a0040000000100142006008003c01440181000b88200200440000400026001008080012001c0002010080000400000400b00004440448044101442000001000000002380020080020000002400095442078000001082080410004000209230288001041112000404400240800000000044183000080240062410000006002901000000a108000028c8000014008000020402000020bc000009408048020480248a8120020201040800805014408000c020000100c40270c0004400002020400e800028681004090004014082910088082040072400008c2080081006042002000100000822420000040c00210000010c0004040700000000045250003180000182110000200140000404c0044019088200200182208002400002020180080020010000000424040842400084000148018008012020001811002880401008a00408000c0800c82001080000800048020188000000c70001040902005040000000401409000000020080000000028000a099800000600801400802800342400c00a000034020c400060040911084000180100000020882160801c005000041400000000110230489000200001906002000514900850000000100800412000018000000c00000300004020030002c00440040102282180d00232000180001004012004000000810000223100420444200502018c1a8088000d4a0110c000008320a00c0008c1e0191080020081001028204000a11b460000800420018a080220021c000400000840020000040100000100a008130011200030009000001804480000440004000202000c00842000801001000c0200802402600601084003002241e0841820023100112b008004000111548800020400880156400048800018000001000044002008000100100201040002085000101010008000409a0288304020000290849408240808180000228000120000254002002401000a1010000200080010030004000860200180820080220010208c0308018204c1000080000000430a110001000c00050240000804050128160161002120081002044000080000480060004030080800009004801c20480600002400930008880001008011241040aa0000020010402080001000144008010000009403800000094080420100800041006000000200504201800a10080408100000004018020001100810022040000000004014020502148001000200000c0280012200008018808080080000101800ac02502208108002285364000110060000004004a008002880200800c040180001006002103004200000210118801c00000000044900000006180080800022000000a001040092a004a004001080080020030400000005008010104000080800100cc004401801400820800100000414c04000100400862002010808820400002318cc0820062142cca212000a180610064011002001820000110000000805000888cd1800502008004804203408802000008300020408810201810088024480800180084000040080200008000000202c000000002903040802001a020080500200000700668d54040002000100210200000000400004800000080000010050091002802100284606200548000050084041c044100000004802822040a10003406121108008000040000011004910880000000880040800000110000183010000e0200002880008000100102020200009208048640818050800280000000012008220098004c00060a0010008000080000808000a002001042000000400100421440000008108000312000088400802000010080040200010400280810009004100e8000102000006400000000000240004000100040218010001420080003200000404810008002011050500120010002811200402100b6332e1000002a20108a0025800400800002400401000021200040138142440100400000d0087288020008010064001240004001100000000080324000000000208218000a814000300000000008848080c00108140090000000100810084015000280404500400000500880420008052028a009312021020402402200100a80300002901080000402110004402031200c04c004010060a2018222400800c08902411004a00040600221005000000c0000440000090000080c040810180080000024000200044008000200606000200800181889000004010300c20411000040b08004110018040400183019000090100810100000441000000040040010058000200262103400000840180000001080016040110400a244c0000000042110084002e00010010001282001002101008248210000000211007001000900020000010200400020b1002000002000000082280384088800000002010044040100048419850000222000410050220048000448001246100000e00110020452240842008000000400a01d002402001205000001000820020188048a1000200440408030000020880484000000084400000f200004060001210084001112030002018022200401804400240190888000008893c800413100412080108200441008a3500310010028000004402040192014680800010220120000205000000000000a080000400089841c2100400094030020481100000002a00380900000012200000a000000e180488009800818148c08802003404004b08400200c0000001000000d844200a2410800070180001120122b1001020240040a0000440824c180000a0c300810023080800420810008000ae4420009008000002342100000440204800c0000000000608c0044818200a01000801000823000200080100741200020010800220002000104008000004000140000028000010220c00100080180400110418200000080103002422402202500808842120000021108200088088040008000000202054020000201008000022044454006000200810a000304880800002004000100000144000821c080000080a01840000080c0260c0010000400000422050060000040310c0104200590080118008012425020040800180300100101440124082804004304014440002a3080800210200000040002800020300240100200210804018088100040000604e00201900001000004060001220048001000000080018000d8008004001108818000000000c4104042008201010402300d2200808c490000000044105180040200522200100080084080000000114010080a019008023081202404001041000000200080000060000002001000400010044c208002010c80103d000043800384000003200800000008004082000202c4091000d00100910088400000002021004050000240020080404001048840a24001400310e420200c01a0008104080000d00224280041008c8100000080090814e03410900001200039c80000040026020004a000500110001c020011c0002814c0233401006a00200010304d1004221010010220400000000004000081010000220842002849002200080918000001200880442200014010689404400000005001010020040024044800000208884804a2110001024101020c08000010208c0004004022200400000820200ac10140003209000004400029804c40226010000008420ca2404410100100000011098a4000000200200208010000101048032000027004000002260180200301000010000010020800242008000400c806080908a000000c30000808000028520000005121000081001026840000020002c10102810000000025000040822000020088806200004088020400030400044880000000100018401000040000802012000006800100000a20028a0010820108124210020012904000000800242200000180000a0141020040084a4840341900980252500400040040c30080808400002308900908400260001000015202808002000001501800040000120828000a00402000890405001008180860000200008008020028110461010a21420001102000024008008080000800105804802218001c001180001a0080082024001000010000000508210000000000000041972001004902902300000ea00404002000020c8002020200140280200004880448200600c280a00000c90000070002012204408a08800820080000002000200008000400000001020009800480012200008002046010000000000010180084100100180000844520320400080102010200100e800a0410020684022000a0000080005020001000000004280000000802119090800600010500820062033098000800200440800902000800120408008030540004605310181000008c2058000000804000400c904040100041800801012200000000218410c032c100040010000080001200001000001441200c000020481601028080008200044010210000000000806010200000c8008000000010009800c5000824000000820000a06040008100006003000800d40400405400040200012000201b020002401000640204180000000740800011000040022400000a00000400130400082002008000000000041080002080300000200000d010102018048019000811200830008a8884010000110a41000822000240c000008080090020140608001000006400000808004c000008004200000200082210100100040000400083001062008000200010044000000140001008808001040020101000041002000000121440800012001000006408200048200040148004000004100054080b02001a446000001490800403000002050110044420000803008b02102800008060020160100300122001001400002100404000480420000c31040029000188020b00e0014004092706000800180002022008100100280031000018000043087100080200229c00801000000080010830080000c04000c082009100000024e0000818000005000400040419a280004888601600820508080840114600500258000201000040240100200000c280807080244110044000040103408020060102a0010448001520000604004000010000c2008086000c1448402000510400206080800000001005000000202850040001000800e0000002400001310040000080028110000100a81002022183000510008003010001001808044100102000840060020000001210110018000800a0050018004072033000895003204300800000000004040090002000008400000080000800822408300020000411000002024000208105500000001228a0201050d82c00008800104181300090020000000405300004200100308c100088c244400980601c00000000180418010004030881000c0242d600600000000030001120040204018000019200012780480002100200210040101800a1000008210008002820202202000006020000030000038004100001312a00000c0000008458010020842100882240c004202084a80a20040000c00022220200018281054800801000d009020000005c020001000900100000044212202044020000098820630018480800002002820420008440000060000400082000204202120000000108008000220014009004c0000044202085010020d80080204102002a000000004080441805c2041100408000000402000008001260500020000c2000000cc480800022080081000001801000c0480200020001122003400080004441000010448050000000800042010a0000800810012410d0c401000001a40000200201a0808105000108dc010002100010a409001023002088b000022004800400800000004084040008822440000000000100000c10810030460011800100081282020a0808000500810010000060401081100822481210020200052101084202002010800040cd01006014080022424201608100501260088006410400000208042091501041220040300210006208042c0c8408008020003884801050084001000c000501a000100c81c1080010004000000400820201800800000d8000002000188000000400822000020981414400010000300012000100b00800608040200000801001009046000b00100408814000a00100028218120410104000010000840000018012800080000821008002000002744000000024b0401000001000010206004000400404008801120804100000002500400d000000a000018200000800800000002280100801000038058000000600088108400011a080004080000840100000000230a000206c042040201280070000081880016a10208900030412062101042404806041000400c100014000005040004000040210008090401000000002a0000221220a0c180800000081020c50441081004322100824011404440020280100014100408000440460803000080000000210240001802004d0401000000840004802810940980060461000038088000004018114c0010000080008004020000014200100405004500000001200000002212209010404800800000800158200240400400000c00820304000200080a44c2020380204808a00000c40008160200106440000800a01000a00000000008040400080050082200012808004044810000800040000000008018018008088042088810000004500000200000a21820002000900a0e00100081048001000080440800270004258280004224001048000010080088000c405008102420020100100401184000200008200250010012300440004400c20020000000042404404910400c82404000804400548100188000001000080c018000000814a4000000801001008100204014000000852001a00000200024000090040021001004002304100b80800a5511000c0011010024008235004030810048180b8100100049000000001000000020205824c0000280010001824000801288100a004002a002000000588100400100820002099939582080008046184200aa0080402042004041061000010102814203098901c440400000225000880084140088003500400830c0000300000040001c00022048804491d0d080008401200832000008020010001021004080080046300230000480800004012000182100a98000c006c4002200000000000080001800824408220100000000040004c200571000000400024102000440202001640c02141000a0004205020100210480280100a0000004002320200a31041000850080004100101001020800800080114080012010004024008881040000000110800000540100060088000004000c001040000001c210220c00080c04182000100500200088020010100000000008000800e0800008084010000010a0600a832a900c400002082000004004c000008110600102001c2000000030000003204002001040000010202010001002420012005160400228040c100a0200000002310010030a008000034001080000001108004000312021008080002812000088a015000400000a001404840000403180000a0000000001040004200080040010000ae080604000c000100000000001000200180210010208010010020c0000e001004080a08440080000120010004000018001041000080128d80100418004809018000082010a00c00000000040800083001588021020814810210000008480300c0061000000002040120e0000004003014001000802401a001000000c410000508c011048800300002800009100000040041124192084006200800c044000c014008060002153c00000840600f802000004403b200100600a20200000220010408510060020060004510002308000580040030002004b080004024004010004004c00d01420100a0010008c0061200400a08200100244200025801004202010150000220001040000060000000a080010840002020008144002400000a200a000181208e000310050008a00000a088012040822001180042400011008008801a000000000014100000007020610000000188004020400000028a200100002840101880000004408a0027110000023004010000002c001208803000001008000000100000c120020080210800000408405300100030040000e800030200002920285204000209200804000000104100101800804c110200800420c0000000200402440120020400420010030004010020002004010000a04ea008020110000000001022109002000564486024020000d0400094000c880200000408210080008008862000204010404c00028d020003880801100080241209122430041002080800200c00200910c4042208410400090400010000102000020c10010040041110208008300201c208014220020c0004204000850000000022000001000205000010004820010001000c401122000340000009001208d2030001400040000022000100000200480c040c00000030000884000a02402204a0000180205400000a106040c002000020410000000000000000830410080a00220200010005003000018000028402001820100800200018510600001002c4020400000881020bc20035000002880020800000000000800001000480100018228009022a80053000224000801000020010102000008004800002010b00082008142018700200910010ca00008000401060080000024008010020100004200380100c04401019180065104014280900088401060800040044402000010840109048b2000004040000248000000010040000200001828004004016019004010031400220002041082000110008010042004002080310200a02100822000200009004100000242300000a100000230008084000001010000800000010040000140200088800840210802080008008000408000400020020000000220000100001c6002b0000090004140808042300604181004000020102180200280a10200040020006081100148020c100000c60000b004020400001040000000000043810400020102004008200000208811000020003810084400102110000800001200001400844b000000009805040006008002018140820100020020102420000004001408080403003c04900040000809000020200401000084020008100202000050090000000040008010800000021120802500110001c1000082050004021820040010000410040000080000811800080040200000010004054000c00000244000001208048040080a8900030a20480000101240002000088208004081042040420008000000000001020081800080010008100d4004102200039010008000820003280000b010521401000e00000000210421042002012000000c61000000600080200100030090411000000a2200038400401010102108004810a001080008320200003001400601002000210008000801088001060000040900a008100c080c42c1040000304000110900400000012000000c00203080010608200800083608b001010020410000880000804141100100800008230141200241010100310000204488a2008000400400018000102440000048017004000000022108422010004c800600020608000082000101050000100000020000280c2100400008032221c48033023048010009868011001083828122014000804020011840000000000010204008000000100800080001000804000002400000080304308005802412201288000480028000040000201082e01000041011200000040800080024080826020200840401d000400000480040000000400000010000820000040048c002015028028010c010008000e0111000810054000000000400106000000000180449000090840002100002804800081200100100088108009440020008001008402240a00c1041000010104009840a11501c000a00001203000429018b000200004101160840058030404005608a12000210000026040002080004008004010004001000400008c002000a28f080800080408000400080210000821424200018000000040008404000080430000508080003240006000092230304c000a034003004020040c05a0c002660100d10c0100100600a184c824102001001011040008000000020014080000150008a02040c080010200880000d02040048008440020082880008000110408831001000000500010100800a084400050031800008c460000080808010038020020112c0008085000400810040020000002000108210000010000000003088040082c000010200004001002100000800200010000820241020801000000000000000c004040011400021240102000226a01000800e0120b0400024000800600018c400004406400800053020019004000108018000140000040350012000210000610400220000046000202000280000020008600481000402008820001340800100800020400020090051120008400220010201000028062110004000013210000900850050000882900000024813c10c0209508240820000005000300200000a19000000c0001900040000030010080102000000010000080840000044042440032000c1600100008030b020000810441668000100802204880001800a5844008080018000200800100000080000010008440000014b0240310100000080222000006020000003000008c0803800000348021820002884101486600008010438c012140c41020800100008000008000000060201210018504010400c018008a2044800000020608022000019240100610054000802400a408800410021008800816222819088411000083000000000200088280601000080098a004020080420020030080000c000020000800016186100180242601150080004024026109c00100408020d000000c400200084005050242100000000204b0100008200000809800020001082008804800024013400013040088000080000212009040400010e02800010638c01000100001103044002280640614820802012000204600000c90068000000d890400024004080008626401021a8c04002013000480000100002000180000810010040044000009314000001c011008000c0100080010000850000200005c251088400002a1028040000000500008910000000240901000300300150008c004011088000190000080080c820024000004000a002001208401420920000000002220000440000520000041000845048005000d020400000c400200000000080040a004004128208a0003002042048a4800080802004002058120800000401c004818400024030002029000088010015242c0800002008010640000201204224000600a0080080048012011204402000000140082000000000888041000016410400b1040000000004000010884800108000008280400790000410a0002008000000304800100c02041190181004000200021100000210000000808804010180a022004000800000240200003000082040002144002000024100802e0478025003420320000200001060044102118014800000100041094000404018080401000881000c601211000404000201282040000002014000000400008800400090244000008020010311400c2248100600028e0080000b04400a8004004000a042433110000460001a4010000000040090100000000140010010000020064132041006000094408010802010880000090044508040000981908400a010011004004200600250000d0000000000000014380182500021100048081020c08200009207d00208104c000c000002008132008200c018600
private def highMask : ℕ := 0xffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffef7fffffffffffbffffffbfffffffffdfffffffffffffffffffffffff7fffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffeffbfffff7ffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff77effffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffbf7bfffdfffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffeffffffffffffffffffffffffffffffffffffdffefffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffdfffffdfffffff77fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffcffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffff7ffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffdfffffffffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffff7effbffffffffffffbfffffffefffffffffff9ffffffffffffffeffffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffeffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffff7fffbffffffff7ffffffbffffffffffffffffffffbfffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffeffbfffffffffffffffffffffffeffbfffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdffffffbfefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdfffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffffffff7fffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfeffffffffffffffffffff7fffffffffffffffffffffdffdffffffff7ffffffffffffffffffeffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffefffffffffffffdffffffffffffbffffffffffffffffffffffffffffeffff7fffffffffffefddffffffffbfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffeffff7fffffffffffffffffdfffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffbfffffffffffffffffff7fffffffffffffffffdffdfffffffffbfffffffffffffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffeffffffffffbffbfffffffffffffffffffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbfffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff7fffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffff7fffffffffffffffffedfffffffffffffffbfffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffefffffffffffbfffbfffffffffffffffffffffeffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffbfffffffffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff7ffffffffffffffffffffffff7ffbffffffffffffefffffffbfffffff7ffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffbffffffffffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffff7ffbffffffbfffffffffffffffffffffffffffffffffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffdfffffffffff3fffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffefffffffffffffffffffbffffffffffffffffffffffffffffbfffbfffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffdfff9ffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffef7fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbfffffffffffffffffffff7ffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffff7dffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffdffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffbffffffffdfffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbdfffffbfffffffffefffffffffffffdffffffefffffffffffffffffeffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffe7fffffffffffff7ffffffffffffffffbffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffff7fefffffffffffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffeffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffe7ffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffbfffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffbfffffeffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffdffffffffbfffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbffffffffdfffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffefffffffffffff7ffffffffbfffffffffffffffffbffffffd7bfffefffffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fefffffffffffffffeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffefffff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffbffffffffffffffffffffffffffbbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffdffffffeffdfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdffffffffffbfffffff7ffffffffffffffffffeffffffdfffffffffffffffffffffdffffffffffffffefffffbfffffbfffffffffffffffffffffdfffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffbffbffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffffffffffff7fffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffedffffffffffdffffffffffffbfffffffffffffeffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffff7fffffffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffdffffffffffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffdffffffffffffffffffffffffffffefffffffffffffffffdefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ff7effffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffdffdffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffbfffffffffffffffdffffffffffffffffbfffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fbffffefffffffffffffefffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffdffffff7ffffffffffffffffffffffffffffffffffffefffffffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffff7fff7fffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffeffffffdfffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffffffffff7fffffffefffffffffffffffffffbfffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdffffffffffff7fffffffffffffdfffffffffffffff7fffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffefffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbffffffffdffff7fffffffffffffffffdffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffdfffffffffffffffffffffffffffffeffff7ffffffffffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffbffffffdffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffff7fffeffffffffffffffffffdffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdfffffffffffdfffffffffdfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffff7fffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7fffff7fff7fefffffffffffffffbffffffeffffffffffeffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffb7fffffffffffffffffffffffffdfeffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffff3fffffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdffffffffddfffffffffffffffffffffffffffffff7ffffffffffffffff7fffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbffffffdffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7feffffffffffffffffffffffffffffffffffffffefffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffdff7fff7ffffdffeeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff3ffffffffffffffff3ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffbbffffffffffffffffbffffffffffffffffffffdfffffffffeffffffffffff7fffffffffffffffffdffffffffffffefffffbfdbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff6fffffffffffffffffffffffff7ffffff7ffffffffeffffffffffffff7ffffffffffffffffffffdffffffffffffff7ffffffffffffffffffffffffffffffffdffffffffffffffefffffffdffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffdfffffffffdffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffbfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffff7fffffeffffffdffeffffbfeffffffffffffffffffffffffffffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffffbfffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffdfffffffffffffffffffffffffffffbfffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffbffffffffffffffeffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffbfbffffffffffffffffffffffffffffffeffffffffffffff7fffff7ffffffffff7fffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffbffefffedffffffffffeefffffffffffffffffffffbfff5ffffffffffffffffffffffdffffffffffffffffffdfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdfffffffffffffffffffffffffefffffff7ffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffdffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfffbffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffdffffdfffffffffffffffffffffffffffffffeffffefffffffffffffffffdfffffffdfffffff7fffffeffffffffffffffffffffffffffff7ffffffffffffffff7ffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdff7effeffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7ffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbffefffffbdffffffffffffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffdfffdfffffdffffffffffffffff7fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffddffffffffdffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffddfffffffffffffffbffff7fbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbeffff7fffffffffbfffffffffffffffffffffffbffffffffffffffffffffbfffffffffffffbffff7ffffffffffffffffffffbfffffffeeffffffffffffffffefff7fefffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffeffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fffffdfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffbfffffffff7fffffffffbfffffffffdffffffbbffffffdfffffffffdffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffddffbffffffffffeffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffbfffffffff7fffbffffeffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7ffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbfffffffffffffff7ffffffffdffffffffffffffffffffffdffffffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffffffffffffff7fffffffffffffffffefffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffffffffffffefffffffffffffffffffdfffffdffffffffffffffffff7fdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbffff7fffffffbffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffdbfffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffffffffffefffffffbffffffffffdffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffdfffefffffdffffffffffdfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfbfffffffbffffffffffffffffffffffffffeffff7ffffffffffffffdefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffeffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffff7fefffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffefff7ffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffdffffffbffffffffdffffffffbfffffffffbffffffffffffffddfffffffffffffffffffffffffffffffffffffedff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffdfffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffff7f7ffffffffff7fffbffddfffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdffffffff7ffffffdffffffffffffbfffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffdffffffdffefffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffff7ffffffffffffffdfffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffefbffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffff3fffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffddfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffbffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffeffffffffffffffffffbffdfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffff7fffffffffffffffffeffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffff7fffffffdffffeffffffffffffffffffffffffffffffffdffffffffffbfffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbffdfffffffffffffffffdfffffffffffffffffffffffffffffffffbff7fffffffffffffffffef7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffeefffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffefffffffffffffffeffffffffffffffffffffffbfffffffffffeffffffffffffffffefffffeffffffefffffff7fffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffdffffffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffe7fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffdfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffbffffffffffffffffffffffffffffbffffffffffffefffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffff7fffffffffffffffeffffffffffffffffffffbffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffffffffffffffffffdffbffffffff7ffffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffefffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffff9fffffffffffffdffffbfffbfffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdffffdfffffffffbffdfffff7fffffffefffffefffffffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffffefffeffffffffffffffffffffffffffffffffffffffffbfffefffffffffffaffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdffffffffffffffffffff7fffffffffff7fffffffffffffffffffdffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffdffffffffbffffffffdffffffffffffffffffffefffffffffff7ffdffffffffffffffffffffffffffffffffffbffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffed7bffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffefffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffefffffeeffffffffffffffffeffffffffffffffffffdefffffff7fffffffffffeffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7dffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffeffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdefffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffeff7ffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffffff7fff7ffffffffffffffdfffffffffffffffffffffffeffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffffffffffbfff7efdfffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffdfffbfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdffffffbffffffffffffffffffffdffffffffffffffefffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffeffbffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fff7fffffffff7ffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffefeff7ffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffff9fffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffeffffffffffffffffeffffffffffffffefff7fffffffffffefffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffffff7ffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffbf7ffffffffffffffffffffffffffffffffe7ffffffffdfffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdfffffbfffffffffffffffffeefffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffefffff7dfffefffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdbff7dffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffff7ffffffdfffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffff7fffffefffffffffffeffffffffffffffffffffffffffffffff7ffffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdffffffffffffffffffbfffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffbfffffeffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdf7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffefffff7ffffffffffffffefffffffffffffffdffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7fffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffeffffffbfffcfffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffffffffffffdffdff7ffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff7ffffffffffffffffffffffffffffffffffdffbff7ffffffffffffffffffffdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffefffffffffffffffffffffcfffffffffffffeffffffffdfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffedffffffffffffffffffffffffffffdfffffffbefffffffffffffffffffffffffffffffffffffffffbffffeffffffffffffffffffbfffffffefffffffdffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffffffbffffdfffffbffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffeffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7fffffff7ffdfffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff7fff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffeffffffffffeffffffffffffdffffffffffffbf7fffffffbbfffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffbffffffffffffffefbffffffffffbfffffffffbfffffffffffffffffbfffffffffeffffffbffeffffffffffffffffffffffffffffffbffffffffdffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffefffffffff7ffeffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffdffffffffffffffffffffffffffbfffffffff3dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffbfffffffffffffffffffffffffdffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffbffffffffffff7ddfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbfffff7ffffffffffffffdffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffffffafffffffffffffdfbfffbffffffffffffffffffffdffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffeffffffffffefffffffffffffffbfffffffffff7fffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7feffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffcfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7ffdffffffffffffffffdffffffffffffffffff7fffffffffffdfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffeffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffff7ffffffffffffffdffffdffffffffdffdfffffffffffffff7fff7ffffffffffffffffffffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffdffdffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffffffffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffdfffffffffeffffffdfffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffffbffffff7ffbfffffff7fffbffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdeffffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffff7fffbffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffbffffffffffff7ffffffffffffffdff7dffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffeffffdffffffffffffffffffffffffffff7fffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7f7ffffffffffbfffffffff7ffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffbffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffff7fffffffffffefffffffffffffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffffbfffffdffffffffffffffffffffffbbeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffe7fff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffff7fffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffbffffffffdefffffffffeffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffbffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffff7ffffffffbfffffffffffffffffffffffffffffffffffffffffff7fffeffdffffffefffffffffffffffbfffffff7fffffffffffffff7ffffffffffffffffffffdfffffffffffffffffffffffffffff7ffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffdfffeffffffffff7ffffffffffffffbffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbbffffffffffff7fffffffffbffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffb5fffffffffffffffbffffffffffffffffffffff7fffffffffffeffdfffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffff7fffffffffffffffeffdfffffffffffffffffffffffffffffaffffffffffff7fffffffffdfffffffffffffffffffffffffffffffffffffbfffefffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7fffffefffffffffffffffcfffffffffbffffffffffff7ffffffbdfffeffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffefffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffff7fffbffffffffffff7ffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdffffffffffffffffff7fdfbffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbbfffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7fffffffffffdfff7fffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7fffffeffffff7ffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffffffffffffbffdfffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffbffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7ffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffefffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffbffffffedffffffffffffdffdffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffeffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffbfffffffffffffffffffff7fffffffffffffffffffffffffffbffbffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffbffffffffefff7fefffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefff7ffffffffffffffffffeffffffffffffdfffffffffffffffffffffff7ffffffff7fffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffdfffffbff7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffdfffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffbffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffdfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffefffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbffffffffffffffffffbfffffffffffffffffffffbfffdfffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffffffffffff7dffbffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffefbffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffb3ffdfffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffff7ffffffffffffffffbfffffffffffbf7ffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7dfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffffffffffddfffffffffffffffdffffffffffdfbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffffbffffffffffffffffffefffffdffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffeffffffffffffffffffffefffffffffffffffffffffff7ffffffffffffffffefffffffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffff7ffffffffefff77dfffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffff7fefffffffffffefffbfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffeffffffffffff5bfdffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffeffbffffff7fffffffffffefffffffffffffbfefffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffbfffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfbffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffeffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffefff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffdffffffffffffbffffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffeffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffbffffffffffffffffeffffffffffffffffffffffffffdfffffdfffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffeffffffffffdffffffffffffffffff7ffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffedffffffffdffffffffffffdffffffffffffffffffffdffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7ffffffffeffffbfffffffffffffffffffffffffffffdfdfefffffffffffffffffffffffffdf7effffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdcf7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffeffffffeffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffd7fffffffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffefffffffffffffffffffffffffbfffffff77ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefffffffffffffffffffefffefdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffcffffffffffffffffffffffdffffeffffffffffffff7feffffffffffffffffffdfffffffffffffb7efffffffffffffffffffffffffffffffbffffffefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffffffffffffffffffffffffbfffffffff7ffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffbffdfffffffffffffffeffffffffdffefffffffdfffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffffffeffffffffffffffff7ffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffeffdfffffffffdffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffeffffefff7ffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffeffffffffffffffff7ffffffffffffffffffefffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbffdfffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fff7ffffffffffff7fffffffffbffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffdffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7fffffffffffffffffffffffffefbfffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbffffffffffbf7ffffffffff7ffffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdfefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7ffffffdeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdffffffffffdfffffffff7ffdffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffefffffff7ffffffeeffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbffffffffbfffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffefffffffffff7fffbffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffeffffbffffffffffffffffffffdffffffffffffff7ffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffdfffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffddfffffffffdffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffeffffffffffffefffeffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbffffffffffffffbffffffffffffffffffffffffffffbffffffffffffffefffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffffdfbffebfffffffffffffffffffffffffffffffffdffffffffffffffff7fff7ffffffffff67fffffffffffffffffffffffffffffffffffefffefdfffffffffffffffffffffffffffdfffffff7fffffefffffeffdf7feffefffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffefbf7fffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7fffffffffffffffffffffefffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffbffffffffffffffffffffefffefffffffffffffffffffffbfffffffffbffffffffffbffeffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffef7fffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbfbfffffffffffffffffdffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffefffffffffefffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffdffffffffffffffffffffffffffffffffffbffffffffffffffffffffeffffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fdffffffffffffffffffffffffffffffffffef7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffbfffffffffffdfffffb7ffffffffffffffffeffffffffbfffffffffdffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffdfffeffffffbffffffffff7fffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffeffffffffbfffffdfffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffefffffffffffffffff7fffffffffffffffffffffffffffdfffffffffbfffffffffffffdfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffff3fffffffffffffffffffffffffffffbffffffffffffffffff7ffffffffffffdfffffff7fffffffffffffffffffdffffffffffffffbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff7fffffff7fffffffffffffffffbfffffffffffffffffffffffffffffffffffffffff7fffffdff7fffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffefffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbffeffffffffffffffffffff7dfffffeffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff7ffebff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffff7ffffffffeffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffefbfffffffffffffffffcffdfffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffdffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff9ff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfefffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffeffffffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffefffffffdffffffffffffffffff7fffffffffffffffffffffdfffbfffffffffffffffffffffffffffffffefffffeffffffff7fffffffdfffffffffffffffffffffffffffffffffffffefffffffffffbfdfffffff7fffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffeffffffffffffbffdffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffff7feffffffffffffffffffffffffffffffff7fffffffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffdffffff7ffffffefffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffefbffffffffffbfffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffdffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffff7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfffffffefffffdfffffffffffffffffff7fffffffffffffff7ffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffff7ffffffffffffffffffffffdffbfffffffef7fffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffbfffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffbffefffffffffffffffff7ffffffffffffffffffffffffffffdffffffffffffff7ffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffff7bffffffff7fffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffffffffffffdffffffffdffffffffffffbfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdefffffffffffffffffffff7ffffffffffffffffffffffffdffffffeffffffffffffffeeffffffdfff7fffffffbfffffffffffbffffffffffffffffdffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffbffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffbfffffffffffffffffffbffffffffffffffffffffffffffffffffff7fffffbffffffffefffffffffffffffefffeffffffffffffeffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffff5ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffdfffffffffff7fff7fffffffbffff7ffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffeffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffefffffffffffffffffffffffffffefffff7ffbfffffffffffdfffffffffffffdffffffffbbfffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffbffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffdfff7ffffffffff7ffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7ffffffffdfffffffffffffffffeffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffdffffffffffdffffffffffffffffcffffffffffff7fffffffffdffffeffffffffffffffffffffffffffffffbffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffdffffffbfffffffffffffffffeffffffffffffffffffffffefffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffffffffffffffffffdefff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fffffffffffffffffffff7ffffffffffffffdfffffffffedfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffefffffffffffffbf7fffffffefffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffefdffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffff7ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff7ffffffffeffffbfffffffdffffffffffeffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffdffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffbffffdffffffffffffffffffffffffffffffeffffffffffffffffffbbffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffbfffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7fffffbfffffffffffffffffffff7ffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffdfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbff7ffffffffffffffdf7ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffdffefffffffffffffffffffffff7fffff7fffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffffffeffbfffffffffffffff7ffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffdfffffffffeffffffffffffffffffbfffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffbffffffffeffffffefffffdffff7fffffffffffffffffffffffffffeffffeffffffffbffffffffffff7fffffffffffffffffffffff7fffffffffffffff7ffffeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffefffffffffffffbffffffbffffbfffffffffffffffdffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffbfffffffffff7ffffffffffffffdfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffefffffffdffffffff7fffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffbffffffffff7fffffffffffffffbfdfffffffbfffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffefffffffffffffffffffffffffffffffffffd7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffdffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7ffffeffffffffffffffffffffffffffffffffbfffe7fffffffffffffffffbdfffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdefffffbfffffffeffffffffff7fffffff7ffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffeffffffffffffffffffffffefffffdfbffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffdfffffffffffffffdffffffffffffffffffffdfffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffefffffffffffffffff7dffffffffffffffffff7fff7ffffffffffffffdffff7ffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffbffffffffffdffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffefffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffebffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffffffffffffffffefdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7ffffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffbffffffffdffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffffffffffff7feffffffffffffffffffbffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffff7ffffffefff7fffffffffffffffffffffbfffffffffffff7ffff7fffffffffffffffffffffffff7ffedffffffffffffefffffffffffffffffffffffffffffffffffffffffffdffffffffffdfff7fffffffffffffffffffffffffff7fdfffffffffffffffffffff7ffffffdfffffffffffffffffffbffffffffffffffffffff7effffffffffffffdfffffffffffffffffbffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffeffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff7f7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffff6ffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffefebfffffffffffffffbffffff7ffffffffffffffffffffffffffff7ffffffffffffff7fffffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffbfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffff5ffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffefffffbfffffffdffffffffbfffff7fffbffffffffffffffffffffffffffffffffffeeffffffffffffffbbfffffffffffffffffeffffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffeffff7ffbfffffffffffffffffffffffffffffffffffffffffeefffffffffffdfffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffeffffffbffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffff7ffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffdffffffffffffff7fffffffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffdffffff7ffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffff7ffffffffffbf7fffffdffffffbffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdffffdfffdffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffffffbfffdfbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdfffeffff7fffff7fffbfffff7ffffffffeffffffffffffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffdffffffffffdfffffffffffbffffffffffffffffffffff7fffffffffffffffffdf7fdfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffbdfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffffffffffffffffefffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffdffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7fffff7ffffff7fffff7fffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffff77ffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffeffffbfffffffffffffffffffffffffffffffffffffffffffffdffffffffffd7fffbfffffffffffff7ffffffffffffffffffffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffff7fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffbffffffffffffffffdfffffffffffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffff7fffffffffffffffffffffffffffffdffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffdfffb7ffffffffffffffffffffffffbffffffffffffffffff7ffff7f7ffffffffffffffffffffffffffffff7efffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfe7fffffffffffffffffffffffffffffffbfffeffffffffffffffffff7ffffffeffbfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7ffffffffffbfffff7fffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff77fffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffeffffffffffffffffff7fffffffffffff7fff7ffffffffffffbfffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffbffffffbfffffffeffffffffffffffff7ffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffffffff7fffffffffffffffbf7fffffffffff7fffbffffffffffffbfffffffff7fffffffff7ffffffffffffffffff6fffffffffffffffffffffffffffffffffffdffffffff7ffffbfffffbefffffffffffffffffffbffffefffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffffffffffdfffffffbffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffdffffffffffefffffffffffdffffffffffffffffffffffffffbfffffeffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffff77fffffffffffffffffffffffffffffffffffbffffffffffefffffbfffffffffffffbfffffffff7ffffffffff7fffffffffeffff7bfffffffffffffffffdffeffffffffffffffff7ffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbf7ffffffffffffffff7effffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffefffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffff7ffffffffffffffffffffffefffffffff7ffdfffffffffffffffffffffffffffffbfffffffffffffffbdffffffeffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffefffff7ffbffffffffffffffefffffffffffffffffffffffbffffffffffffffffefffffffffeffffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffff7ffffffffffefffffffffffffffffffffffff7fffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7fffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff7fffffbfffffffffffffffffffffeffbfffffffffdfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffffffffffbfffdffffffffffefffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffff7feffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff9fffffffffffffffffdffffffffffffffffffffdffffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffe7fbffffffffffffffffffffffffffdfffffffffffffffffffef7fffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffefffffffffffffffffffffff7fffffffbff7ff7fff7fffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbfffffbffffffffffff7ffffffffffbdffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffbfffeffffffffff7fffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffdffffffffffffffffffffffff7ffffffffefffffffffffffffffffefffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dfffffffff7ffffffdffffffffffffffffffff7ffef7fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffeffffffe7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffff7ffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffebfffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7ffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffbffffffffffffffffffffff7ffffffffefffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffeffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffef7feffffffffffffdfffffffffffffffbfffdfffff7ffffffdfffffffff7ffffffffffffffffffffff7fffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbffbffffffffeffffffffffffffffffffffeffffffbffffffffffffffffffffffffffffffeffff7fffffffefffeffffffffffffffffffffffffffffecfffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffffff7ffffffbe7fffffffdffffffdffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffff7fffffffffffffffffffffbffffffeffbffffffffffffffffbfffffffefffffffffffffffffffdfffffffffffffeffffffdfffffffffffffffeffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffeffffffffffffffffffffffffffbfffffffffffffffffbffff7fffffffffffffffff7ffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3bffffffffffffffffff7fffffffdffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffbffbfffffffffffffffffffffffffff7fffffffffffffffffffffffeffffffdfffffffffffffffefffffffffffffdfffffffffffbffffbffbffffffffffffffbffffffffffffeeffffffefffffffbffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffefff7fffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffbfffffffffff7ffffffffdffffffffffffffffffffffffffdfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffefffffffffffeffffffff7fffffffffbfefffffffffffffffffffffffffffffdfffffbffffffffffffffffdff3ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffffffefeffffffffffffffffffffffeffffbfffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdfffffffffffbfffffff7ffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3efffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffdffffffdfffffffffffffffffdfffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffffffffffbffffffbfffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffefffffffffffffffffffffefffffffffffffffffffffffffffffffffffddffffffffffffff7ffffffffffdfffffffffffffffffffffffffffeffffffffffeffffffefffffffffffdffffffffffffffffbffffffffffffffffffffff7fffffffefffffffeffffffffffffffffffffffffffffffffff7ff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffdffffbfdffffffffffffffefffbffffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff9ffffffffffffffefffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff7ffffffeffeffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffefefffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffffff6fffffffffffffffffffffffffffffff7fffffffffffffffffff7ffffefffffdffffffffffffffffffffffffffffffdefffffffffffffffffffffffffffffffffffffffffffffffffff7bfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbffffffffffffff7fffffff7fffffffffffffffffffffefdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffeffffffffffffdffffffffffffffffffffdefffffffffffffffffffffdffbfffffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffff7ffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffdfffffdffffffdfffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffefbfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffeffff7ffffeffffffffffffffffffffffffffffffffffffffbfffffffcffffffffffffffffffffffffff7ffdffffefff7ffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffbffffffffffffffffffffffffffffffeffffffffffffffff7ffffffefffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffff7fffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffff7fbffffffffffffffffffffffdff7fffffffffffffffffefffebffffffffffffffffffffffffeffffffffffff3fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7f7ffffffffdffdffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7fffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffbff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffeffffffffffffffbffffbffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffffdffffffffffffbffffffffffffffffffefffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffdfffeffffffffffffffffffbffdffffffffffffffffffffffffffffffff7ffffb6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffeffffffffffffffffdfffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7ffffffffffffffbfffffffffffffffbffffffffffffffdffffffffffffffffffffffffffbfefffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffff77ffffffffffeffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffefffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffeffbfffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffbffffffffffffffffffffbfffffbffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffbffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffefffffffbfffffffffffff7ffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfbffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbffffffffffbffffffffefffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffbffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffffff7ffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeffffffffe7fffffffffffffffffffffffffffffffffefbffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffefffffffffffffffffefffffeeffffffffffffff7fffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7ffffeffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffefffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffdffffffffffffffffeff7fffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffdffffffffbffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfbffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffefffffffffffffffffffffffdfffffbffffffdfffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedffffffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffefffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdfbffffffbfffffffffff7fffffffffff7ffffffdffffffffffffffffffffffffffffffffdffbfeffffffbffffffffffffffffffffffffffffffffffffffeffffffffffbfffbffff9fffdffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffeffffffeffffffffffffffffffffbffdffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffeffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffffffbffffffffffffbfdffffffffffffffffffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffefffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffbf7fffffffffffffbffffffffffffffffff7fff7fffffffffffffffffbfffffffffffffffffffffffffffdfffffffffff7fdfffffffffffffffffffffffeffffffffffffdffeffffffffbffefffffffdffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefff7fffffffffffffffbffffffefffffffffffffffffffffffffffffffffffffffffffffbfdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbf7ffffffffffffffffbffffffffffffffffffdffffffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffffdfffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffb7ffffffffdffffffffffffffffffffffffdfeffffffffffffffffffff7fffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffeffefffffffffffffffdfffffffffffffffffffbdffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffdfffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7dffffffffffffefffffffffffffff7ffffff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbbffffffffffffbfff7feffffffffffffffffffffffffffffffffffffffffff77fffffffdffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffff7fffffffff7ffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffffffbfffbfffefffffffffffffffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffbfffffd7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffbfffffffffefffffffffffffffffffffffffffffffffffffeffffffdfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffefffffffefffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffffffffffffffffffeffffffffffdffffffffffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff3ffffff7fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffbffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fff7feffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffdffffffff7ffffffeffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffffff7ffffffffffeffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffff77ffffbffdffffffeffffffdfffffffffefffffffffffffffffffffffffffffffffffffffffffffbffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffbffbffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffff7fffffffffffffffffdffefffffffffffffffffffffffffffbffdffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffffff3fffffffdffffffffffffffffffff7ffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffefffffffffeffffffff7ffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7ffffffffeffffffffffffffffffffffedfffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffffdffffffffffffffffffdfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffeffffffffffffffffffffeffffffefffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeeffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffefdfffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffefffffffffffffff7fffffffffffffdffdffffffffffbffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffbffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeefffffffffffffffffffffedfffffff7ffffffffffffffffffffbfffff7ffffffffffff7fffffffffffff7ffffffffffffffbffffffffffffefffffffffffffffffeff7fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffbffffffffffffffff7ffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffdfeffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbfffffffffffbfffffffffdffffffffefffffffffbdfffff7effffffff7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffdffffffffffdffffffff7ffffff7ffffffffffffffffffffffffffffdfffffeffffffffffffbdffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffefffffffffffffff5ffffffffffffffffffffff7ffffffffffffffffdffffeffffffffffffffffbffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffdffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffffff7ffffffffffffffffffffffffffffdfbfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffeffdff7dffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbfffffffbfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffeffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffff9ffffffffffffffffffffffffeffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffbffffffffffffeffffffffffffffffffffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbffffffffffb7fffffffffffffffefffffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffbfffffffffbffffffeffffffffffffffffffffffffffffdfeffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff77fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdffffffffffdfffdffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffff7fffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeeffffffffffffffdffffff9ff7ffdffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbfffffffffffffffffffffbfffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffdfffffffffff7fffffffffffffbfffffffdffffffffffeffffffffeefffffffffffffffdffffffdffffffffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffdfffffffffffffffffffffffffff7ffffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbf7ff7fffffffffffffffffffffffffffdfffff7fffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffeffffffffffffffbfffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffddffffffffdfffffffffffffffffffffffffffeffffffffff7ffffffffff7ffffffffffbffffffffffffffffb7ffffffffffff7fffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7fffffffff7ffffffffffffffffffffffff7fffffffffffffff

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1284505600+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1284505600+i)

section Proof

private theorem missing_card_of_slice (P : ℕ → Prop) (v start width : ℕ)
    (sound : ∀ i < width, v.testBit i = true ↔ P (start+i))
    (safe : (width+31)/32 < 4294967295) :
    ((range width).filter (fun i => ¬ P (start+i))).card = FourthWinFast.pop width v := by
  rw [SevenCount.Tally.pop_eq_sum _ _ safe, Finset.card_filter]
  unfold missingSum
  apply sum_congr rfl
  intro i hi
  have eq := sound i (mem_range.mp hi)
  by_cases hit : v.testBit i = true
  · have present := eq.mp hit
    simp [hit,present]
  · have missing := mt eq.mpr hit
    have flag := Bool.eq_false_iff.mpr hit
    simp [flag,missing]

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total

private theorem public_rep (q : ℕ) (bound : q < 1417710524) :
    (FourthRep.Reach 5 q ∨ FourthRep.Reach 70 q) ↔ FourthRep.BRep (240*q+86) := by
  have within : 240*q+86 ≤ FourthRep.B := by
    change 240*q+86 ≤ 340250525752
    omega
  constructor
  · rintro (lo|hi)
    · exact (FourthRep.rep_iff within).mpr ⟨81,by decide,5,by decide,q,by omega,by omega,lo⟩
    · exact (FourthRep.rep_iff within).mpr ⟨16,by decide,70,by decide,q,by omega,by omega,hi⟩
  · intro represented
    obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff within).mp represented
    simp only [FourthRep.offsets, mem_insert, mem_singleton] at he
    have choices : (k=5 ∧ t=q) ∨ (k=70 ∧ t=q) := by
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl found
    · exact Or.inr found




set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 4469 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1284505600+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1284505600+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1284505600 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
