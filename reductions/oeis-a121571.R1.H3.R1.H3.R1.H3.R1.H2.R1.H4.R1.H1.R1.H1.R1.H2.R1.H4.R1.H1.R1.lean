import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x1008004010004004000c50000a00040001200030061000200000084001200000010810140020458102211292100a082022010020e20022481082186200040910010000051005000a800021000044042420280004002000084400224003020081000804001040904100032161020800028880098802840210011024000900002040000002800008000804d8100160060011002000040800600120c020008020400080160000254110024201010400008c20c800080100045150290000c000c01001500002204000080100000000801010080100491200000038210000080000000000080400010600000800104048028258000000949110104200220485c040100300a089000000801800000000000082080000401030080a020000000200000400008080008014040009c4002220002201c101201040000900380104800004000000801000000200080a089a000080204004000c12841000080004000082440004000010040440001400010400002004102448004919192108c0002100040002100204810a040030618804000180880200608208000022002060800000010844020c018004020020802010100080004220002040000000080001004621601b000000000e008240003005000240020680130000804020081081900c404002000480004000c015800000901000001444409200120000000000820015000280000091800420b200180042c0220010004a400418002000000001200588100110000301101816004303204a26200100888801002190108400004008204040000c8164310000003023000000001004010100800a8080440001240411000006a40820100000008a220410002011074010840084448202040000c020800001800880240120104004320810101900044c0018080060034180000008880030008800100083028100110008000801000802411000904220008000810a000234040010010040000000500000844860c00080080210000048220002248280100009000120c4210102090400400e0040110414082210000001c00082ac010000000005212000002800100c0000026005a00000c04808002c000a0001008400080860081043808020000008080088020000003060000008100000000503000060300404314000000000008001000804001a08024804008140080000840008428008800410890081822000220480405000120003408000428400104840400001081000018414284208000300442200080104020081840488036001a001013060040000c0040000140222004200000010c00821200000140022610420049205064280c200841102828000088428902084184000012018202088003080800802022108021000020030000050044000008100008400040801800020202100402004a0112000840000680802000022040000000000000c00220000080100080042800086000800000100000300404118068000941200880088004402400002921001000100b0088060000010100000000200100002000000000080000e00000c0000008200089000800041800004042000000000400600112041a000d01020800004c020004313c001210012008c0002100000011400042040010008004302201000000440009009040005040214828000a0102000004004020200100000002408300488000040029091004013288800640100060b2080c2000800810080020480020d0020000100850000040020850040040410200101000c0240082080010302c0100040204042001408004000084100000518000002600a6008000040880000000248b0200050040042001042c0093011040102002008000880490407000400080880014000023000000400800002008080100020000060042022200a04100000820000820441100418004000924911842001104a0112400040001010118a00819229a00408a00001000004002000000020804501000004828100c010000000200118000080248022000814000e00411024440084080040008204002000000008800200808c0100043009940004000620104a00c80914068008000060000a04002403200214382440000004080081000114500000a0010100000204001029e08004003000088500085208010040060810004408844002181008001082004084280020802239c20001881001040cc0000645200040008901000000b01020288000062000000000008840066000001803008810e048124000009db000c4110000c32400001022100084000094008010c040022011131200000e003000004080800c004912400000400020400024100044000051018801204041040080000280308010008201000002c10000208000020a408000000084084000200010000000010801001c86050841000500800100800028a120001108008026000041401102012288080a88a00038000040825003008200304800001100000000040802400100181110020202000000002008a01000000a41804200000000000411800a24e12000200004d482040209002005000000801801100601000c2008060004000800100200009100b001014800048300004200010884431824000a20903240010030230328018004040000200008848000200800188000400000030800044000481104420010000208030610800240002065410a01001840300051000c00100100aa0801800410000002000010208000000020100104048224842004400c000000003000406000100800c012200210821810080000010000000000488201082100000080120200010000010200032000000400252800800c000600808c0010100010018a00000800400180000422400020021040106002044000800021000140480001006000080034a500140008210518001000402001200040260801420020404802001020404000408202480000208004830600800800002100282110800200000000030084060093004000820401a0544000400008000826810000021004c022300240d20900001200a828040004020880000024180000001880046800100200a00009010000062082800048000420000d80004a42004000580110230001041800104000108200400020000004014104090000416010020080202000000080020b09022018000802404121008000000002880050004104249001000800001020c2004410c0042802088120400408220021c01000000288100a080802200250010c200081701000c01200015080100088a100ca40000000220c0002040300010880000040080200203404130001009820400201044000840020030011400000881047121c00201100044240010a100800162000008000048080029802800c4001000000040001000000480800021000061040080000008b000488318080204009000820040010200120200002051000082000004010008820428010a000001c110a000200012020010400000001880000200000040000058000004100220402c0000100400b608100005050424800002829004384380000080081020000690021200c021c8040000801304080200004090402060002400800800000651280401440030042040000104008104a400230401010000c4200000400004400110000201420000100000002384800448003b110040108608008010a001090000020092800020020440a404400802001800001140002000000000d101018028800010000206a07081004090860268180051440021000003808000035000022100208010440c34801880200202000200818800400020000041400204401809413400001080520280204110048000000040204001000400120804440004000004008201118804800800c88680002640110018400002800204040008000511010800003000041000204022010084400900048034882800040000400400000040802043000400802cc02200000224c80201333088020024003008042040800008000400210000004060200c0705000800c08100110c1801120023c0508040850800400021e81040220008d0008001084c00438100010200041128880044000224001000408040100008804400100040080401022088206c00206e020040500001000200024000220098000400000001804404000000001800058004001104000400118004c0060000000980000802010a0004200000018001a0020010a0008020400010008060410088000081002380014400000005800c0980040021400000007000289100404001400030900400170208488224212081904000000011100008b0201202005840200001d001050420001808400002870288000002020002480040002880112408890400040005026400100010414c134202000400c000100042802510001100100242080000020019000009800900000101a000000400200040004000000810004800000000004006002408020000000028840100808002001006400010002400084268022008281841028008041c8c0047100289000000211002c6200408210008400000440800000100800401000070002001424404820600640c082a005111080000001c00050000080120450080021048000648010a80000000c80a51005000200000200008000120c4002050100000010199002002502000140300480014028185000004000028000403401000000800100008400002054100480004e00000000c90020000000000892004018404a80000220000680400100401100000160801000881240100200800808020000080008018000004040000203500a00000042010000000822018091020422101020890020420000019000004004001000000440110010000001002000040503004b40200000400100a040201040821000021000000008080030401044020a00008080910310500004000400100004003408203400dd08010061000e800222081808008080201020028004008002108001044401020080040500194204080064411404000000510080104832042a01012812002006000202200009001040420084420808280440000010800002002000014b082002600200810500022301000089004008006006c45820808000084a12080c180800224400100000004100000000004400200100000212c00804400c260198000800c0001200098600260050020010142500000180040000100a02448008200010e16004080d00104202000848400100480808481002002248000000200040800080280000020008020009000000402000200400c200a004002200100008003400100000202888008002020809c4400220340000000000002140006018000020000c810622000404000204000002a0008080000001280412508800810000000080400000000e008000002042081201002000090010402000030000000001000200100000400000010040000000280010200400800900104000102810400008000006808000000200408000000110040004000120018090020010100408a100501a0100004002000808c00000010000010000020280040c00000108001000860021c0100090800001ca78a0000a01005084000000220804918120000100d820008005008800201a2000114000222010000808084000400400000089020040240400204019309802c41100000500480104080020000004005046100502203800a8000000182000000021a10480081200302280058044000018004342010000000800002000800000200400000001028805220000000300010190008a00013813848100401000901200210014000000000000010c00a00181100000000000100010200040000100108102000180000c00400230080100000100012200861222000840800000a0061001248180244000000218410010681000000402000800010c40208000010218000008020000010040000f001900004081100010800081041001002000104181000001820cb220b802000010400180488020084000008010040000a1106160064000220110a0080010040264ab3024040407000f00140201100040003000006018308004040850000000844200144800624180041002800a440003008009080020000004048040002008080196000002822010501000052000004240400080041012008001000400041003000420244100010408208432008903a00100000000001208050400008285040208242401005080480044000030600000113803000422c02005080000020226000844200100080000000010a7110580204400040802e2406110010808213404003082104000101021090000050100044818210000000c020000c04820c00280040000004c800001004000022144002000000008108020104000221004b09008300004000408400001829400011600084442a0002008241100e0a00108029408202000008405082608005004000020402801000004122284010800400880000400808100000000800104c544430020308800801004200100200404000000021006c021210008014000018004846802841402883440109100100602080000804a402000008000002010000422080044120200408060030418880001017a000000823210100c20400802121008082220019000000c8000000000500402101000000100002200a440000200800a280012401001081a020c410008006024003401100008608000500808808a008044018461000500001000800a21002120100180080000400040213844080200580000000020024444004420500005d00110b016006008010024008000806240183000804008010902009c00230108400c800220200800100000080080204204010005005118030008b04130002010020c020c400100012448001100100000004004004810050003210100006600101821050040001002008000a103030020400802401018880280d9001001a02802200800000082000800023000440184004406440412480100c0130604080040c200018008486400000048000009049040aa0048026204080002032200a00220084040100150404010180201000001028200c00100000080041206001210028020000000b04040020006000815200000021000102403200480200c21880110040004a0008104980001600040000040000001080401800000800000200020040140001200000344010400000224820142008a0010060800200a018401121000c0c0812000340a04000e41080000081102401400000020000001040000400500004409005801012820500000a09004400000082020000204800428000010004008804888040010240000000d2200814002020340028004008001000200a0040028004000c40800284008800302000a0000000180000004200111001802205000046800012004204908000840001025000108100130501800008900008000002001010000c0208830000001408082403080482220080c5000404000901090200040020103000002000628000000400c068000a2410600410000220080081009800000000a0c0004000001211440401262081240010004400044024001800000a00040028000c84002400008206000800000000000000000008008001018902a00c8004002024c0002011000028a006192740810601c604800200000080190002000020022000000000800000309100400001044183440002000110040710a000004c00004000080142000000008000030001080000040000108020000100021002024028020000840100000089184208202404000080064012000104202002024a00e00020250082001000000014000800801a5200200800000000a44800001108100630000200080008000020010200001402903100800000000000002050082040504004011481c04000020020181000215822000e09403400000084048000400808c8204608104088100c8004800000880850000100000000100982000200222782000100020600000402e4018102880100008000040c600008001000081325210800848204c1300000004284000440024022000000a0000040000850010000220001408600002a4808007002090006084400200288040420d0002000104000200050000000440100200002045310080040003600088080000000400001000808102010000000a010001000001c0000830400018511001020804400000402405410020101080000002048010020010221100001000000080270002480102040146200200480140040000000600080018030040801a408400001004400200000e000100010008040540400840142200000100000000502aa1000080000010000000400400802a02060680208000a00022450110108004240010018020101000c0011040020000004084a0028050c040080000000024000002082001202201a008208a00601024881a0280030401000481a020042000814c080000404842604110400000480004021002000000200040010001200a840481008100000020400048800408028151a03008004020000840244284001018044030800142881042000000000002080008110000000200001000402001402890908080010080040044400880a0608008000012011020401000008244001000112000202200088090020000000020404201008010005010051080100204106014010620848000800c0002300a11a2000000100014000008000800808089141000800000084000008018014230010021040002e000040888400000004081020000100000040003400002400000649080c010020000100800050a00a51084009010000025100800108800002040041020098080002008004c01a00080080080070400408c1004088000584c280401060600580000020808201000008890000004003000120048000240018060405080154440000a012a8202400810160000000004108100000100400002500104010068009050001000011000004600402000900000000080240800000202000a02040504100000400110051084c04200000221804000440a04122100800004a0c409060108801090000042000000018030021080024016048800a000200010040000040000100200000220440100000002000d04000000000024e00020018840000404800242112481100100084442104281010000000002000000062000001001243200a00004032000000030600312c1300000018000020082008004202800000a00401002020820100004080000000c008001000040c01000000a8000920118812008600a008041040002201440800003002808028041002008806c10002200208912050808840920402012200200800000d2080080200009042c012024429000000040818009c24200482100000480002102004000e10c1020040404005000008001a00806000104200061000280000000080083004404010408008040885180008090854018081004400c020018848084818a000001000a0120082008022114010a00c00440002008046080018400000451000401004112100010380884400800041202059001098050802204005104101600120a0000009000004404400020051a0400002608802000020253000008418a02800801000001400800200000200000020080000800313004000600000420080000080080000042002800001800000000000200200004030000020102040200021414401000c0110020000084088009b00788280240020000040a004100000051206010000c00004a214401202a00220802000088240100108000040000043001040800209002008000000106818000090240801006122102000c00008e0800000003000610804810800040000880004030080000041000003800800680240100009445001500006802002009800080668000080001042002041200484c000403000002054400202c0040001001000000300280a20080120da1280408a0040040080000008200018610008223880440004240000008502000960084020048000100080a000801a040008444420009000100a00000001020013120000008006001c192000024110200008040200100000c8032001800008006000220004a0280008000000200210c818000002601800000480000094d18002220810052004080000300000810420040100080000800001004b008044000008000008a02300040418a018140604080000080088050218000222034081220000890000244118418084000800041040412100444484661a20000084020408010081a04400020100100400804100028811001004080004420010100a24000810081080000030410000400002c400000a220022801001100011a0010040018a00012048500400402245000000100000092008000490002c00028184220000025001080080821001009005420088c0000108023918140842020101024800c0001004800088900048000540c0041007008000484c124000200000830108ab01000080000000084320600400000000006008040804c0800c400000000140052010040020032004800009082440000000011008000000030003000004208800088040080104000518204210001808800000c1010040004001204000000000800800000059020500008108000810061e0000020a00808238000000c01080004009100840000200080000100044091800400a00148404000204020021012444002004804208022000000c00000288000abe0108000900102020122a1000068800400090001414023018800000000040011000000000000000044400880002902049000540400602220010048040006003208c0440120800080108111602800008302410002000004080110c200800000101000884806018200400c21600800c092ec0c80000008080208591082822001099240046028221100040c00080200400418200000686000800070040000202000080030001400480065400000008c000c0220000008000002a006000104081000018604000008009004014000030400640000104010005002210008100da40402000100100140300000488029002803008900c0000880002220100044110040400001010400000008430a860440100050040220045082200808000010084000000038220008224a00000800000000040080005a005005000400004450030000100002048000a0812000022240000080400400004001201020080080200080889080203800070824e00201801640080240800010050440000001004000000000042680449090080008003080000002009022200900800020081c800002040118808010100042005806400210b000322202044a2008006005011401800018001500800001010000008112000401240840604011000a000800200800020001200000004000000112000811007000000000a02010810000001002011204003008000805000040100080000020020010040800080840004480240030504090000102000004800200010000020000020100014024000028800020400000c024000080000408000000012090044011004800040804800d80404820000010020401000022008800184004090100a80466120040894088090600000400010000400880010000100080160091013805204001008001000400002980080220408000010001481140800008880a0010102042200208800c0a70004001008000002488002842200180108000a522000014410000210183022084000800204e002009900c0084204002400200c0004020808040020000204080002010a41d0880202004011010000022800400002002004000000a00010000000400810412200000900012040080004415000000004800050020200000140d04c11140401890000007800000200e00a000000202c000c10100004000400100820204012224000086012041500190108080120480002201021045080000110000304800000024201200000030400844808010210220100040220040408044080008800020c0280080140001201010002102c000000880020002000004984400810800041104804004480a0602260810008118840011800c800090801000000000f0049082500064000002020040500000c022101a001000800423001010400000001090000000000010080024002a41c2100042221410202442000008040080840112000800808802c84000000006000800000060000201800000110100000001800908100400000900800400021800100204800102000080040100001100000002400000480004411008000304a1022402104900402200000840008001011242000022000002800100020800480000020009000400502002006901000801600a000e00218c00000008100200000620001c0100c910a0000060005043001500a0838400020018000000001018000000a01804041004300b009040200200048002400800001a0042c0000140008008004300601000804282300101400020802000001004182008a00000090a101124a1040021810101800800208a00a000223000480000004010002088020080280000004080004c00401511000190800024000000802a2180200118840008420010004011380120000092441020388400c8c0141110080400000d00040c040401009800400006000000400000090804008010a0810000112000180980200445030400204400887012800a102400107903000491040000ed2400001008882044e000000005a001001400000440007100008000000101080ca004201310c0000083100002000080600001000000400000040084024006210004081208009404800040000004080200000200840a000022419031104402100360280000020418424040102018004000010001110004040300020048090000410c8080200020010800026420000008022912100000068000080200004000020000024002000001800800008238000200000020890080100600400010020044000100000a10020810800c432b00100000406084100100000000060001004002210000005800001100080880000008011a002000000100401c0400000000000002030180044000410010000800145080108800220032008408000100188188001040111304100004001060410100102001048000202008102098100000210018020000088080006210401000040104000510180200022010800000080200000040400280820002c0002001200c032020200000030402100009000002040800001002081202250108a01300000870c2000d21c00c00449012000000021a14412800080900002600000404084020008040114006400080100008002001820612800008304210020001900c040408100001800101440420620020102040140008084008420001001001c0008000022000002aa01000c00000041081890808460480006040006000002288a0042100408002421000800000c4a80000040010094000010803a00000300800c000408110a408004041009420510080020084200014043002128084001100080012c0113008008220000000150050060004900032064001400a0000200100040cc108400021000420264000202190000032408800c61051080100000044000000119a008102000200401000210018080c000100000000403880000080000106c020000500200020000030462810000804000101100440600080908040300004800400026081001100284c8020000004008010200400240470111008013204500208020400000180c00450000000108081088012048000002100b0283000010008200400000120040800080004340080002010400001140004000800010800040120000540005002030000024004040084080380910100c00000906000004010c045003000205220008109800000080020000800120800000c06c4000220c0504000008cb8240c00042010021102202200400564440005208000000200a1000801000180200108542050044004004002200004414230049004200200008000400400808400404105010001010024020030002400000180000628020010400080cac0001a00100400200024040400000002000000044002808000441802000000054064020000403044000000004208204000024009000001000800906801804d100008101201910040800200308000000028240188040004280200000620050040000000012108404801c0000180004100100001020001a01003000220400010210010002022080ec00802000002000022000003040000788200030050060000080804082000600c00e940000200000000024062001408110000020040000c01a100928024c00200114080004010000015000080000000000040640014080000220082010022000802206808008100108000020004081000010040910400a028a81c000a212110638811400000c4340000c00208010000020022002000014080022008000880004200120008000101484080b006204001c000060082000000000600200080000008090000004000001031a00c12004291280000028000030604001004000800040831590080454c0019310c1190000004000012002000090100804000000c2082240002420080400000801200800030300210020000400440880001000208000818024020922000164a00004001008008221804140c1400200000000a00cc0c4010860070104084002400000400840040080080554005202104081000000001040082204030b28021000002002880907410900900002000002002020006240c104404020010008a4240422204009444040000000089000080000808260143004010000210011000001002244008484100408412040802000080101100c044090011608000801100200824088a200140040002010020488805004000000304000000004801091010000006006010010000502a001212004000600000000300170031010002004806404028820040241000080b0010010000800400005004010000020800001080000010600c000260010c2822000810700008040012010a8000008006810010022000010000006001300b50820200044020000010808000000800040100000800008160080150891000880000006000000c008800111100810846001000002200020021009041801000000000110010040100a48a0408003008080205110160000200830400100000800000000100040000000001001106806800200021400800801260100060140080e00000a0000000620801000048001002000c0020021000100000020088000009300801800084224289100084000830809080000100080000400b000100104444210008082004220030c800000009002c010200080095104000022020000800028080102802000000013804400c0460000000008000000000001000000200800840400000080112004304018000640840000000080400000010000000811084000200042000023c0204200008000202606c000101000001008800400480200020080000000080010b00a01600008a0000982080005208042025000000001000088020640102010060050200080100010002a020000d400c102410041402900501000400a00000004000a0200a8011851080000028005000a0088208080000008000011000c010250050841008240100400600822000440008106000000401101400300020100200008010000561000028000104000002600000020030080100108a0d005000011c010004022010000000084040008000020800000006046002010a0000400a00000030404002e010014c20204000200108100001021021020000020005800500011100b0012000032000000803404080000104840200000008108024000802000000099081000020210320404808212001901a0028218714650034002058004c402001898005040210100390404002c408000180021020200020040004800010010004018000c8040001001a048020003000808000012a00801080000100900000000041000080000000080800400424000280801884818000008520c1200040968028020000000100000008110414440220120030404024080000444602000000000045000404000008821003000088420100180c0c604011000839140000400180040100228002001140000800800206604000400008c513000044000002000100900244041080811604408410000000000101860108314001038070020000000200900000250000c984012100080000080094104400004131008200001084401804a00100090000010004002080000000021008014080108204100001424609800000101180208880400200820800401024015000400050040200000080180100010000002010000048000000800000211400002c00028214004410000506000530080480000310018001000100800000824a100000600000121400800080001081019000130000000000000040000000002080020016020458266080040000008500088d200400208000002000204004088000000000840802400200088000841201108040004810211004810009104808cc40400100081002020000220000032000016822040803000390402000001802444000820000040010007000240000600520000044040000000600700c0805000010000204008000410000000910c800000000a441804cc0005500000400810010000008000002009820660a8001c040008b8009008060182218100c0125004002408a00101460c00900000320000404110020200051a60000001102a800000080004c88100001000008240b010400000400000120140c880402000040c026000001040026401a0004010028020016000400c00808090000000002440038428021005081000102004080c00200080800c800041a0011088202280408800040202800010008060022000800801100600800004c200c000150100602200008000640240100000040000080040000a000001104002000108000800000000040202100128820006806c00b0d40000008020001008004004050b00c040000181580000a101081c02180040060180400001f0000020800042200048000200a82000002046020410225800020010400800000002000100208200200804c00027008200480010110001001001101200221800060150880010002000010080e0000300010040021022501040400610003d088c000021001c0242401080194054000002008801c02c0200100020004200890500080002109a8060000000010008a4000120108809001000020440606083480000410e4002a0800810070400081000000043200400006c023250861001500240810180000500100014000000000040040001221000e000410200a0008060010030080044040000280b4000002001004008200000000841002471004400204410000020044c0a4001100000802401040600844000002022241000001008200026800209d2004015880401804c000c040a080010000000013040e0000840a004c11000010c401803001d000000000080d8080000918200840040002485b0000810060491000c222100003200000840200000000000000100000008005002443000000302080c00021000080008804400080801a0408000020000000000040000004022020000804040400070080004082000041014000200002080060441110400008002004001048002000004400420000004089006201200400102028000001100000200402000440010012000000400c00020300c4020008004010200202040a000060001000808003202080200d700020110000041420000008000080001800600c41020142004000008008000d0400710c040030010010000048104004010118102010801188030801200080c0440000001190000212410100880264011004a0c00200034809080002040a180610000000220840000500300040006900000010030402000000488282000000000010463040810002204182018000010112040000000408318000040120000012400080400018180080001104400218010000512242000000100000100202000000020008801000000000500000804800000010000008208010101000002a40000206c124000100209c80000010020011000b00a880040010008800088002480000100900410011070000000480000148a0101820000084020006008d00000042408000000068001020a702610000000921000130008100000a0120180080044012020000080203003801104004100000008002022000008000050224c814a000000010000100201001040040400010000000484100010044000004011020460010010000820004832080001c008844811044000a401812400021418000080010001020018008000000880004e00400010002082200200001118021d00000080402100000200c1000001000800400f100089004800920850800000068010000200008001140200202040000001140062001014000200029080000041000000204010000098020082200182401040002a08208024004040041110c00200122000808000853080181100100230080084220002180000800082021001000080220800008240000828a08a0240100119100044d0000000548000005050008c25082910000004000000040002048040190008020880011004104000a0010040020204502000000d00c40001000080100130008004400009002c0040002000401820808140000424000100180000020044838004500030010400841010000408148400010051000022210000a000042000400010240140000a21b800e01004005300204200000000060010000200024800020b00801014080100008004018d910000008120225210029400c00980400300a8026000847421000c008420021004000000040240000000200001008800a40004008304440000230030642544102004080000000601040020060041001000208041000000124112400810800441100102044084200001c00204400000004194000900188064440000000000000208202100900800020008c00040014008984caa0021008008402000000004800400b040009000201012000008006030040c080040018202200ae80010601001404020000180b01c000080004004c010208b00248110001038008006010010844a8008022101164020040088808100000181140033040020000108c04138000000002801c010000005000202000b000460000000000c00000803010000604000004004000a4000080020040029003402502c000a07000100142104610000000001009000004002000203001a40100000000000230040000021003005100011002d800004a004208802604042020800808242000108001c000110008000000008090802080200200108400200000280000000814040480c01002000000400a0204829001001000110980c80440002888040312406080800a8000110134080008000004048008202000000300400220312200001028000200080201000002040040000000040000950000a0006c000444018409020090002042004008205008420021100120200000201008688042100282814006100800000810001000400080000200211021402000e400080200000200000200310000000000000002011800b20410a0800200000000c190400218002000001c0230100008200004000001404202880090040000620008062010004800000000400800001100006140120040840021000001100401000200020a2028101200028c3040000228004044030049002800000001014040000400802040008440405000b050022009a00002000000820f4004000000004028100008020c440200241000800c11008000100016214410000001400880180000004010120000000013001000000082041100a0000122000000a0042018000802000220011600800220000c84000402620005100000802080a104000100080004820200400228400240180008010032823080006002080400000800010000080040042002608100880514001000180c080010200182281200082810040300000200c00000d43010040240100088004448010001000401202080800002049000000010004002200006000008000800e80080140004408064510000004004d000089008015000d180200000c020000240214020000000091244100002480020014008008a010000148804004800801b600800020048220800005001000020008830000040800002408000400a4c1d80000000000120114004044000105002800401401080082280000048000886823a801048020800301210010808000800800102021108000008008a01004c0000020108811031002010012200431000110c000440810000c0004000002410000011000000040404008010018008102002040c04280000808401080000111004004040020801000c080000108000002408004400002020110400080002400c0480480100282002100400103840056001000148010400200000850040002018a800000024008400563000000c800025100008888400000800c008400000020200080000084140020800000c80000020800000240600c409000110004040b2320310008aa00100000c01048101080002000c002801000810000000010842040a0d18090070012001000240022440310100802060000008000b301102000840820000108066026600000480480020022008464102000800000010c001008059009000140000060044200ca88200300028000000000480024800001b00000001801304a4022050a440500a008a0503100100110000220011002007002200084400810500000012000110108010220032500084c60120000000084074000040000200002000080c0005000104604040210200840201001d0000010460803020002000220000a000000000080800880401006100c04804500810001000043080922b80000024110040000108088002000400000010002021100110444000210001c0118c00004912044832001200409004402a1008100be084408404002a2070491048486400840208100c4b00002002040000000000808c08020020000252100000200280042403040400208010018500412002005000000422000110080800000132288000110010000c805020040001006002019000c802c00400100812043a804000000490044090240002000811800400000005000000001040819054009404002010000c002220000404808400400180000020290000000006018040080180000480e000008809810c8000411210010860000101002480004018212048008204009045001000001100140a000000150680000000100028404c001404008220812210000640480049930004200000020000000008100010018400020001408000300000004000000010001a02220800100200c40000080000020080082104000020822480402088000110080000020081444083300880418400000120190080208001402004805000601110084010000028200400806004000800041380804000000007000000008000408004000230001c2000022c44000481002000080000408800004028c0000100c204214800240130a2c000000300058058000002008000102c040384001282810100010002480240120400180000805c00c9040000c08058003100901046040000910200081600900180200414322460010800c20401800400008050004490000021000891640880008000405242001800080000200424001400820001000000081000450040002481100108000030010821002041000404514220089100048000a008015080120000202300200408000122040800082384000000000200000808020040813440020020800240004000000800000810000005080210020030200c0643002080018008000200100402000400080400248000834008400010008800020000800080004000040020001a0444000400900810220000040040000080508300400010400410000324000000040020003028006000080429002004020002840004016080008000022000a0c842080010000000000000001080002880400000240444000028000002111008d0040000200004011040000001000104003800104000c0002080004000210010000a0000088200410a200d12200400200200640000080000080000411000000000b8a080a100003005814910601100800000001001000a000000008200100046010000000000110000080400002080844200021048000000000111001040080001200404030500088142a4340240020089a0680000400000840301094148000010400400004001281100210408000090a440428001a000044800060104480222000200c0c400080004100006410000020009002001010088004010020808009c010400180022006000b24200042008081c0009092110008064020000101000004001200000001401120888034a0804400b20008010100010002000012020800003a1000808000050116080008820d200001800c40000100080009400000010400000080000c140000882004809400000001020482020200020408000001000084842002008100008425100200000301001c000000006000000101044504000100880000000820001020020040002050844411208800140040500004004002821402040a0700008220200a0000000401682010800402204300001002200800401004c002400a4000008000001000000400010404886a09220640040048402006208101000010001800040087020088000000000000004006048020000000a000e8818040000000010000902001002400008211004010052410056080002045000008000408048140010002404124010400800c0001002008080a012080a080a02000010400000424800000202401002500014002041088000a0015000902600020510001410020002081104288428a00100c00020002800208044004d009010040800100001400400880410c0421c0008b00820409300000400001101011102002021020100098100442402000404040000880020060400020c200a40a00020100408841840004448a20103000c8000212130040800020001001009830004440020006250110088102d101608040200826800000840450010904406020003020c4422080002100cc4042000131488004001080800000004208200010300228c000920481019000408100001004044021840420000000020180000600020009200801004a2004b400010040000000200020200000000800200810000104080200010000008009101e020822842808009008680201800b00400201105000002208000946006c01000202c800000400000480010a0000000004008e01100814480140000000402220000000502052000100010222040009084040001110000c002008c00000000401020000100400130e130880024600ad040003009100000c0024120080002040600200820880104090908006064c520054094210822008840080000008c0021000082100341c80800200000111001004010020201010002080100000108000800440440110000440809001260000081620580088002024118088004030000008088000303400401020120001aa100031201120580094000080010420510048044000013040000002200aa08001000800010980004142000000000801c004118000840448100260d00200020c010100001020c0000000201110004c08800001200009200000000800404400000344010006401008c80005104000983400810050000481020402b108000040008808408000000101100101448000002010008030000081010012820080002820280080c0041021000409004002200450400441000040102000100014800120000821009400080100410020440401090000980000081401000420030008408000000000400a000010800000000002000000006000000800002040000804401000000040000102000220108000410032010001000601b0020c224e20080002040280a00001084820d00a000800720000600200040004000410000010002480804808403000208000051000002204100a001000088800200004059268040012500040001010018348000000009200800400011000010000001008008020000001000407200000208000000250000000028024418410820412000048182000121205008400010008020004000000100480200000030090000028008100200000004d820022000090100000000200520000080400005844080600d0020004024c04008000008221000049047009000008000114000229401000811a40004000011831000100010804000000002543006000802480d0001040003048002000008040000021801002400080400054202802000400000200000049000011000803004000000220218a010000000e0001201011c19228400c401840c006634040008c0200000000004420040004c0888b0200008808c04201402802c0044049820000c948422000009010004008000880200241020000000038d44009202022100820001000000008410208002020081000000000120a00310020021040102100200a11000800041e86d000000880104002020a0800008000001002080000400c0000a000110003008201894441401000000081080008ac122a0400110400040000100044008092040800a208c008413008020060c0000010044133000888004002000800cc020c0020a008120400a00940c10480120080002400000e080240000244104c00000400300010120030220002886005004012008442480000084100494000000980100002001a0c60004000008008001802800a18040000008080000000101082000000010811c4010401005080810001282984000c006002004208000002c080001400001b4102408810010221a0804a0002602088002400910a100d0070008090044100028000808024100020004288c1202080000100600000a0400040000200288202800000900800200080142088220051002041080000000020000612020c0000001200a60c0002004112007098020101400004040200000010c02440002080000004000484b048010140800c01100148810100100018000080840001242800002000a0044002809a00410002510900000024980000000030800048000281200000090200020000001100910000004005400a0004204084002081800812002401900800010000010801220204000102016002400809440000008110000200001000e0a00200280809000000020800003004000500080200010800101000000004000800c20040003201080004080000140240011008100200840005020280000018220040104003440000003430000260008282004600400078080281000004100600a80000880080940040224015000052020c83210905208070002000001423000020050000000000000080020120000000010005028489040008040080404220320012100040080000000400801001c00005040000098040020100001000602420180040402000001480082484000001000000201809204804000190200402200010010000000010000c40490024a611080620005080090200200020000204021004004080001000030020008200121a0100000000004134e0800200320100080060082100000000003400040001304104000000221000838008800284009140800030801000100200220002080248025000a04c0000420038020004001b00000200400200004000001000020080000200020858302000008000044540000810018420084000048400200100100000201040068004001000010000c0000080038420160000000002020013180200c00023040180001000011418000070102000604002020040008001000000040184000012a0a2040050092000800100064801300004000000004c002000010400800ac00000014e2000010100020010020028c410000010000800020002440000200520201011040800004020008908400000002904040000310008400208000011004800000220104100501060430011000010c8348800021200009004402000522001a44000200204006000000840020820002000204624480000800080000180000100948020011200c00400008208180080302090002002004009200004200001b000822203002080000088a0000c04084300000108400c40003188000002016088000000000001004000301c00010804802008000002c052025001806800140080800a0004000000005002080001002000011200460008040d00800800180302200001040021221130204000000910004c200000010000000c000001100001404010020400002008008880041003200006200000004021202280000c08000064088401002000c00014804428000000000800008900018008c00000000c018001c002000802041601000020018100000818002062000090000c20008c410248e044a1000800002600024090008480004081800082254b0088040064000040000d140304080002c10001461804000400310000000040006000000846100181000a18060b1218020022e410180200200082080100010006122000240040012080080008e80610808a804821003300c00250380100846604001001000400102001100000700a1200400a0400000098002048428811804010041000000048000020010082021000088080004000000000e100409800090044002000100020008402011004003003000040090000a3201810014000004060100210000000011002082011101005006402100108120050090008404282044180080000a0008020040004008040869000080040100000012102ca002000400080400000003000220a20016018600220100041100580080004000050c7084020440528a0401008084100a101090a048082200110040640002844004004200104008808047103118002c100400000882220400000000144084000040248000500800001080280000008204608000000500442200010040a402232004000c04001208802180000208080400200000011000400401200000020420220011004202800814000000002300800080300a00200004001022108c80080000a02100202208100080100004041000200c20601500081080400028c000043310080030c4804308109040a200054060101c0000211000000000400281022040a00c020020001820220080854802004001104000e00080080081a0000004818040000008818a028000101900800020012200480065018480a80420800241120000000104324085c08020400c2200100300000a40026062090602020010a80c00182107088082000800820a1000080090410550000431102000000004008000000400002030004001818024000000204483008080900100108020040842061004c0400841100094800800011019000850701001104000c04020002000000200000001000002108220830440a020a000a0621146082004008010438c440002020132145083000008010c004008008800c020224800000842440002004200000000810803006800280804010000000080003220403201002800000040820148440480180400228001400800004400000000a002180a0920400000c080808000044c000008018011000101000100200314480a8120680002100080402001025011088484000000004011008009000801200000001420030820080002010204000120031200408000001100088405004028290000402001344000100001181418040812009904800800144808000800162200400000000007018002802000000418102c4000008000848000008020400420454040110620100010d004011120410100c0289221980001028006020008304082210110002040124020404302040010040824000005000000108021111220020180002604802800210800a40001000000048004000054010280002000000b400181200a001e41008600100241000100002080228210000000010c1202010088290000107204000000000000802040880084248000100010801482425000000000120000008110024000080000000406401000c00005410000404028002000120000200028020101408408004840844810101026110000001004000001821100808000000200810400002008801000448001d0004000186b002008342134800040000000044000008110002018240a02480000310102200280000241022200004208000034008420400402210002020000027010a048008206080001004480200a0484002000400000010a081001040b2108000000000008412a0a004400c8aa0000005060c0000010010c0014041c80018201420a001448400000e00840000220088a000402218088000008001000004002409010800020021020814004000004c001041400442800040906100808800a0240800008000420000609000c0224000048001c008060010800004a0210010090000112040040001a00018180420080ac08810800344120114020240202000809001200100182058800a0002141d22b120000844028600040000800010002000009220000013400200004700118400401010000004020102001300c00611020000b0840014040080044a824c01000500008080080900e0002000a042162000088000000c000001000d0400180020004044026582c0200090040861080042400818008020100800280b0400060411840182840c0010883000808206000000102801800848604002048004010010020021801082408101180400210000219000000041000020090409a010400002088202480860011060008a0443200604150000008013160002020000008400635800000140000100003141400020002000c070000000000922003200010120000048000001112001100009830044102804a40148204828a206000208800000000020001108008601420a21000121018200208100000130c00060401100188080fc002010080001200091120a1225002a44895220402000c004000004a00104110240812000000090012001002800280c008404010c02000890c4020442022200000013001800200400700120c00000403024108000020220080402c000840300842100108104018040c0020080800008224880882000800090000094c1021000082008000108000000280041000c0501000024000884001002010000200000092000200004006000c02000c002100000c24000020000000000480000044000000404200001000080c420b006001a00a000480000008000006002301508010418002000008000088000400004640222804048400010020018800801008802001004400040c00400010040040144042278820100008020d0000004a00010000802040000800002000080080000000000108000000010000c00840001112040214821000000480402008204100000240000000002500e02204000260200040c2600000000000010102008080480108020224500442000050004005c19200800a800000801000080080100000011001020000800440804450200050400010010000406000010000040080000011a000850400008500700010008483248004021000110a088100600000300000100804308300008000000220020047402002800200002400a2200000000002c4220000040200004004812840000888000008300182008000040000004000200a2020080241000028008400802a018008c010000098005a0208100010060261002401100000000d001204022010010010c22000000100210000000801007a221420c12c4800200010004140000812003600101001222120080402041100024008000010008850202000104001000240004d800081000080004042100280200c21000d0000048000c1006404000330210400080800402017400002000010220c64661000008018000001080104000047008200000210160010840040026408100000402c800004000821210000800000000a00200200a140804008021008040009800011000004480100200000440112000840061a02000202280020420000020040870008006a0802001240014004240c000000400040520810000800800700000000000000001060004104088400004040021172482000008028320040000cc0000c0040c00801090020000004000028e0000a8041000322800000440240100500100050202000030001001300080404490011008010000000021001000850008281600000300000820000402030042824e1000c004540040041013048140114080000000401e004001130810820000008006020800e000254020890d08084092004081000c8910018000a300061c0880000401e091c000000146800094001008228001420002123040006a00800020010014400010180042400080010509228822801024420000001004000c00002041888844209800801024000221000004090008004000124081203000000032605860e020120000100180000028000a120040280004080208620001050080040400010404240110010008542030408a80080200001100080288040400010060028008000220001e400001000800402000804040000344008040a10800000001001041000250280001101440860024008000100c2000000040030000002401020409a040084080c004019048042000100204000d000010800830040240040500050020009004c18502010000008000120000448844010088010461000481800020000002010408001030011000401400000300092204340841c10002013006020000010068160800340218100000208010800903c00080040204480800051000080220000010800020021000b808401800000000000200001800080040010000880000828010800401a00001072058006000000000002c0000080000041411001004102400800000c8004000201080004202004400000010010100000020029800c40004010b008069000002601c086000002001a00000000002000004010000401000044040003c40800400330041811002a6009800c2000410000009000242020014000040204081000810002091006100420502009a1000201004100200000001100480040080100080248810420040844410000120000100021200200000000014080248a8000400001000404001240826a30100200000e41221ca20000001021500080002000508201840000040000081048000089000021440001004608080003008a008048005c0100aa8022010200500000401000001040040024000004812200001208104a00400c000c000080100042080004c080402000000221010001020000400060111100000000000000b00e30020000084d068008910100200202020000885c0120488400200000000008044000302500518400c0002000000800040000000000020000080810220122000000488004a00000843c000000001480000830850c00400025000058182001101200000200861280800000106080024400000400000080208082008210200c2008000014080408800000c5080110040802a001000d00e2000000000000400002020188c80000030000884220010001100412000000020030000002000010204a0000002006041021014015430201005084001041200c024080010008481420280000800118a000000400000480022051800000200012000400220000222010020080000900400502000420183004000002481410004410810104f01008100000c8080500000008200a080108022400000aa3ad01082000202088000020518099024000001004400404001a004038c0000000200624040100400a200316011040401030080140c000002a18001420041122080008100141000001002000580d40002000029050010004080009800a04000000320a0002102202400002200010418080040000000010111041000080800044018081281a00100800005000028808009801400a200000080801502100000220488880080a624400020080008822001000004000001800c0000004120808200020120000341001020880100004120080104920801800290c000001305480040010008090010200c0300a842004000010601c406001000800400a00100100010000400a200008400000004008c0304000008040820015008004000000000a40000021008002280800430902000820c0308004c428609220120000000000801000124401400000a80001201400041000220201005802000880200004000020112000040001009a000040c0c400005a00200020080080321006868000800006003c040028125002008404201800000004010180a800000000690104c0a01090008140002000300000001000106001a08180000820100882018100008002420000002000c0000001020817141022000801200000040000840280043804040004c50014401800040101880000008100122481000090400000000000290810080180101080080088000013041a8420a282c0c0420c002801002800015110204000061022080040000000088c000000a3088480088800000000080000002000010000900240020040004218090089204002404000001c9100350008011004020089002400010408e000200100800160006440100144008080005808022480b08104d20d80020000022008020048004002010024809c8001118001104000080a4130088020342000901840100000140400e210020800c0006060001089a00400000584080600000000080c830240000049002800c0600090541024000900044a22088280010200000040000000400194000028123000000004000201000a200d08a00400010081100592114008204001004200400500208800c0010000102201482c00000040020401021400e42800010000000c202608401008000180080000002023000022200001000c1802442040020000020011050004940083040c0c38021804080108048801e0802081822001019008002802288010022700000c0018c020040940008000480900d0002892202082024001a44001000082049204090045241020020800004246188900110220051008000881012210000008a200610000a04100040200804000130a0803101081000000000240060030048800000318008a14100000b245000c001010402080801218300000008000000040000002002200010301401000800040800008001008433004802820604504000403000200004000045103408080100824a488000020000420200080400004800032001424000100ca011132100001200004000088800406261820080084000098000824420010004020201140800280000464c1000002200005000000020880818014c098000828c00062040c0300050040030110001080002208000010412600000080011200020000020021008301202401280108420000018000808010088010000100482140520002500100012400210c20481240180281000102408420104002005400508810208021401000040b0001000c091040805001004040884002012000413320100011004040010c08200c00c8048000001400039400120163900000100400261000110090404200004081001202008808d6000026000000008000100a800002088000080080242020060300082304400a04800020c0504000000a1808080142900008000080a300000041000000010800028000410009000084323000004030000000800000000c0020c000480480000d00001000100014010a280100400000c2100140000085022418010208a00020a006082810400000000050100a001a0008800403011002000001000004000424280100454000001004013000440400001040800201080000002e20a0024300040220221000008020080000000006049010002000080020012005002000400011100000508003048010008440008c1302268041800020000020006a04420001000800001000800220000218048060088000010007091022008c8001103100c002000010200000402202811100004335035020010060228082000084000080400080040100000804000004008c00002202000100600000200010400000102282181000106008803000080288128048020021000043c290002001010006204008242d0864003401001900400200081040080410001000026000200400040000100800a10000a1010824200008000220ac0000100080000001012400828000202000800400a00000060c0504292104880020280000182004000200009004800050000808110000000008004000010101000c804a10406064002420080941200420290000004000210c0000000404200028a000080108a0800800000401000c6006000000010600000000080040080002811041c00000200020104402000000020c802089800011012450102000080000a1400804460200400c400650208000000032200004000780021640300180c800000880080024032090028054000018015140003009c4050001003980200001000000120802401000280000018836001804800c08a00000200208030c300400050040000164012208810001c044021401800c0081000118002840004000008000000b4400031005080004000162080269901088960050100000208010001000c0000000c1000104020000200081060002100040804090001701002800409010012440610000040001011080000804400280a0050040000001000020010040c00004000100008010001840102040810008110000b00040021000040008036000804820a00080800404000000002001042800000408250a1220804001044010200440204000000000000300020110008030010048004000408008500020000003030144008000110008005120021204020000220008000a20424000028c0010001008c800140000002002080080418000811443002200120005000408812450800082500c0000a9003000400000200440000008100188a8440010040000808200058800024000e49000000014106001901400024000060002000010a0002024a10240000500420026010001a00001800400e08014800402480041000f0800443000040360140000800020000508092600821081a02002022080020020004c02200001000820001324080c90008004020000820000002010010040111024000040812000000008000040a03000400018080100000004022001081800080600000010740201000100010021000444000421024000c02001120000004008080081108000080128400d0000000002008a00c200004001000000880000c200603000404000460000088008020100801050010028000000040202022000908010025400060a008040000000c000523000000204202248a8000010800880100020213101400000800104000030000010081100080400010600d9068000010184060802080020040100204880c0801c0000000020064000004a040220020a40000000046000900190202cc408c010004801080000201002280a000000441000a20400420802000109008a2000120480013300400100000444a0820004404042839a2020100018000000220042080001002010000a28200c000083400802010000008520048212c3188600c00420030000010002000008026018004800000a011000044006210288200000300000000000043010000a000300100200210402040841008110048204208000040008000106800000a082200000020808000802081010081084024052018008100000080200252e021108a80402c002001000c08004404100c8200001018010150440281280234020010490044402001a20280e00000020080002000006200440002050181000940400410030040008010001804400c024004c04000201800800800041080000010040000a0212000600410010088020000000101024913244020801800000000050000000200002004001000900000218000954058820408012d1000048080080180004020c8000401000280060888a000180241000220000080206104040400220000470500800400200520008065e0004004812062a008004040084460020104c0080000208010001000004108000012060000048a00083310000040c0120088124090100010000000420004090000005040302100801224140100402000a2020008140480151800840000002000408300400c10010000401120800000010011000100080002001000400200002001000085022c082084a0000020000480154080400400000012050000407001088008000360020020096808102001d0054000000030028800000081481000c01000020038000020008ed00008100000800404000018080004080040020402000520000041040400002000000182100800b00c2820080216d1101860000000b0448068040010129014091080420004001b04002800100000e0022102010080600280011002400004011024008af001014280804034200099008047e0590280400200020010080000a10049200000800002020000220308000c000000880040180024224001014000008010000000000002860000000022000c9800004a000004090002000020480100082000904000c100200004d002800001001800000041040410000054010040500402030004880000800080200002080010020821200000260000000000004200200200040c02004000082002010000020200080044102200410400820101000040000089904c40260122008001a0000040a000c000000008028c26840801000102404512045440400122040000510000b01a00840840800040080348000000001020a0014220c08a082910208000000508240480a8aa4010801000002a101282000400021010000200090000104004008400100000020400084000c0000b2006980b200000800300168802100044080224308010000024802201100000028d200008800001c600000060001a609a800096400532041c882030404a00884640242900c214500040008c2004100028220802c080020900c9402412014100000000080000004102c902008002041240e010804801114820460022000000082060403140030280080206000400430a28080002002002112004120001080ec008010005c1d2481c00430900104444a00321020c6080380004100812220c000008101045194000800040204000440001081c810240008081002000804080621800060808042002000008400a0800080000110410a00200031012200884008308508000a4003000301004620040028004204400210848049032000802002001209400401400a02900088002000110441010100000080500640100008000040000808024000042000800010000082085100000020001210004092080044000100010083240010410448004000000040080c0000040804008000a020201422001802081a221880a4000150aa008180100010d004800000000098223000002098600044800009880000ac892000028200091040000081002000800c0080011804200800200110000004041110000a014229048004029021c0010400000000136800204200128000040001f00b8008a240226000008124000406080d06010300400a00c00030180080210100000081a00003002000242408228004000c1200018008cc028005805004104081000000020420140000004810102098080040200000b0208400001040008800204015008080241000008140204412010900c0000140250408008421002000884274202084000410012029080081000c5100000808020000018006c0200102800040001000e1004e48000021404a42132058004c0a0020400000000408810040c0128100020a0000002240000100000040010000200100002001000c000010001c04c402402240000000212308500200050800080000b3200b2040000000020200810282400081084060000110094009028000207980000400400000000240000b000000110822008084403000001004080000140000418000400410020108050400014000000200810040428000000058000090000000500010000300400022480440384008800404090402420004090080024010002038804088800000008001b08c480100200010340060140050049004020401809002010002840000240080018024004030022008800120840980010040012078001518000420910005000010800080408000001100002822004b81004812400080010042008130008024010286000000c922a11b000058440042e040026404102a0a02048040091000009011a0800500080148480000400000601e200c4080200302082400410800098000108014001202082280820040180100032200809800000120000200020a1020822810001805050038410020002000000000000408400408004000000000800490000801882010044032008000040001440004040010002028004600110008008401082080900000200a480020420000000000080800101010800480020100000000002100000000040014000001a20113050210400220008102004100010412000c010000003000000002101204003100a304200400820806c1008800021009080001080000010401104002803100102802041200621c04890040031002040080201000e80000010002008211218840c0202100e0090624000004000085000400000088406208010000000900100801020200200080020785080002008263011200000300200008800840110010192200200000f4080104620018698004000000802202010310200844810000002060024004c9001081008224000800289200040002604d4400010042008840804718080802202000000580041800284000430102020080800440600200000008011200000024105a008a01004200001000cc000000130800204010004081000000080004c00960008080041004342500109b24220118000000009020182400400002000000804440020801024001400908004244001001081830c10200204280402200000a100200000000080400089000008084080c04100021066100a10004001210000040400442280290038290100000400080065001844004e00a00050180040104011400008002000840004000c0000a80024000000000a205000408000000b2008000000000210008004000041008004200008260800a861420000000008070002002c04008010410880380050088141010004010200004048681440100480400008040040003010010000282800c0032118c280010b002888100100028048240101009801004c8020102000010800010400800442000000c20490522a1000002002100308000440200020980800002004c08026428000000040400482100000002010002000004100001000200a000300000042124090060082224030088061000000a001000cc240a304044490220840010022048020082004000200441040000020000200200000100004820044002210120001021840000088204002001001240a200a010004208000080420420000800040000001200010800002000050405200010600000002000f200010402400108030000c0482100400d00c69810008042144202080004008202101000942000000088008000000010041600000084b04c0002003000800100880a001000400000e098008c0200004084080228033008000244004100120220e10800010808002800018010244601214900040000000190000000042000801004400178810008440002040022806210018008000400001401800000021018404c00001082280800602800404000000004802400408104000004046000080a040002400040d00000400160c00040805102280004900e000808004023842200080002000284008200004000002042a0020200c0045008000200000000260945c00088100000021001000000900b804400000104100000004010880808004200000106008600000200809000000100000024010000008080000000002481010208900048084100004a018000011138400010943001b405400210100200c000010200318000000000091040000000020808c4020900098150012010048860002102404004201a00020042014812490421001000810441002084002400108008010812003146000110300100114020040843000046100810a8800800000008000100000000000800e0806018820008403028000002800e0400000008000000080c000022070023402000048b0464c100008031a01830000018100104200010781520000004000200100231013c04000001008088200012120000c000200001000002044140842000a400804000821c0802200132004a000248000580040820002888a0000400100004008000400020408000001000000004800804100001030110000005242000000400020020000040800000080000006402420102000048010010000400900080000000002409000110060022000010014120458001c010100011800005100180300004400000060100021801001020c00401018d008c0084100504102106030004004011c2090000c180a830014c000204220600000080041040000014100252408409800804920a88040008338028042c040428420048070080000080000c002000040000c204a803400404002002081002203200500920000140000800048204032000800a10c00080c02292004030020400c4401000080000a500000b21000400018c00406211104400090c40a005cc00006010818010100a005080044008a1320300050240481000408808cb01010102001a0384016080014020080a0089008d20004000000026008000420410c01824800000001214c8004c1020000000082000000002800000440008814400020000004090400001008800002040000800240101011108440000008204a401080004c84a00600020180ce048012040000800000000000002040140020028540020009001406110104000005422004080100124000a00000040002088180700008800092408000102000000105c10608100000080020030020030400c000040004840000000040081200120d1402000080084424201000c40a00000100000000800100000000102049002000060000161000000101015088000c0b0a080000200064000000001202203005580100a002180001402010c10002001060030288000012800200020840202008120803240a30001400008002c000050002005000404c40020610107004208010010820000a828580404c002002841040100008040b518001002000000049004000008000288800000800040222020100004820600000008040004000804004000189180082230160000424042800800440800421800400940000840010040004102800240000010028900040000804198080018430059100028003002004000020240419025054002001100410001004200043200810210010000010043004c408002481009810200d082081b004004000140200020000000000003004104008068804c1282448400004010088440000408001000400000640040080040202204004010800018d82382200000901000000a000040420441000020002028002a08080080000201000401004018004040000002040000004840240200088010080000000901008000402001000100180088400000020140043000a40080b00800004c9082400081008200600020020460000228800000020001001015000010020100280c41800006020006001002001800420000804000008220000004820060882000000904100840020400820888020c41000080040c018811010400008081002100b000005000828010020010000040202000000200001600220200009402100505088000000042001006600080e810000002000801080100001220004034000008800100200000000008030000010100820dc000480e3240102408008000000040820480100100e000012080120218000800020010904088220001000090430010000481000113001008c04002000084048810018808000120320004118446282281d0081180080c0080d3000110a0c021c4000180090004008010090020008580000088c242b0120000084404000004024c0202107128808900010008406200010080920400000000006000022200110480000480001400920400220201008a2004080ac0480200180008842400109418a04224210c0004188000006001041e000810801820803004000020400200010000000000018281024000830600000080a0001410421c0040cc000400100910200800869040000822180142200000408c204100000200800442201104000200010000420020000800000004a10400000468d40100101000008408004000004082000004200000200110600020800200c400000226000008040034329000000000080002400200803042880044080780c80420004281080084ac00140064800500020400100061020200104080600000120c0106140000409840000004000020020420106000000000140c048020101050012140058208810010c0010000008aa200104048060000203a0101008400200501800030400400080004001025010844043100709000002409000400000041101140004000900001009822a0108000071020010088002040802809a000889420000c0c0440743003048040188320090024018020011046000000100000d00440200380020080102810a01802a20900043080000020120028008101000202860a00000281114400c420081440000060182008810104000220006002508008840c008200000800041222812240000004080008800041000002100000304008804000022110120002020002418d100611000000800001101000000000218003000801028200000000430400090040430180082004200401000000200000020002100010000011044026200108208000048020140002040004201110b008220000000001400001000000020200828010088802000001141000100200009000223000810448288010000400420001000010000c76029004000202088008000000411021082040060001004204010000120000800080104088242001008530000c00040480000000000008400000c0408704820400401000382400020000820042004801004009080480100600100450010480004005810200800000a804000020021840c80040014110101810088404c232044086104008001008c0180000202000020400040800400110002202e4c000000808c022000001007006026008040c22043110108080010212800004081236000808005400c884000010001200400a024014100000042300010000000260833020002004000200380218204221010000008000112208000803440c00000102000880000000060001088840018440000000a0010000000080401000020c0a0000d021000c4000000004020021224002024080000040021c100004001c00000c02802000006002002108200022400200581a0870201018200580208011000472870900000008002010400001c80802080000000004000200840050000200001024d0048c0000800000501000080040560008080000100800101001042088a00400020200412003000000100401a020000008000041000000800110108100002010400800000442010040400000c8004002010089000000600280040100004001008020000011000004080108000006040000010044c0000010800000300010008080202000000000201010202120080c0004006c411000091009804020000441040400400088044000071400801802001a002001204008000200301c2106009000001820040402100002000000110520040001201a001000022001048000000008000121020032088c200008142314c002200200820001400040002401100040100001800860000088004402018000001800220401000020600800000900611c220080020001054010401800000a016020400c000000020c3000000104210080001202021023048000020801c18401021250116000000000821100044800100008008900042400406820000100000000100000400100290004004102000008800240441048200210010064000002800408002000800101000c812c060002000400400000a00200700008000840000a0034000a00000310040004060810012802020200814104080002080180910000038800c040000802800a0000244002002948401000201000a048201081000000e4690000410001100800a0080200828000424024000088009000200410408822000000010006408019010801400001500200000f08800080000001126480008002800c00008c80404028004020205000801c030440800800008584080122020008048800800048222010c180080001201105008a04201000c900814002402262200004101008800081000211000004009201010b00000108104400020060002888002081000000a00c4002001204100010002400080140010010200020000010000002a400003040000401040a40490440210814001802010131029880c0020000008600800401800042084000500200021018884044002202180210060400498810240840018030018028300008080100000680400802020140800080001200000040a0200108020000400410008004e0500100810801020280900102020402800080440000044100400020000000081807003901210088418220010001a00002008008c200000020006040001000100000000500110010840203000008f020012000028068008600820050800008800008460001001830020021000002380200084050009000200001189204000011020000cc10800a0008023010218882004600300580288010a001080250420020060000102081000123210400101800014080042010418220000000000000a803010c80004080500000000040200004000000843080000000804018100000200030031400000800210000004100008010000001200100040200410010000804004080840000004a000004640036411011042016110280020000081000c80500000100400482800000000004000002120008000160004440404c028002080408404010000002000002e450004000001180500409029000020000408800020148008930808005040100800018089002000226040500602489590c0440100004004080410411010c000c2280000c0006882e200008082040261200000651004c0080004800010110062400101801c0800090000080004040118004000040000000000888004a20800802400200081004404200418004041a000002008e02600001280000005120008400000030108042000708000808000000004400008102403000010003c4a402208002401000140808000004048010000020c000040910000000100080081000004800040828820300004408400820050060802108010802100010001400402480000192400a00024070040d001c010640c112408000800110088000880000014008821540040041200402000230000c0004400080010104a90010081070000009091200000462020000100000004000402800400000006000a000086500004010200000600440008591440010011044a008000036a0001000000200c0000049000a30000c08000031090049205422200000004802100104808309011051614020040001010140014000800048220000006080002010400c4880181a100804004002101022001002410d2088824820020180084042000000008c40140801068000a20000011020000000011204080000000408490e0008148008024400900020001000040000440c2040000800808300020010000444004000100907420800080080008000209408425810024001200000000a2008c0404001081230421220001040008040401008080020000000022205412080c18008021000000002020200020010200230004482024110218230020040000100000210048004400008814000004000213408400c00021850900000004120008809004002800a0024020a28004041800401a000bc48004030001100404000041080080060040000400020025010806c04380000000c001002440000080041020480220004500208004800080000080001704110004400060410000802808402400050200001240020000120010a00000000c00018c4020100041a112018000045000228800408219090180080000050000100c0001b00500680008808301600002808080e8840c0000001022400b214000230400e100d10842402051201000180800208042000080010008420001209a008002100210004c0200821208201424402000082c0860066001005008020000580020440000888088d00000028000201800a020220422410040182000210200a084000420001180880a400006100900800032040500c00c400010000882800010208080060340408020000000450100a8680000020005004200410000206480050980000440020078010000100010300220c100200000440802100320080140238106018818090001800521480201150040044060020802062910408011040f020014000c4402004110018040020800080400222010800224000804800000804402800008110801426180004042200104410000820820080000201000a2000009014200102004400023000084414240038010012007208004060480600908400620242080440204000208101040400904c8290002400611800810001008000900000000030800082020001204842c008110000848801400a010000630201404010040020112880200004002411000411208098460000004022218810100011000b04000248100020200800080040020032401028200006400420b024880101010000000000110044100001500002b4200040021c128140000052049084024320b08002000000024304490040100000020080180404c0a0212402200410010680a18014082240600200224400ca502386250100038830084824080144080002000018c123240801040080042004004400200000401424080380021008cc0630800108050000800040a4840002000806040424000000405000120009d080060200c08408288204184001084000010000200204600000900080284010120400200002040806010003100820008020200800009020510008004904000600000202250244000028a220000400448840120000802002c20a081044000008800200040000882000400010102088027000002000a04c002124f0a8202300c102011102000002080100a020000001340180008300000000040002a800420020300103005006200c000608200a0190000000800000c81000800a041000000181010b00800881202842100082000106518014082601000802882002080908f1084002238140400240030040000000b000810010400110008404000024008290804241022a10cc000092280500c0021a00110008014001101c041020c1000080004c0582000900401185159000a00020040044400004012000c00042040049a024880080001088000414130401044000000000100200200249028000020002088000801012601040082008210000108400002088080000022b0000ec00000280100309040001040004402003100400885040100810404010050c00180842000000120c008100b00112c0100042130004c0200005818798100802921140020260601204000000000021001001000000809a42020401000002020024100110508010080c82d004000042804c0a00040020000104048000210400449130008000281002810100120004000040800581a420086406d000401800c02002000900c020441800002005700104089028010000000041180000100000010490000000000910000810044c120004052008c00080000020c0840000001005100000600000008220000000085508a00011828802c52e0000060028611033400002002000080000000000100010008c0001008180244300a18004208022001d100060020000189000128010000000001420081000008005400814900201001020a04000040420013440101400a00501200219005880000000002100800032018809602123100108000400000028480401800080008b0080220000044640000100008840010120080064000024008006800008881000c000000201081104480420c008000c8024102082002020001000403001a40084010c0120088820005002100800000440060102008040008000008008400040000cc0200180040001009030008210000282121900c40008200004048100004008700800a0010410000000104881042040000400600000440000021810018a2a4003012101401914000041080000000140c00420012080108020801800000200301a008a0e000111024c0c20060011c00c0400618224010060102002000400002010560480114000102080100094200001000022208800000201608180050030002010204402402b000020040c02060800480008a1c3008980244010010031068800001006202300803100801002420008108200018803000000001200000010a0c4001004030000100a8204140000208010881801002100380c0400020088000080200004eb400000849300c0001012000088200400400c004880020a1314008000000208000282580101280480040100180008000001880008200000010000188000120201008802080c0000000364088820800040801002001000205206000840040000001088000001080008a02101040000001481004082041226024002008004a10000001081001000180010018000400800002d5020010000440000009104202002200020410a4000007000200c105000000820092a00000008000300020888240020000c1940c080101020a00020808000009000000011001000814081110800080e30000009820043040c0000e400404d0040041020510005880840001000800740130908048040022403000010000108800110430800106000100002000550000801401000000200010010093000082002021400c10600120002210040100001006800000005840005100203600200044410000004043802012004400800a0020010040004948014a01200240300241800018c8164800000000001000020030000114010040010000801800100441280001130808260000100182024091000d0020030002320008000420002020010540000520080020122481040002d004001046000000a200808000090000040000002022080008000020020460000000020c844044022200112000400050020c0406200110201080440000080040010c100010000044000102008001000200000420401000110020200020c080000000208000c00000080108084e00040020810c4a00202000200020008000050080090102408a4010026173182900045810000800442080000880080040040000080080000202012940c11800500042004004000008448803022000040000000488000800380010100000000009000802001411802120008820400000010046282000005000480410c0c0402300800044048100000000206000809000004800300100a40002020010c0480808a06000000220121008128044410201c40400012000014180200c0001a0910200090000810081105111e02000020008020c80084190008040050a001000000003406404845000015200a20844100010100084128000090048024200008a20200400338040000800220080000146500000800800820000040090604c2041000240100222090010220008801800400009b01c0850521100008000004800002000480040000000000400020901011000210088311000400010000c80000010490000800c02411a0008001000011000822004000200846c0094082884084201008c6202002010000000a20000480400140020040100108000000000040122401a000280000001c40b008c000202c0002881445003008408400008400001801080080000501200140014013044000000004402860401000a4208040801001882801000004390710000160024000020000000208410100100080400320100082004042400424002403980008c00401a60491000080000012002a0528010008000025500028402000010000004400e8024c024040002000204408200c05000819000821022082002090010000420422100008100880a0822000005100100c0900101000400002001084c00001486020c00204100400014069018001200680202800058482a20140050804040600200002004401a120004c001010414006080210106c4060000008004004841220410540421102080050012004c10005800042100000200004004500420010007011200804200000e00802100112084008618200008800406001009980000000720520000061c0089b00c020223601000402880a06220000080000420888088280010010620ac021016005904880224800820048100088009814400008800064001905888002411320850000020000802140000000e00c60040000002100008408822480002005000a0020400020011002088404000000020460008204a4000020441100180080001240910020044c1014000012600a000400d80250310001074000122800200000810000a00000640000021000406910000002000100210018010060041048040024820204109022b00a018804000401001240080230000008402440002000008204000410808000640200a4005800034040989c084200910109cc846007000800000000001520420042a0400108800564102202000001110000440848623ac1c1100a00000810000016400082410022001200110802410320130028020091029140008090202400c180900611101440280002060008100101808040802c0000d0200100c00208104084600040000000285002000000c0180200302008014c04860810000040003182040009000190009020141100241000000002440000500c000083088205000010210420066080000024001710400d084000208030000bc08000a008002203000185000008004012000020410800001920401120200401000202010000024004010029c00831002042100404a2000840804020600812000101ac0002080004091080809010000020080242000102100008050001040004204201008110a000a102181420000040840080080600212888880008110008008800482281180800040000002c8042018000008000004040100200420112210011000082048100040012020080008084002000102220800010009100489000100034020420001804890600488040012040050094400000026002040030080f001800000400080100100100044004210000002408000884000800141100201040010044014811050020c424020801000800080040a00100001000409002048000044008c00401000150014c4400002200050801401002000140400008c0002000202000000c01080890200300103291102040400242000204080202808000220002081120006000201440c442010c080201800000000080983000200104080400000000002826010000300000408848000000004002022410a40c024c20022400003208081910380080000a0010001400404120020320000200840000104010001041403030040001100000208c202200081008804000000805200000000c00404084100010089208200010c100848000028104100020000010c0800524020040821418310800000000100000100240921001108800000000280002440000882100080002000004c000000109240860000080080106008020200200820020804044111602200020030000000108084001240008004400801080020800002010002024008002002085c40000900020e800002230804902000080100110112020010081c39265800000400008410c2800214002500a00040020009100e0000c51200808080101004018000d002658008040124008180040101c1700810150018200200000c0000088300100040080042000000101001000440820248010401002048000000c00c0080000080278c18000000502802000000480000a2001202100000601008810010101004108024c00404c0000021000090a104000a2000000202000808000880068062088840006204410020800000800008080000000008110001010004000000400400034020000000002000004200208004000600481104000004180004000020013008024000090008a018408800000000000000830140010030102004844280081c801109004550209400020100001050000058080009000820001004010180200100080000040226090200000004c0101400002190404000028001000000c00008004000000200010100004804001a10000000040c008800c1b008090120000220416001000c0080100180440002010010215000080004540a080510200011140480100026000100080600081020402000b80b44400200810040000002010000000005010040000090100201188a4002a823000002002180800514000000080040080080388a001060110084201800c000021401c4040298018010808030002040880404060100800400839080000608000010049820851909020040049050008020484000012024200200090000498040804200000008002082804000000400900c8000000002004001000300008310000044490000804001001008100200081220080000000122004020014000008102010008040002031005800000000002008001a1102200000000804412000000140a805100000e010010111208004000430400100000200802000420100001200800000034100001048000001400000100080124088044400800000002200008a10000112403804404c008000045844001008004480810126000400000104001000002850000028002220002001000400227203006000002000280180160000003800028028210002c000020001000002801860000120200024020002003024008112001201088080d020001c0080000200a220810020000000009300080240400282c10101030c8208040a020000a000200880110440880c01100c090002124008008500464060020084104000887008420820454160000242041010004820080a0202200249028801802380006080010410a209020200840400000000840041000480060002201083114000440210c0084329102205100c200000000028041000000880088280002800090022020001000100200008400a4006400000000420c10401000000001b0711a000010803ac004020601040000440000004010104204020980000840200040006000000000110000b00300010088808004911000004400110000000a002030431000000802009000054004908200010000830001083034002042000c8040181430404004426200002000080024000204482020100001814210000000a000c004080200900000000200882020002000d000000000010030030000023084001000122880480408180418000200820001800804620010004000a0012a4010004421000008444244443c1000901408022006090200002000810420000000114080400600008090040002002000200000000000c4000002910818000a00090104820004ea24802000105009012008a8000100220000200000000000c094024490088100214c10084804022000020204000000410048821004014218200011090040b828401060000009124428088001900a81a00028000400328208010e04004004020000004000c300802004231001508a0210c4000c002400012100082408200228b4000022088104008012001100088080000104224000050842804d640422020120680002090140c002000501a0080a4882010884029000202089000104204910000804c0a000500400c00020100040002006092000000009410102000001232008420002020000080a0000c000a808800006000a11003013088002348110403019490c000c1100308901c0004802008100a42510200a0004200000081400100203100008c0220418060000640501280881041020280110040004001200020c1080280000200510200ce140300000011008000002001801900048200008228460000820000304300000048803000042000402000030040002c0080420200041000041950041104800a00000020c01000080010000000500400128009101088182400200000c008090001d024100202801000100244002404018000004401000904028000200400008000022002044000114000000010000020082080282000008024000202881002100040200003000000081080044090100004211e00000ac08c2408200000040048080040880200010400500060040000002000a040000030000200011400002400008a6000004c400000030061204801008018020841200000c0000a03130004c004016864401202100000000204400a4000884000000400608080000010021154220010028220c288000c020088030311000040100414200000029002410004000004106401000002c610418200000440088000401c00020c00001a4a0002400008b8000230080006120064440040204604009b00002080605c0000002020001082010000600620118b0001004008000800001900000022005000040048400000001021088100104480000026081001000403000004800801504080422201b0001800000200400a0080024001100c0000204200290000008000408800003805001000480200610088100010034000000004000518100008000220004088000815100101210a0200030a00020020000000100005008000250050221000000000802300004040000840a2000200800080405402000a0010040002c402442b00020100409000cc44120208000802000010204018a42120020e000400010400020000000000040000200a20002010040045080100804010510000081000023300c4ac0540102010000000008004040020200100204000000012000200003520b1081001005a8108006260010021002000000308a0c2000620004028801a008808010c020480209003010e040550010224108004e00424140020002882200500000128803082004200110100001100011004022080140001010009200040002024040100000810005300000510003900008028000800065000842020000140012000000080429240250000000812112800000080000d0c1004081301210410020000893080000500000004220200040402840308014104804420021801241a02000018200f40448028001000804300c10019010404000000b000002211800648401011101060006001002004800423102800250000340100082220000047444020801044080005002710081070004405a02400004c01a0000080300008000205800c000002104c83001000200001f00400840000045002040008000420800e000910000a50100020242020c1000400c038481000003000000600202001012011000000200088000804611803509a18000500428000002010001104402a00400800840060112089051212011008022401003001044000a00020a460000001000029120630000010408000400001000800404400100040200000008900002202000184400200090000180444002000004402430020800400000900022201221032002048144800200080048000031102050042028008900048c00050080c08100220000008004020002c0c00040a102d00418c48020000000000414008008000e402202000c0004220010480802010001082302082101c0805008084080001002206249800051285038180000228c130002020a1906100010a0022121804005c04a014008018432481200000143110908004008201411000540024c8000008470040001000008000208000000483000030000088620024058440804980008100400000020020065015202040008000c07c011002b06000b4410800040032000040804651000000201101440d1186130001a00188540800306564188014040c3020000080010048c01085023001007420202400820000040101800000400010201001064040200500202880010010000032100100000000124000c008a00c00000800580000000008040000800040046028000008040200024280100082062018c00101a202020000810000000000000042210000100008000910004000423103000000082000200000000000001000000780401000000800200000810001140000001000404000200040100a4100408008880d0001620080000020080c02006100208020402020410000048424080001008400040000808a640000200109800f000008100010401502008004000221408000840000a200000801040002a00580900100008800002003000000400400a00081000040101020010000002498000c010204010600000000000040004100020800000100088acd0080024423014000200c41c4000000000030010008450000000200018a4810000108004e102008204001622431100801040040442202040004020c14000006014800000024002111000008010058104000a1004084080028810010640000001000240000104500ca0c0000201000110002064000120084000006008000802002100008280400000924c750048a905200e406400200000400400001000000200008410000c0200020001044089030003004022042000400800000002800000004000810000800000000280480444100400000014010498000008220441100480000002000004008220200040000000c00908000120100118808040510000100144c002008002012220000400450200001018018280204012800c062010001988004404000211050400200400800882022000801000a0008010c0e0041020100030000200012044c002806080000c04010318200004009208009488001120020000000040000400084209000051000400801090204400028c008108010440802d803422210220310400000024000010005000914008100000000118000840140100010002020010c22004c0434080040908000010006244980600a2080000000039001006404009800000200000080409480000043002000000000500800848030168044100010390000000420c00090010200105408040020005a0620280200010000880461000000122802020040090cc80031000200108415210000030c000008000441000800002004460500400c480800001300012000400004000490000404a2200230680120002102040000008000430920001c4080200601000004000543004900040040004030061000100802000800010806e000000808003a28002200001139000250000201000040000840120100220040000400200118008305800400000900000400094000418220080000005004000200280240000150800000000200118a0800000000040c00064424089000003b00000008900206220000028200010200004002202641202a030200001200280c081000800100080248020085000103810000820211800000044040200008100400000010000000000001080208000009820040028000220004044000040000801000200204000100001000c004000205008064106080000200090401002001000184006001004020c0104010c8023402008080000010000000008000020000009c025002808000800820800000008220044080000420440010000002009902809020492220020004000004000200d500100802000840404000084024000020082000000442008108a000100000100004000009040c8000018001448016c003420008100080080201000000200000064024010008021000000004940000090000010105000600011181000028000400c400210400800804400040102000009110500f010061000000000002100400004000600050004000442081020000c4c000800800042100014800000c040200400010040000010000002400200050c20020010284001052010808000001000201180000000401004000040004140000000010880c00040180100002000241000400069000000020284004510308020001040002011000826482008000800080004000040820000c20808000002700084d000000004201c00000064002002000180010002004001001900020401040002000610003120a4080060280000002520000206000c008004100048022401000180000080102014450068266101000040c0000020401000060200091001822600100401b000b01022060008020aa801802580001800100000000028100802800400814000000a091000420022083b00184080200001480200600002000405000000000400272800000100442001040a84020c400080804000000300022002212801080480053000210201400001008820040100100104020040402080d000000008000004010000000000000240000100840054000000004001810005040000000008210000000002100840d40480050d09c008020082846250000020000008020000008800080207000104c0804041000004000800250401010800014031086200010811801800009100122000408b040080c0080040002118000200a000008a200810001001402012081082008000000020000042021002000040182240a8402000000001000600210060080dc0400150010440cc08020000000020120800001000a0020000000080022211024032022080840488410082100410000004050001018000401101422200000c000240080202080008004022019a100002200019440800000020080040448000888000002002000000c00080000902000000320018010010062120104000200080881a000400200008948800050185448002004500441401c0020000010000020011004a00000000840cc0030040004000004000082040000803000305000300000000c02024002000001040300001280c2080001280900830000000009c0264030000804408a8015400000024000a08024000301008800580009317810010008210a0000018308400000110040000008002240706111204d0a80880028000200020248008ac444000001003000000010104100000e100000000400420110000020114100408000401200000440022200c8202406210000400d020004410841100040122044130800110010001400420881000882400280200818102029002000000100000902100061100020812000020001002000800800884880200000000018040010140042400000300800440080000b00010002121001011000002000c08004000208804000002074840400880480400018000a001441118101728020152001a04211000007060400b110100006000101800c0304404012004000413000200021022000000200800008010001004602008040000401040c00004100000000020000ca11a004808108001401010800121110100c0000020004008800580200a1004040000800800822100010000200208001040c0800482004c0040042100000204b20240410a600020012000000401060004200000220402004800000080200300000481340002020800102018020a00600097000004442030080000891004000000000000001800202000000220010004088030800000000b429804240000201184140120002120101060020040008001400101400c400c010030000020014082000481208000319002006000104086040c024490008008000820040104400100000002400100002000002102480010840300000400008100800209400000000500882cc848011000520900400000000400010720000080002004110000000008004800410000202218000030010883a8800300200000000c400020010000040000200044001b01680040000004001004208018121201008000022000c0000002200000100000000a0010000088110000801200042040180110008100400a0000043408000200800000005080002100004000c06400604840140600000184400060041000208002000120800c00038000800006101206291c02800030122040000010000011800008200080005004008a000000510001000001001245060000110682090010000220402d02202110a01200000812040084000810900002004088a5000370400000a01002000800100000100400000004f010c0100000482608800440a0240092088000040599800000201178920c0080020008504020060001008400000004002800400002801800080400002400e4000001001100600000800100040028c0a0400000040808000a0400040220000e10008028008202d801002120000800010000000024010006809002032010010404441022c00841800004303080008000400e0180080502540360000202910001000000204000084445000100320800030081200c862008208023100100000400300888000000000020c200002404018060100000001880020000000404640000020020040106009442000000d000408530011820c08d0024002808060408000000900000e0001104008000601000c20004140200080008400000008001a22045600080000410084440080100004001108000000c0000c000080000068004208400c0205800090400000c5082a04314000a000002000000881008086b8010002000010c800c4200200c0004c50002000300402200510860045c04218002901806040901020202c000080000885001000102120042004008040200009000a00000008009402000000000050810480803000002000040000008408a0010000000104060a200500200100000008000010002420c0010000200000004022001810000006000000000000040222180040044a4480800000002010000000200860408001800100100480004001d1908084800200802000000c0120001002003800001082080000080012000004003023004204000260000800000241180088000200830c28c000434008040002200100245080800210140084002002418000a80006400804046000090110804000012204110080101000082402a000680104840440021040080008100204208005080080000082640100000000c00050048008000000280400440143040110002000010020400014882001080000046040018440808400220000008611200000084422206020204004100010020000004104004480060000010004409000002200010000400800800000080182000018003408000000000000808009080800040920001103002000100201080220000044008184004d200800480000000024649004081a00000a0080001010000001800002000000c82180004010118000801084281004000610a806a0006801012043202200088c0000082800100000040002408800020011402108000000184000861050000080054100a02b800048000422001000004000100400300002006803005044000005000800c688201c0802404080400008c10010820102000080010410800100000040080a40c0200002040000100000009224022400800440000201006200204046080008000018180c041004820a000006808008000c4440008000610c08201081068010044420200401008005009009001002400008200400040000080001000000000101807401a00008040030800009084000022101006c0001043110000004020000a2000040300810001000004000000002082000124800000054000408040004900202c00600000044080000304800100098800001108000000100602036082102000004008000420243000300841440008600180000009001600001001400200400a00422000812240800200082200000001042642780040400011000c000801021081102240220100010000001000000011000004000000008830041060c00083200010802000880100008400100008000000510010000080200180110040000039400001000000048000410a2008882000614501600008000000100180000200000001044820020101008900000010220001040004a810010000000002c000050001a0008000040000400000000012801004008000000041280011000008002004004410200102480441008080080420300000422800001884040000010200110000001804100000102104810080800a018004c82000500040080200100010000002008088004000680408820400140300000c0240040000800100404041090c0000000002380d01001200508020000020001040409261080000024100100018008001000001004004000a040044000020000800d04200020018400801000010400800418008000004e880200100000281001800040480110116001402a002809020484c0204008e8082000001100c004700500c08e2004100000100804015600000808060020000408420010004081140000240000049c002029010c00600020080118040502312100c004200110119840004900004084080020042060090240001200018a408410000040c801080010040926080804200004c8001045108200080004800420000040846086000010000110006a10004182090e6000800260000200810000000468040000010101209000201000080c000c0110024016000091020800c0812040010200000081000088204048200001c4005004498820c01000002000000000200604080048040000002240804002000840000040005080018000001010000800000200100080000120000005000000080000001002101000000021002000084e20300000801804002080000a0006080130080008080400011401020458100086008400100a000210010008814200004000080000430011810090000008000a002204008029000c40082000a80210100a002a00800410e0008000002088a0110040004225100c00800c012000480202042200101600044000010a200260080000080000022801140000001620000920221001000002040001409800000400000000400020000000101000000002200420000000000881040220a10004804430200900002800640500050c20000000004044001010080800202040182044300008800208010001080081800202020000b008080400080440000000110408000000000002c108b20210080084002000050400c0000100808000100600a001062a33001002502480000100080020003010000008012008000080448800110029800202000000004002400000001080100100408200444000004104040100100220280184000282021204001800c010000020e014120010001102020002340120000a210300400800840c20000002042021111040025480883040100000104190100060000005800a00000c0000000000014000088220000e0008060081000101800002000008080004000000800801054000041204000e000180200010100001000000640008816200400300a8100000000000018880000010000001020000500021c800000804000080208000480080424202002820100000c0301001006018148000400203000408001080100010048000020140041182a02300000200550140000140080204100c0920042210009000460000010000240000080700490000112001040000032023800008800a24804000206484004880500400000001000110100000000c340400008c208004000000040000202010004008010000009d122000102084006406240308204006020901010004040028402800841180040001600348e1820021022000200420101800810c20010003000184862101c40002200000000210008048040400a01c00000000c084100000210800080045203042008000300499440000000810000001040010000008000800104400084203000c00000800040020000002810420800000c8000010220054435800000008100210c800220600000800002000046110080005010130000826010000080824400210008002200000010040400002052800d83044000012202a0001200844080081d10020803040042004110004202e0100046004010800a28020400018601980401200020200020000040000040000000321002440000000040040000011408001401000240800000020100100000002402004800000008100802000100080088004802490050cc05000110886400400000804080088420009002000104210000002020c02800d0018010000c0000200100190042000000090004006000c04004e200800200000400001040000000100000010000000400013040200000100000000083200001304008000800821032400102080020d1000800000050280000008494440000000000008120001400c000200000400040020004300091688000010800000a0100180c01a2200101448c024c000001000101422081000880800025300800c042010400000030030008000086044010001c0008808006804100c000001804600000a0081000202430101241104080300480980000200401000003041118200000a0480008200004a070106008001c400800400a000019040404027083040010324c8008911088010204082040800a00200004f00001000498004000001040010a0000001010000048003002200002093100000084000101010048282021000021800024200000240240040080001000000400200002002000110200420040000000022040101004020400000c0010001000008000003802000000410004000080040010000404058002602000001400204001605200040010001204000800100bc0088000104000042800882000880000100081800200200008084000004040008011000100501080040400020000008026000140184024000300840010c0004000108a00201000000080200000148000000802040200000a606048000001a48400040000008101000050008040080000820080000008900020000800000040826088800804400080c00c10001904140146420000e000000ce390100008080041111022001064800024010000008208000040004310004028024800100001800000300b1089023000000100806000300000800a02200008004000040a99c008400011100008105040208080000c000048580804a000800004140000110402880470003009001884000841200000600200410800000100200009001500000800800005014088040200801002801106001000380460c0824100208800850c100010402001010e02002288204000001000222000008000492042d00304840004110048104800001040002400800100100481002c100014000a0401001004003004288a00840080001008005a980000009010c040104004004000210106003010000000608101410142080080800008008a0100022400080131000098060800002a0820000000820006001008420408d104000220008c0080020020108000804800000808d00408222980480800044000064d46000221040202104008000000000700a000110112029023824444402a4090048800000010080000111000000000004000190010000830080002002000000044804600041014042880220001002000024801000000001190000282000022248000000020500208088001001a20002014102200100000a006c0000000606100010040000000001002010000464001400960080012600046485a00801000408200110040000380110118b000000010000c60005010000080600200000408741040100080100811806000000002400a900028025010100400000002140085001010008400400000421844080000000120250040230080000021001a88e00010001100012008002004004660206010040804004000680010400000410808081208480000c0100040000108000004208001400081000834080500040510008000441000200008010200002100800041800418004400a0a091040046040200920000046000010088000002052c08040884040803008000001014a00c40000050904600402240118008880120090002400400008000c00619000810008aa220020001802420000088004401000010000082200000100110420021120000000905310080840102610800900100400000449200020000040000000000100a80410040400182242120000047522400002c00000080004114008220003000044100400180c00400020922c800a4022810008a0982010440006400218020800000200300108000400400030000000000000520108001900008000024084012000010010d11000080102000000004c100000480168401401000002000608424003005000000480b0604000401000000002401018800ca05190409400041052000002080020014128000800800041800040024230412012020010282028002402200c0588685344008080000c21100004a00005320020010000904000003002008204420809200000300041040000000b8810204400130428000842203000800012280100c0805001000000802800d019040014a005200008048c03240100048110000020400026402a1281120000010408a0400400c000000804800088a004002006020a80102400a6002000040010600800c8000004100020400020041b00086080254c4a2000002800000000810802001000010102008020609a0100000028802c000008510820c0004110810852000410100004001210008400440000002082000020000002022283001046000340100000068040122000000104002804028a0006482005106010001000812480001000102098a40042000440402000040b00226045a2001000002002410080800140ca0000000060420000c000403800802005001004124810c0024202280004400590200000c100c128000000002010020200104221028980081200002004000000000c00040902100000008960202110000840002200d005021100c8012408c080601107802030216000000201000010000400082002428414020000002013000000000100208810000000d801100c41420880404000009100401004000200900000008100010000000c004120002020000010a2c80000120390200010000008040500000480000a904002300880010400060001100002000000000c01a0080008008245110209000008b01ce9010400220428020080024008040130400030040100444280100220038000015001940240000200002c08002040000000020001040000020c000000120401103800002180004015210095024010800001624002408810000200200006000000a00140000c8450000010080021000000200800020050080000000000040802848024608000800a0204012018030820000006402080000400c2820004080400100200811160a1000004008002cc08800000000d04000000008008202314004030180030904120010620800100410440800000114200002009113003000000904e48000000000881002102222020220a000010000022001801182800c842000800c002021000000400020200000000014020400800082000a020208a420100011000104080400300000440010001001001121300004180400400000c002c000400000104482000234008000041010005028000004000800020106000004480040010440014204493081900048004088100009540030840040003233420800a0020880001000800410000040620041100c0050010b00650000000204424c50b010000910084020000020208008228600001800000a422004001000001204104804a0042000007080200908320000400100000a06100000084924821180000800008000800002001060082284010008411c0080000412208015048800000e24088000080500090000032041802000090a40a0000080000011000000840300648040001002219480800002000054816230a0000081004028004000400c120010000804000001010180208020001019c400200000000011042010004c8000020100000004029800200004013809800c40608040020045064001009048280c08009004002000005080941000210200aa000800240c0001803803000000008004820020001040802008000401c00a0930090022c610100420200c2300200800000020420000820002000014010000010080002050142010a04409200083400800080000004890200120810004430800201200002001208821800b000201900000009020088400009804002000000411100100e204000141180851440200002203004008143000c0208000010800041100000002800050c024008082201800880002300106199810008000518000004020400080d003080010000840400040010208001000000000402800800000247012510008000001008181380000401020b0040104000088100424410801164080001008200c0800004003080400c00000010080000000000284402408300200000000c00009502410002c020014800400000080000089040340000002a0408210000280000010c0a04080000811800102080a0c20000824d0002800a0006001020480c0a00a20080208a800100800000c08004871080200104058080400421022802993000002008020600221c10003088108081000000020000222240805440100000608400010000008100080000808820001c000000841000002504114204000608050e20881001102100500280c0030002000020404000208820841040680122190008c09004c800020000001004400101180404840400014000008100c00948c180204001801061001a83000680e0000001240802004004011800c6003014810801100040600010000000048000020000020452145400800510000420281000180016010049018000101002000300008000060c105010241248490144040460083028801208a20245000081004000008081020401100c20001110080000004a800401c0044004000800c800040102200a20201161000400045220138000000004000288a8080000021404004808010405000a0005084080020000000a00084049400c8051000020020002408004020c0004000010004101240401000842003800280000008081020e1100900400804084040086006008200c000210008204002c0104100014004170010000001020d0e0040002010000080888001000000080080080008100800800c8081418000020100001022002000d0020020002018001e0004800a5400410080012204c0000000004000004406008000002000800040080080003010001014600400000802040a141280004288100088168000001801000804110920000080800010002080402008606010001004000204003244408a0000002280000200428410000080000300200000005000c000001001405e02901000000000000020600801022080081800400001842150000000008040052800002c0020410000018020000ce200000400420860040a800000060000a0000002001800010004218000084020202242000100000300100480000200004082002008420400a0084086008214000010400000083602004144400004800004028004010010008240024c1100444202410000480000000240800400a020011210c0050a0a0010400605102000002601c082021028400043e822401002281000104010400250011818000000008c8000010101000002204460009000000800090000080040508030080000401448000202001608820000041001304048001031018000422c420080c000c0103000000020220e2004414022101020800309080022082020074048018448007400842000910000200a900008084000100c00022c10241202040000420ae100010000850000000000100200010000100400810010108002104080410c1020400004118001000020000140002004110100000a28840007200000004d01a0080044002008408020800b009834404402400b000001048104000900448200004002004006020a080805300000a08002200c010800040801001082248000400200000051404406018000100400628110060004140088100004502c00a80000204200202900488001010843060100008d02c00240041000202102084008008002400040a000060800101000400846000604801608110088010000306320321011804001000402006440020000428801004108000ca04102150c000220100208040000004a80000000320408420002024051804000008218114020008120020842028808481068031600091022a0050010240880942103080100901030001002080180000404028208009820800000410380104242220008313c00004000040c0026206804480001082c000800400b414932000000c0082014208020000020801000008209080200c004000a0094142202000000000402090a000005804004140a000244541220082a000202121100092040001106130400002480881c000000200040800400100200514002210009010400020140018000c20008804000001020000002242210011004040002011010440000000034180085182008000102a0200190e041000120822400040001800800900410008c01c0020000980084404418020e0008200324009021c40007040800808200110000000002002080000001080004008a00000004100408428300020000009a1210002008400000800020c0100211800088224000080410000001800800081c4040000000000a000a01840044402600000440040040902000102008210408020a22041010882048000010448040003042e4000210a148000000000020010044140205010100000c03010008800000208008000a07020000208004024080100080000080002040000900510000e004094c200000480401003908000011100190a40800240034810084012021544001020040900001802028580400822000020d01802c880000002102b0080108080084008000258420281000002440600200100208400008040080c000000202080005110008c0042210102001209000844802204002000100008040611200088000003011241000002a001a1000400224801001c080054024809040100000200200300408000c42024c0200280900012443801050004013129015821000000200000080000020000c604020002000009040206008000a24400401430480240010060909024802000000200802008000008048039202000002080060000002680000100000101008710000820200111008080004a0020001000002008801104401080e0c800800080020002a0000380d100044004120200100020161002401000010008020084021801800002010000a00800140411000a010004420000004100820000004c00028031000198000081204002007102000124210004000080402800804000002400010018002c802c00220000000300050002010131c200000010020860102000001c0020100210340000008100020001c00004400000000000000700800000000104000104404400c0000000a0402040481045488000000404000800000808180000a101400c80100400920020000020004060000008000001801082001180080880400c00000104041302991304c10200420240480204010003000408100020800421002300142400200008010090040013308083000000400820000001012068c0100002224008040044014c0001080308100800094000002008020b005000000004800000b2100015200010018008400400001900000000000002008220003008108002202a00000002620202000108100001c91000c02000100200800440804801044002000002004000001200008820030140480220004230001040800001180808004204008020900240122010100444400008148084000040008000000208400040000001500000900508142a600010040113080100002220418100022042101401400001000010850048481c44006000202030288088002800081800004102112970424204000a00d6140000800009405023100080204818000880048956024010000c22501000840244080028ac81420808020010044020020001008a0250300884100000006000a000300a30020404804802040a10040b004080080490201011900488025806500000d008020028008a00022002080800004140000402000a00000000401230008108c000d120000000240800080401000430100200080850000400008907400080400c000010204800844000000030010440000c220000820003a0080004800000c80165000025090004080000010480000040000850804805800401112020001800180000242250108200040004080940280400c0802280544100000800002021000900144840000010404048001080084200130e03801800024100000000000200132900c241020058801004420140100000000400820040002205001001240c00021900204002084a580080d040410080410601310410010892308a0804685020000a009888140056006004000810010000200000082000440208020020000000014580000000000410c02106000008110000034030200901000002080800c00020050000040004010020100022209001804084100200819468000000401808424002000000c10410031000040800000b0000402040800000008004036000051082200008000000042000010424008870000008051080100020080280800000010028001001280209000200814c140000801808402000040020000200210008020404831c000044040042800202100000200000400140008290014800620400000800080080080c000248082010200000040080000000600100800000284000400040020920210000000040c81000080200000000800480006208006008200008440c085601c008402004480010000400080000880008000050040008806002400400c0008002588005910002028008a825000440200806540029000030048000005000800000401a0008000000200109000003021800042100108108d0010100100400100110a2004800808588001004a002101020210050000000000000010110340050822020c182040000440000000000010020800080000000110808002481810000002008210001000001041000100004908000d00a702c01004022400080000900000000010000a80000000200400540424041c800018100245020001020021022290020402000000a8d000000840028022011001200018c00008080800022000000000000424104a4d00302105202081200021200000cc04000080000004000408000280640422a8106040400211806048000000008609200010a0010cc000052009302512c00001008802000800001510002800000000c000002c81400102003892000a200200600289000441040891801000000c0005002164100090000040100801084040400008000200a200028600c00424022080801000221400282600801c01000042300510000c300080000000003410014400200000401002000002081084000008000200010008227801212080200600000c20190800000108008500023408000803640030440000008901005000000800400b88c80040100081862004102000214c0242244100081020001001240410080010080004208e054400600420050000080300011000000020400000002700480010000048020013228000000002100b006102080a018300804021c71200a800000950800101100100108009000020000209000800200000000440002500004100020011240042200020200040810200408008002000005000000200008600010a000e4001000002000200060202c260481040002002b00209000180120008002028003000404800200840202c8808016026040800100204004520020001010060022c0200200000221c10020100004804010008400082901104094000040940804440300000380004000001024c9204020005c3c2004002001140805002100106001a4410000082004100101800481500000012c0804003c81000020280024044041000000416808a800244002009902204120240002400030c801000480222500040040c000214380044710000010068013000008208c80200020000224004206000209005002010400120108199008804002400064044250000a080604000410940860024520004008b6444a082c134000205000c04040090b001008002201801008c10001024000464000000008004903000103000100208100180010001220400022089101200002900240000100006100810000800269802800180c881082800208400208000008070a0020220205d4100000000000100001a0042042010a12000082006002440020710e7c8100000084821a20190c00008144002420c0004111000000b0011400100520000000000400000080002a00401000000011822210064030008112200102c000001203203040004002100000420459121003160102002a062046224010008048a00880000280900500000820080010004300045000101008800150f80104c8208a201000c0004000080110000040000024008000c000044c0000403202020000000200000408100400800081820000b8400800842043010210800008008100041205022000010000802000241200008243000100020010103025804002c08008410400040000402000200000801002102800004284000220180050800000a08080002000000c10000452049180180000004004080000100402800a0e042400042020088040003000408c042122c0818040004090984090000480600000000012040804100010e4010220c0020010020000004c0201000400c801000807083000200c8014010081244d00a00458804080c110200a100200880004808000002000020008008000142080a0010020c40520004800500008c004801900080c004800000e01020181849a02010010056412008800009804800520000210010004880044100484004c00020080200040a80200094408220000000001002000828100600160402080088000100018100000208100884200500060800488202801086000000114000080002c20001c00080100100000804100441841a008002282040000000040020002009025511000000000c0000c00000004824010005801020a8000000000030101180084401308108000020048030800006000000008a441b02001802868040205000000840130100418800012041001004600240140008101c4090000802020940083100216c7000007400000140009a88000020040005004800808000900a180400a0000096140100001002a11102800800002000008400000008012000901040000a0900041101084000442008000005820080413080a002201000118400453124080000000200200000000400031c885002102809824000000080090440000400820048020000302010008520008100010422310000009007000000000004200000810040080000280449014040800a0000004002014880408002280900004008124000002e000010008000000020100269c084014100018000010044100841003014118808002001012002064b0002000800004000200c0b40080000080248402000901400000001044a0010000005011044010200081200c10020200200001200028001000000a2011000a802020c00438402a041000000c040800000800800004110540440800000a001840000880000314100000000080058000024080400004200001841320080820000004000104000001c1004000820000400800007400000800000000892040100046800800022018400480222800000000300000008840000804095400244100700000840000041100412000000320c010401000001802804181248200142130000000000200000004000860c000009a0002100140100800c4000000004000610000000804030010000086002a012000008000420000000000000020890208004001021089006190204a002a2002111190040024202003000801000200a0010000c100108040010000082040001002109080200020300021100102a10018002c414000086001800d2000200c00022100480000000a00411180800240081002000420154200c00200103008000290000c8005800402500004850c124840402280001000160100000008020008000202002000000008020600420440103005849800208030000a002300a1100024000228301004204500180000005c000021000091180020240002c0c10000000880180000004998002c3003000b200c00049000044010010230060002044046840008000720a11280802062000140000640020008800802606002c02214002208000c804600008200000049420000008840a1408304020000093489a00804000209100a00812091c0000002c100100004800010c400900480802101100109021400000410240102000100600d000000081c088010400001000000020080040101902200000000003140905002208400180c000400a4020014010424088022c010041000240a022000082400062080308000284040041504080104040502600a28800440000004042004110004020018a000080000002001802044012000098048920000010809224800000000000400001810800c000400340c0002020103404104410000001004440000200480151600800841021001004100000504626000002000002008000000050600040410480185202005810c2000080442004800010009002061020404100120009100800602600840000000201000100000082009928044401008c040040020001400000040002040000100000201c442082410800000000208004020201049a200010104030000080108084600901c88090008100c0420100002001004040001010140404402012101800400c12a400000480000c20020080400206022000000120401001008400088886000404010020320024000604504408000000000440300088020080a4001601080d04000000080000102004810000022045902e040401e804100062c00c210940206800000aa42001006301000400a0008032001440c080000010088000040a02080280000310000040000004000200100004206000100018012010cc0062008034204010301080040008044100020404022022000000040410211000068402001044004044830818804040023001900001220000005080260132180980022c0604000c0022c30ad800440044000001000000002810000004200200800044000003000018004400e200000504022080100a800201800000008408004033001044000000210020000020010040902000082008208020010e0848000400000e090104012281110021400300409000880800000c000020000020080000000070410208c2021000064200010020000800000102008108410200880200480000100080900000908400006002004002000480010118000002004a0a08040040820080880020000810002001e04018a00808002040400002804048004080449a02010000e002811610000100040000080000060028401801000800100000600420028310308026108008800c0000110106410a0000101e441940006020801208008020810405010000080118800229000400060026212392404400029400a0a4020001201810080002220808404424010926080081100811080a0500a80003b1c0824090480840402a9220200c080910108b08200a0000318100400408002000040020008120c0b08481008025020040000470060000001800000002000200180540100110030010000162409906c42000082180400c81020040100082000000000800200400001c02040002100404000031048104c02204801600000600400080015002800000000000800029000c800001140004ca0040050060a6000002200180000222001000050040010102019061882a4908000801100000124004902101200a040405200010020020000502042006022001501006001020348900800300000200040021402044840400080728800042002000000002000209002400200105140002209000021013045000002800000042000220200a0102500000034c0014080008002214000000803000060228080428000848900801101082104c0440200030108004116000822060212a008024480b00201008a1400001185008a0000041190000008000002030a801000030c020000015000c0100008500019000002601008004000009600c010208c200406000802000280400080701100010080044070010005600100a09024201000000020100346000200000c048032109802000008800184080000028040894104116000002040104042000804808038180608e5400209040404659100000021000000010000840311500801481800000190004004a000700208000049010a40420001002980804400020102040001001000430c02000000000000090a60290200000000d03800080300300c0000026888003800000a004000015010260090072064180308000808510002410150000400000000c000e10000980500080300808414000200c834800800501802000000c02008a00100110840020060020006000000c51860400108042008376a00a000240200100410160000810100804401010c080100a20800002c0000001000104b02500103100320400a0000004a00804d018108004621120c4054008008408900002001000020080800020025a0480400080000c0028400000000004500020041880180106020000001b3001018400200208b10000800d410020080024406304011004010020080004000000000c20a240042b0001a04401002004400c0100090200000620000001280001040080004000020100a001000000200800806c10000840000c220200180400025000080088014008010000462000802050018400000220080000010010000100010140808a2600030000208c100068000000800000020108000210004418060020904800804a110000004a044000400008008c020c530000108400400849000008000200002020a61002038060020004c1c1081028000002500101cc10201c61002006014044000060003040898060400204000000c020098008040228080400110068200008130004860080004440002009000a08606080000010042021808002000806b45800040800250210090a501000080801022102200014004702c4090008604055530848020141008080084a0110090000000482a1044000680000000c000000424010240000803020100000040a08040000000004c001a44801000130200400500103880012000100100004002000010000050024810200990a0000008000000000a1102000030100402004001050000001c02e00100800040f280010000040000021010008040520008008580080008104014000014020000041402841000000004004010410052204080000400028000600080000002000000800060000800808108181100080120120000004004064194c0c084801581400402280329202928008000208044400025080100100000820000803120042020014e000510118800802002401060080008bb10140800000820012000a0001408000c00002021082140000003000040c00080040040402040078114800c0a22058008200020002000144000202c100004000110200000a0400004310204020000010042000600000848d004000020e8101050054210200a408000808840406010b216080002c204000020201c2001002c000000001008088200800410050000001040008f8000200340040004000000100000128001060042080a100104000004100000409000010c8000600030008089006010000241434100200202949a22041401202200802003000000020141200580802041421100042803150050000a00140401901c04001028000807800020000a806802800880608482685420889801400001130108000200102100004200008340086040041c01002404103b401048600102a110108a00280100400c60004102002004020010800980802002001000208500000840800206c25008144038c106b00a0800500101021000009018000040100204031300148c0940482080000080400050c008000100a421000610800004104210022090022020008c08022582201400840084440400000018001002408000000000a014020804400200000608010021820001412010004080002000010804040040000088000048100000000a020400080004800001030802000084001c000020000090020089002a00000840002400000082008000214100084022807006008402e080001884000040010000000000000140004000000009a0410120320804ca2040022811804002010100000928000222240000420000c01880005200100100000040010008190035210018108000a21a003200000800020802012002040088008000410132201802200208ca8100000020010040050200008000c00004000008c04408811000124848402080024442000400c0c68080031008004200220000800080142280108c40e8005280402104400100800080044003554002000002002008140102108008080608400001800604a30000800301101070880bc10041a4054102000013ae1020840002200044080211441020802404012411804200e003001000082020000000000400000000a0485000001003608042001222104084001048800c546000001010c044000004200080060004400600604000000004004010000a0c0004004802409a908280300001201080210186008100028000040c004000900410004004000c004200200000030c00a6010800a08010000080880480008210800008202420900a10040005300400080002021008042000400000008900205001040820209000080000002420080c04001404008009010a40000c881800000000110080104801081000007000000002000c08284060000051106158404400001202300001002100012805210100001404000002380201028000920010014064001010200984000e00060898040143010084204010440855040180008010dc02008002400284020004280000204024010448800000000b0408040c00801811424085240104c100502000001000420233100000480002004814008403008830404068000500081040020500051004002290a0000800000420080000440001082000186128a10000000919000100001003000001c014e00240420000801200012010004280018ac8002c418012082405831a00420440404020800800007000600001420801000042808000200310208020220911040006040b0040420a1c01001900c020100800e80403402001028800014010106006c820000001088800a0000101400004000301191000120c02a0448000100b108c08060803041421404022221300204000800020000044010080a10800008200a0004020916061105021000100884c4c08880068888080200208000001220212000200004019010008c00880001000510001210828020042000002101308210000c0010c491004101000c240018210009064816215018804402200000c18200000090000008040111018000000021c0202004024000201c000201000805002088000002140c40000001644802000a21a0002360100008808a60c08001000000080140a00880020188000880000026a00080000581020200001049000200040604001002104080002010010040e20000810080004000204008c00000004950000000188402018008018180880066400104600004020011002080100021110104803240001c018044000100900004080410018830200000212000000000e1000000004424004005c00001441800082700600000010410c1000504004028040000090a2009000200b8000402002002002002400809452c08000001040000000008001000401000128c00863181002104024a0c3850000408238e894004812260400840004100000408130008050100020048030400004448205400004080240328860016a4081200442040080232800044002012408800404802801800040501100104099808000401000002010280c5a000148000040000470000000103000080081000244030224208040040020812080100400000400200090000840020a0220001800040004008012000020000101a02000003210a004200200000024200420a10004008814030620a010c0241001100480a0c00081000004802004180020400050080001204006000000012c012008001402000a0010040101c100001040240840000040000010400003444008100100044002c00401400800000812008b0668003080000c02240058030080009000300002000015009105001019041280000100101060011022800005509000a00240111080011825002000220010000008102002218100000000150c01299060000009000003000040a240200880a00820000022103020002000000500802042410000900880a00060110041200800804c0800001800118004819000851610000040500004000050c02410060001000002000000e0000200000004900110810240400348c80880030200003449030021030400506002000280000400120184000284405000040404802004110000500100015000042000004000804201010680000081100021008002000004c4cc0400000a000940000211041008800014084024006000002800800200000110010054020800102000001081004400800052000000046062181610810000009a00200500a00000d0006002800100288608000819c0003110011000520000000108080404c102090204006060c02040c80004109220d004400201000c0000040000004209e805110000000201100800021041104000200804000000004000e0010084000204002202000400c100000000841101080000080400802220060054d001800004080000000080a84610004140040001081004040000000002000002600000b08000200100289000095000000104008210009000c020403a100801000011000104000000020812001020002282008401601800411042100041000088800000010c0800200000210430218000488088004001051420c80010000020407024320201051000002a0100020104001c1000080610b000c8004c002000000043003088190800400002202690000000240218040081000012020006000000a001004000000018100021400014448003004800c0400200200008004418800203804414000441100400040440002000213390403100022004a011049400003200180085c0001c06000486b033000000000608300000292244080000008240b1104880140020251410105012000c1411c4002011008001c80a130038000c00000000a0400200400014002064801108080d88080040910005814004080400806000242484000080244001000100081000b00100801200000c40040044d82000006001110008102840001100008100020520020001420529010a020020002a080006022115000240a100000008400580200004a80000420701000c3220100900418844420c20088604a0001a0004100002868000e9001120400001021011009201524400a00498000090040812120202401088290000600030480044800204100008422401001040000400000880f911812220c00102005340032048000804090040002003020008004280040000040008000100440000c10800800140441028004010060001000201802001100000100040830058000044884212024800910400804884000982900001355123081000001a0251211800814101001800002002100b00a060800042c8000002000010800140082108111000080040c0000800300208000002211000820010000020a0880082410044000100c40210103804000000220400041431000000000010902000000400000420080440044020818000820000011000840400300400800d00040801209040000118210800200001246100000210200140209001000800083004803920442000010000000228002801000400001204000400108108010008002000002804200500210000081300041014009000000020080002480011440202c022200200c900045c10200480000d0501001000080400000800080200048000000020400880104000000220000000020014084802000002810004a00821d000c0003100008400000c00000800046000110010080700042010084800400018004100000001140800600106410048001000080448d006000a02008014008004402000008000000080000028000400040020200180044200a608040000020000002000020480402a001404002100000000100000184000500024c2000802403210000100001868070500045101080008c12102451000280004300030040800000020400122408100800c200040000902000211100108028521066012001002c011011810006a211000000004a12050800001021058028080028000000000400080040a060000000008000440000800030000040240008100800404400800800110000206000201038080100808001088000240029011000006046110044211011021440084200900008002801020000210c088060008801004a800000080080000000008a0004604a2600d200840080100800640200429102051000127000000020000680100081800008002000286000620020022603100b00404040469080100028800100041022220220080204081000100008a0148802a2001800800000880c42202110104000020e0002080aa061101880094308000009040000c02040800080080000028000028014000028040000254040480a0807ac10054002000000402022602101900840000240000014006044201980402609800810000090020000100000040000041802040009000400800226800102040082038104000022001000a000421008a00800001108000a902010200001000600002018082084010001501400050200b0200c202438006800020801800000008002208920008c200504000030060000808924804002000900080026200000000010040000000200200300480908020020004000a2044000080020018020000000200004110000000000100000e000400400400000320041040060002001230200802009a010800020002a021c0100001010000000024085405008000810000800004000000010684000200024841004000202000200090000030804802000008080100401d00800180600400000102408020006120d100460081000800281080080c00060000002040026008010009000020200101d404840000284120000041000000000021081000002000100001404000206080404089000010001812001040110502000210080040000032000018800021000020b0008003c08040c40400008100840220000400080004820200000000c52000801000c206509208880040900088010000d3340100280608000010040004080018004004411400000a40002000124008000111a800c08000010200120400800000200000010411900008002402028840500080440810000488260020400024281001000000480105200000408000004051004011000c090234200420041800800100800440080000000008020980040008008008600a0002410034012040d000050002200606001200200042000020008800120022102200200440900880f0008010014802020025040004400040108001040012401004006000019a00c00c50000090000000402000824802006001420080080300400818400002080000000000090000000420001026102009000005801440600088900840210181100220001001003000080000690a02000086001104000080002200080000c221013800000000400000401a40010010020004000908202808b00502011802000000520012e40040020a100081000001002002600e110011002c0000001082000028008100000b0000000028c6400080410000c0030400880008a080200110801020800000002084000308000000430000802001006000200400204008020010009000000012000420001001041081001100004202420000002000002200410000910408000040000008026001812001081241002000000010000a0000100200112080900024800831a085000120018400008001000020a528000801000002000001010001940010005001004000008800400940400c804010001c01040000140080204001002000404d0428008000091000022200008204000429803058010204101c2002000008080080328150408000080304000152808000400420800000000040004008130c208040020029020400162a020000881000020580000000004400084000000211000001c0200030800100c0003100100621068000802012224100000008c002000400018000000c141800e20440800a0804444042001005002000058320a0040002393008060405000000082000010a80000000c1200100800008281080040200000010112200000c000800020450020000000508100181040040430040004100680100240480041180080012000002312000483840100880208200020302044001002880484004132401380c082400403040800020004000000100430008004a020010501040104014400004040030221102800100000200800400001820000000021104008013400000d000045026005090008020110208400110800001086044400011010805800040161000000410188080460800048111804903400021000400004244000040002a0800106402340520100058020400008a0a0082884001918008001c001004840081011000800008010021916800011414000018044408610400240400081140000a1901240040200260204010254000001809000212000000000a8002000400212048001000080040002004448028024409004001400500000890040010220000002000400004014a00001000880040020002041000040218000806008000a40800440200004c10000103408004025880001020c8032401010a298000c10080115000401000000c108002100004cc0042090120100040058008040010403b014200800444a000000a0001b124000c100112248000080002000044000020210002002444405040100284200018000200400913000008002003000c0044209086408100480300000080200100020490010402030083945040488211011812000001040014080030026224841062008100000000c0012000000448a00800400000040102801d6402000000a01041208000040808020601802002040080000c00408040d02060001082500800201c2086902191010400094000122c41080000ac800856009000416802410a2020042000000c00000090040000022000200110010000200000000002000004400800c780a8080009014001000040822408000880020040020110080020005088000806408100048000085000000000000102419248844100810280080100000020090410002000000800002608000880810100060008408010130820100808000020200115251000503200040000807508c302400000c000004100080002200000080100008130000228000020409041004004895a080000035800880000840040806000020410111040422000000049000180260010000040000030248222000c01101881108006000030938004301400c820000082400002802502a00200280210188004000000006a00200040000440000008800408c40000824801a0000208080120001040020800000000020030020000000098090060010a10810021a240400000000000200010830c800020280000c0710300003800740102a000081c100010a0a0040044014042081805080640800001420020090900004010000400040842002800000102000018140026000001480c000082c0100080002020830404040000800040200840008000000000900040040003000108100181400000a40020200014000202008628830000040008284000f10400840600022008080018008004220000004801206002084410004000000022a0080000000008223b042060010600a810480016000000090110c4010200020002010c33000040000040000050024410880060000000000040c12442000a000801c4000008904080020100000054000290002580304091025000160081014004008022080818800a00208640020201011020004808204000020000008c400100000081000040010010114220001080822003100200010081025005000008004988000104600100c000a00a0000180010042020808000090040200000001000000000000000102011100c008000010409c02010024082080088020281040402400000041000040000208410201001080080000204008280884001000004104208810020054100022000000108500400000c404c00202400000001000004200200a20000c0020a0000002001030088000010a8040004088e0042102800010008b8611000080030000144010002031009809000040248000200508000000002040000102081004c0008a00500408020002010001400110008000040b00001021048800c02120700200083000880100380220108000100020801040020280180400500440420880000449004c0440800530008008040002080020007002016008250018020430008003004121288002844006041b008800040001840000600110008458000123c0000884210c0110204010810100000c842411840801220080004904080231006180000100800200000008500082108048000000001028900410c02c800000002000c004000100008900412004900060000000002004010000202001042000060020000090160010821004802000000280400400440000040002004100019200100002800040d802000000080200001008091862800010012c08000210820580000014a06008804004004c114024000400000081206000000a012218000100c00420021100008000004018000005060001104002000420020000000000080820000824020008000061a52000030000806008883400080041010088440000000c1002c0000008002404201410004000020000940401000204004002220140050042001380180100c020380404a00220c2000008001e0030000140000004001000002020400100400810200020080008080801008004d002000180808004491400000142092240006000082000020024000086100011ac00100009014800044080500000004849438000240a0010110802200125002000000200108240810410d110101004001160100048830038000c000020068e018204050010880340800000200200880040004030106208002408800400800201180040208100000810008002010001000014640802018080800088200030000008400848401000200280a40a0881000002009a00e01100440040000051025180028804000201402880500000000038010040000001200001002019068c200051150401200100004180420800100168080000004000006040001050000200000120014000401000000084802080802048000200220041800041002e000044000a012030081100011080010442000020180044000010001045100202828008100000a108000600000060020848004005006208004cd8a001000420006001180080040000210008000000108880000800200a00021020195804803204083111100006012040100080000200004040002000106000000250608001100810008780005010212000048882400851480400009220104000005000090808040000c03340040002310200400000000200000000041300800b1000018281004048011020a00080020020102001204100400128800c1008800a48111000800040b2a20000c00003082002041001014820803000c0010008020240600800300200800030000000040080000084000020220000800010041500010050600010883204000000082280814e0100004000844180600500c4001020840200800ca0c20202202140384000888c0207201024420200050b100000000130000000000000410029801740000080000001142000810010222c4000200000288005004040010060008000822b450c100400020001000062006000214008200020184086008100001140e080008008009830810020000000002220010220800021000841016208080800480410810020080040240008804814521c090000002d00000a010064310000000000000060000000200000008100000000000c80000002220100000024800000c0c900000200000200088000800400400000008200802400000000002101120009014800001002000000000a002008c20050029844000040181018408000280020080852080100080804400020028100020800010000084408000c2500008108208108000801301000400040010000410a20012008004000080040480340210000102000006811000000000441000000508c000b8012008070481003120200410200100009401048a5000040502121084080080000310018000022002002048082008000c0104003004000900657281810000000000801814048c0101300084008000040014000002080201040840400008c00040200200198808110608000a226220440005146010c904000004010104880800402
private def highMask : ℕ := 0xffffffffffffffffffffffffffffffffffffffbfffeffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbff7ffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffefffffffffffffffdffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffdfffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffefffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffeffffffffffeffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffeffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffffdfbfefffffffffffffffffffffffffffffffffffffffffffffffffff7fffffdfbfffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbffffffffffff7ffffeffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffdffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffdffffffffffffffffffffffffbfffffffffffff7dffffffffffdfffffffffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7fffffbffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffff7ffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbfdfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffcffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77fffffffffffffff7ffffffffffffffffffffffffffffeffff7fffbfffffffffffffeffffefffffffffffffffffbfffffffff7fffffffdffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffffffdffffffffffffbfffffffffbffffffffefffffffbfffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffef7fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffff7fffffffffeffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffefffffdffffffdffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffbffffffffffefffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffdefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefff7fff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffdffffffffffffffffffffffffffbfffffffffffffdfffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffdffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffff7ffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffdffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffbffffffffffffeffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffefffffffffffffff7ffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffefffffffff7fffffffffffffff3ffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefdffffffffffffffffffffffffffff7fffffffdffffffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffdffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffefbfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7ffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffffffffffffffffffeffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffefefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffffffffffffffffffbfffffffffffffffffeffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffbfffffbfedffeffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffbfffffffffffffffffffffffffffffffffbfffffffdffff7ffffffffffffffff7ffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffff7fffffffffffffffffef7fffffff7ffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffbffffffffffffffffffffffffffffbffffffffffffffffbffffefffeffffffffffffffffffffffffdff7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbfdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffbeffffffffbfffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffff7ffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffbffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeefffff7ffffffffbffffffffffffffffffffffffffff7fffffffffffffffff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fffffffffffffff7fffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffeefffffdffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7fffffefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbeffffffffbffffffffffffffffffffffffffffffeefffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffefffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7fffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbffffffffffffffffffffdffffffeffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7fffffbffffffffffffffff7ffffffffdfffffffffffffff7ffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffbffffffffffffffffffeffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffeeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbffffffbefffffffffffffffffffdffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffff77ffffffffbfffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffb7ffdffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffefffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffbfffdfffffffffffffffffffffffffffdfffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffff7ffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfff7fffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbeffffffffffffffffefffffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffff7ffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffff3fdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7ffffffffffffffffffbffffffffffdff7ffffffffffffffeffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffbffffffffffefffffdffffffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffff7ffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffbffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffdfffffffffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffebffffdfffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffbffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddffdffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdefffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffefffffffffff7ffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffdfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff77ffbffffffffffffffff7feffffffffbffffffffffffffffff7fffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdff7fffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffdfffeffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeff7fffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffff7fffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbff7fffffffffffefffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffefffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffff7fffffffffff7ffffffdffffffffbfffbfffdffffffffffffff7fffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffffffdffffffff7ffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffbffffffffffffffefffffffffffffbfff7fbfffffffffbfffffffeffffffffffffffbffffffffffffffffffffffff7fffeffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffdfffffffffffffffddffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffdfffffffffffffffffffffffffffffffffdfffeffffffffff7fffffffffffffffffffffffffeffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffbfffbfffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffefffffffffbfffff7fffbfffffffffffffdffffffffffdfffffffffeffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffeffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7fffffdfffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffedfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffafffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffffff7ffffffdffffffffffffffffffffffffefffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffff7ffffffffffffff7ffffffffffffffffffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffeffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7fffffffffffffffffbffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffff7ffffffffffffffdbfff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffeffffffffffffffffffffffffffdffbffffffeffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffff7ffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffefffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffdeffffffffffffffffffffffffffffffffffffffffffefffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffffffffffffffefffffffffffffefffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffeffffffffffffdffffffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffdfffffffffffffefff7fffffffffdf7fffffffffffffffffffffef7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7ffbff7ffffffffffffffbffffffffffff7ffffffffffffffffffffffffff7fefffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffefffffffffefffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffff7fffdffffffffffffffffffffefffeffffffefff7feffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffefffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffff7fffffffffefffbffffffffffffffffffffffffffffbffffffbf7ffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffefffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffeffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffff7fffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffff7ffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffeffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffffefff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffffffffffffffffff7ffffffffffeffffff7ffffefffffffffffffffffffbfffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffbffffffbfffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffeff7fffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff7fefffffffffffffffffffefffffffffffffffbffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffeffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefffff7ffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdfffffbfffffffffffffffffff7fffffffffbffffffbfffffffffffffffffffffffeffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffdfffffffffffffffffffffffbffdeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdffefffdffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffffffff7ffffffffffffffdfbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfffffffffffffffffff7effffffffffffffffbffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fe7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffbffffffffffffffffffffffffffffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdffdffffffff7fffffdffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffdffffffffff7fffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffff7fdffffffffffffffffffffffffffffffff7ffffffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddffedffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffeff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffeffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffdffffffffffffffffffffff5fffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffff7fffffffffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffeffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdf3ff7fffffffffefdfffffffffffffffffffffffffffffffffffffeffffffffffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffdfffffffffffffff7fffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfeffffffffffffff3ffffffeffffffffffffffdfffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffefbffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffeffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffeffff7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7ffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffff7ffffffffffffffffeeffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffff77fbffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffefffffffffffffffffffdfffffffffeffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffbdffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffffbffffffffeffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbffffffdffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffff7efffefffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffeffff7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffbffffffff7fefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffffffffbffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffff77dffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffbfffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefdff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff7ffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffdfffeffeffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffeffffffffffffffdfbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffff7ffffffffffffffffffff7feffeffffffeffffffffffffffffffffffffffffffffffffdfdfffff7fffffffffffffffffffffffffffffffdfffdffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffff7ffffff7fffffffffffffff7ffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff7ffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffdffffff7ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7ffdffffffffffffffffffffffffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffeffffffffbfffffffffffffffffffffffffffff7ffffeffff7fdfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffdffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffbffffdffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffbffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffefffffffffffffff7ffffffffffffffff7fffffffffffffffffff7fffffffffffffffffffffefffffffffffd7fffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffefffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffbfffffffffffff7fffffffffffffffffffffffdfffdffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffefffffffffffffffbfffffdffffffffffffffffffffffffdffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdfffeffffffffbfffffffffffffdffffffffffffdffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7fffffffefffffffffffffdffffffefffffffbfffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffff7fbffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffffffffbfffffffffffffffffffffffff7fff7fffff7fffffffffffffffffffffdffffffffffffffffffffdffffffffffffffffff7fffbf7fffffffffffffffffffffefffbfffffffffffffffffffffffffffffffdfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffedfffffffffffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbffffffbfffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffdffffffffbffffffffffffffffbffffffffffffdfffffffffffffdfffffffff7fffffffffffeffff7ffffefffffffffff7ffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffefffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffefffffffffffffff7fffffefffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7ffff7fffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffdfffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffff7ffffffffffffff7fffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffeffff7fffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffeffffefffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffff7effffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffefeffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffdfffffffffffffffffffffffffffffffbff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffffdfffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff5ffbffffffffffffffdfffffffffff7fffffffffffffffffffffffffffffffefffffbffb9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff5fffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffefffffffbfffffffffffffffffffffffffffff7ffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffeffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffefffffffff7ffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffddffffffffffffffffffffffffffffff7ffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffbffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffffffffffffffffffffff7fffffffffffffffff7fffffffffffffffffffffffffffffeffeffffffffffffffffffffffffffffffffffffffffeeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffbfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffbfffffffffffffffffffffffffffffffffefffffffeffffffffffffffffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffdbffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbfbfffbfffffffffdffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffefffffffffffffffffffffffffefffeffdffffffdfffffffffffffffffff7ffffffffffffdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffeffffffffffffffffffbffffffffffff7fffffffeffffffffffffeffffffbfffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffdffffffffffdfffffeffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffdffffffffffbfffffffffffffffffeffffffffffffffffffbffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffbfffffffffffffffffffffffffbffffffffffffffeffdffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdddfffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffdfffffffffffffffeffffffffffffdffffffffffffefffffbfffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffff7fffffffffffffffffffffbffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffbeffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbfffffffffffffffffffffffbfffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffeefffffffffffffffffffffffffffffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffafdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffff7fdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffbfffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffbfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffffffffffefffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbfefffffffffff7fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffbffffffffbffffffffff7fffffffffffffff7ffffffffffffffffffffffffffefffffffbfffffffef7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffeffff7fffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffeffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffeffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffeffffffffffffeffbffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffefffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffeffdffffffffffffffffdfffffffeffffffffffffffffffffffffffffffffffffffffffeffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfffffffffdffffffffffffffffffffffffff7ffbffffdfffffff7fffffffffffffffffffffffffffffffffffffffffefffffffffffffffffbffffffffffffffffffffffffffffffffffffcf7ffffffffffffffffffffeffffffffffffffffffffffefffffffbff7ffffffffffffffffffffffffff7fffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffdfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffbdfffffffffffffffffffbfffffffffffffffffffffff7ffbffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbfffffefffffffbfffffffffbffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffefbffffffffffffffffffffcffff7ffffffffeffefffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffbfffffffffffff7fffffffffffdfffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffef7fffbfffbfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffdffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffdffffffffbfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffff7ffeffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff9fffffffffffffefffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffff7ffffff7ffffffffbfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdffffffdffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff6fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffffffffffffffdffffffffffeffe7efffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffebdfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fdfffefffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffdffffffffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffefff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffffffffffffffffff7ff7fffdfffdffdffffffffffdffffffffffffffffffffffdff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffeffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffefdffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffbfffffdfffffffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffefffffbfffff7fffffffff7fffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffff7fffffffffffffffffffbfefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffeffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffefffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdffff7fffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffbffdffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffbfffffffffefffbff7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffefffffffffffffffffffffffffffffffeffffffbffff7ffffffffffffffbfffffffdffffffeffffffdffffff7fffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffeffffffdffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdffbffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffefffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffdffffffdffffefff7fffffffffdfffffffffffffffffbffffbfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7ffffffffffffffff7fdffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffef7ffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffbbfffbffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffdffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffbfffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffefffffffffffffffffffffffffffffbfffffffbfffffbfffdbffffffffdffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffefffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdffffffffffffffffefffffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7fffffffefffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7ffffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffbfffffb7ffffffffffffffffffffffffffff7fffffdffff7ffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffffffbffffffffffffffffffffffffef7fffffffffffbfffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffffeffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbfffffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7fffff7dffffffffedfffffffffffffffffffbffffffffffffffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffeffffffffbffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdff7ffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdffffffffffffffffffbffffffffffffffffffffffffffffffffdbfffffffffffefffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffaffefffffffffbfffffffffffffffffffffbffffffffffffffffffff7fffffffffffffbffffffffffffffffbfffbffffffffffffffffffffffbfffffffffffffffffffffdfffffffffffffeffffffffffffffffefffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffffffffffffffff77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffff7ffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffffffffff7fffbffffebfffffffffffff7fffffffffffffff7fefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfbffffff7fffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffff7ffffffffffffffbffffff7ffffffffffffdff7fffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff7fffefffffffffdf7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffbffffffffffffbffffffffffffffffffffff7ffffff7ffffffdffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffbfffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7fffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffdfffdffffffffffffdffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7fffffffefffff7ffbffffffffffffbffffffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffff7fffffffffffbffffefffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefdfffffffbffffffffffbffffffffffffffffffffff7ffffffffffffffefffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7ffffff7fffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffbfffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7fffffffffeffffffffdf7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffefeffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7fdfffffffffffdffffffffffffffffffffbfbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffeffeffdfffffffffffffffffffdffffffffffffffefffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffdffffffffffffffffffffffffefffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffbdfffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffeffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffbfffff7bfffffffffffffffffffffffffffffdffffffffffdfffffffff7ffbffefffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdeffffffffffffeffffffffffffffffbfffffffefffffffffffffffffffffffffffffdffffffffeffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbff7ffffffffff7ffffffffffffffffffffffffff7fffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbfffffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffbfffffffffffbffffffffffffefffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffff7fffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffeffff7ffffffffffffffffffffffffdfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbffffffffffffffffffffffffffffffddffffffdfffffffffffffffffffffeff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdffffffffffffbffffffffffffffffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffeeffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdffffffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffefffffffffdfffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdfffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffbfffffffffffffeffff7ffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffffffffffeffffffffffffffff7fffffffffffffffdfffffffffffffffffffffffffffffffffffbffbcfffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefeffffffffffcfffffffffbfffffffffffffdffff7fffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffdffbffffffbffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdffbefffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffff7ff7fffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffdfeffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffffff7fffffffeffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1286602752+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1286602752+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 3342 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1286602752+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1286602752+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1286602752 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
