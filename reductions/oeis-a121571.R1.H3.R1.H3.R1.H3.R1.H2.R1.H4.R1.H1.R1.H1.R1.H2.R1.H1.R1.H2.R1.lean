import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x1020008214040615018000000001802008000041a1200880042810000100400000000100080008302110c0400608300088a400320018868040060004004042840002000005400400001108004000020000004800c0000418044022024422222008000161488c80408120090081000a120501012010008211400003385000200100400090008040080123008014012200800048982660004140000140200009140044100111820c000000111100108201002000006000000018000402221980040004600130000098c500108410004361005001000044408000848600000102090050008030090400802001000008000840220085004244100001000520040021000c02020280000100084010000800042000201228840050000002c5100400000000c00009040a4814900002103a80088340500170010000c030000441040a0000424c00001000100000000102010040040002a00140480680320500400020083000800a000000008000100000110440802420004000038000000001408044022018100420200100210028240010200401402002001820001d42000141088002010000000000400000240c00730810010008000000010d000220026230020011010400184000082000001048040091000102400c00050400001002000140000000100208000821820000804000000111200080830001000c68004c510219014000080410000080040008a8881006013000000002000600010000000203101000802000000002c0641014000000404120100002400200800404440002020081004002820640810400050000110041000000032000024010040d08000a00000400040070000040801100400022480080448022094084000000008080001402209480004c1c440010000010c121110101000004004004620800201008880000008120080002008000887000101000411000010100088000002488104004000801000000002200220040000020004010006000000c00000c004002024010848002004102040004008012400022000280900000400031020020001062941200000440000002001200108090080220800a00040804000180804808300410900002000100000210000e000510404200001c0404184444020000a8000a001000000c002480102000000000040034204280001018400815100001004004040304040000001004401100004000210228a080642210a40020201010012c0c11421041802100240a0000c0080044278001c12800010000104400023200320800004008600442040000000a0501c0000041040b8001010020402000110080004040812a2000009024802808000206000001090400000002890042000004901020a00d080400010250a000800800010a0100080440200010c0080000201000280040081000098800000000020908000050000008100002000000041000013000080000010011021101040001010040204001440902588000000300000000004000001c4000200881084000020080108008200050040020010100005a00422018001001c223000002001494001714010482000022100ac4214004000000820491c00000206c02220010000021021801001a002021080004041000080004008002018530000040210081404080001004000000000031400400000004001008088410200880a400400200000046400100800018120040002088924016100421188001200000004150000008009820000080000c0088113081802c020864085200800020410228000000000840080040005440004c042a000102848000001124000000800080124000000008120681004008200000e008210008045c00106041080082030000c20001400210001100000200040300000080a001020a8000200004004e00040040094020a00220800212102002104000a02400310000480000000113009016801811000d81002244020104000060000001000020008000d002006000008400402040a0012400000000040000004008020000010030892014040134008218400000c080800400010100000414290000100000000210000000102204180014002008100002080404026080004000000021041000240100004000040010088004046a2000010080000010000000400803020141044200800110004010080042040002200000b204003000810b0000080000100004480020a050840800d42004020008611009a21011003000144000e02201008800000800040100080020a0800000902001200200000044021000004040a20001a004788250001080c14080f04000100108020000c04001042080004000200002002008206110100200a00600400040809102000009180200000040004400100005300e404420100000000001020000800008022402000100502800014002440128200008200105484080000000012000410440000080088000002018000000002050100080012040014000025001000010100011040000004800080100009102000118c90060c02001020024000008000400404005000000808081400c000028010240100001001200180080208100048009800000000800020202410120020015010000019080881000480210080008108000020040002c00000100300000c8240424000000104006041060000060021000000040000210884800020000004400e00210082802000002000200000410080064805100002004000208010204100144c800008804184200001068c0040002800810010448208080024080211200048010201002804800000000108800402000082020020404110009444040000002824200020000084020e0018c00084800040000040064100308210404310041820001004080010008040813000088d24d060000004804b00400004802840000180008204000000000004c82013004000040040a2889802002100500804000000800000006602020000020804440040000041200019060600101003004000200000309c00620039408000008100019800000400000a24402000204800044004020e01004000200000900430200100014012000020408a22400062aa090000020442800808020000301140a2080120008008410100140020004900480080080041000800001104201210224000100048160060000000c8910a000001011880c020800003840080014300808804004012801081020300309000821044010010010804002008000400000010920080b0002800408000080001800220a618600d400402210030029482240102000200000010080884140001a48080800202020000a400009000000030040024000104c40006240014120480080010010029020000142040000050608811240040080080048000019820004440800122500010410820042c4001000b1002000000098002000000040000c000400a008408002000203000400000092010000000000081608007630001901908880020000340040220100140c6040124220008000002491002090000400a1008060201024c280040104100002000c0300002000801422800000104014301100000040201080204002004810400b8202810288010444000040a240800021001008202000008023002040001001000440104021000401a000000a004060028041000011040040704021004020004980002a0008800000000880848200013300001108004082000101010000000028004004012880018c00000200048180840100000a18004026000440008000402000400000220000040044003108104e00800080102000000000148088a40400020281000500a00800400100400008040a005010800081000002000000200200040c000880000608008840000208881040040000006000400822600000880000000800000000000020000140000400050180040000100000048013020402000a0404012044004004800420100009202800808608300838600020024103200005010223240c8000404c008101000a00010000aa00220001008002400008000002600000482000002000018044011024020100024088a00080628002220081084002440000000200000020000062248614500000a050810300c0000000000010c3406000200000400400000080080000008207a000024882218c0000000300100248090410000000000000641008c8440280881000800202421000a1200a0000202081000200010080000160002200102404110c88412001020000002048014404200004070880024400000100008880440d0040892200090210800031000100020000180022201008014800200018008041004810018200240280400042c20100000449800208009008802200024014020408084018661037024000000002012c81130800000340000000002000400040c0042000100010063900420882104202085800044a0002180028020400020010122040082080014204110080a000020011020e8804000000080060404004208000800002805c00800220008108018000831010046c00200000110400200800000440044100000001405000080040002020002024c08220000000008046000200b0000804000800080204000000040841604104008010030430280800136001102300100420a22c108600000000008024020000000202c0140400020210000000400800020a00000000c440400010080028440020082006b00a15020008220483000001012088110810014001002004804802200151500c102000000210120440004092004018008000064400400202f200900910a049048009890a2000100088100c90040400480100800500600000090824040c220000b0800001000000850041220004000102000010004824c0000410010400801510009cc0042000d000084006451822c3924000b200081088110008800280a0510190204024201401904086002300200030401800100040010004910600a03000800000044050004080004010a04000280000c00008600890000000111042200010100000002c21041848004200040508000c100400010000c01000002004800002000800400481300400300120026c0840080600410220410000080100108200a03a010104102408002623c020400021090a452801401a040c0000040010040824304402000000040a0000000010130008910810000300b800000202400202304640210a30409800000401189332001a0001558a4420000002a522022041002080004400000010a0008000000002800040c000000004040103000406110100000000422041080048102001a8000000109010400980200000280008a440d010910001004890800000010a00a0880102200000820421124004040400100418111900014000200040000228520010208405303210000400240910000000000100008401000200410000991140042100004200480051800000082100100c00040c0004208018000602020d60000040000004006003417840024404003a408c011129020000020040800c00800008000100000004030a121010010004001a48d820010002004000002100b2002001006900e0442402001081041000000000008a000030001940000801000000c80600000000181060c120011013409886000200822012000d004802000010e00110000400053002a800108800180306005080004c0040020400008c0000811000080040100d04002020000c01010010020000c00000594880000080210218200041404c00000800000a00004800000012000200044c044104008d00410601010040000200081012001010123a0a0000044a0000188400002021030c2400c00000020202008102010240000030101020c000103011004202000000405008001000180804180300038000800c01000040004000020980001044000000810002000001120088600000080004142024411400000210000020800008020048070620062000000010046140900000010022000002024312402010000700001900140000100100108040080034803a80908004300041cc00000000001040218200900208008401000000004021120600320130000000205003210104000800000a0040080000404048020001000080000000a0009010002c03c0022210000101110418920001a20810100088000101010210000402005120008000542a002420208501c080000420000c80000000082142104001801000000400114a040002a004080100800e0180040018002000100104a0080020304019040011040004204680208100008020000904148004004000010000c01819800000002144012004021040042808002101000008002108060804001041060000824000440400000000400000118044480110012b28007a00000000380440010040200001000002010c2062480100018400802200884000004100a00000a0083110208102682e11840802402204400014804068410104002000600500402d00200003820005210000104100842008040840164000018030002020c89020801400020304080004901440c84a04002240000008000000110610022040010000b008000e0101160000208008000200000880002a0100008000802609000080888214024401040024241040120800d0001080400106002a018900d002219400408a2002010020000400188009002040180a000200000600320984010240124888004002000001000001041021108182140004000084400c0000000404c880008220c20040380110083440000080000044812041009000600001000401020402200100100d004001104010008040002c0020409008820302001111002000400008040c0086404000a000000840000040000040000100002001200810185020140280104108010400800000600001000009000000000805014081642002040040236001400800041b002840103000000000200080006100004120001000020001000010804002010b1818001800a0060004c0100000114a008094000a004208000000200820400002800082004200c3a008100400000700022400003301100404c02200002018b034000002000000c42821084000c4a1100000102214020018084001a0a0820004848504120000a004090222801008000208100500e0020080100000800000220810050000005846100004038100000400661a000804c040268d800043006081104008003281300024220080700802095080000048412000080140010003000400408000c000040022042100488010202800091404403080100a0040045640086c40540010024810040924012100001430408000800800400004000004410800010050006040100800064c0200180006210102600888200410081040a8004201020014102580300002044000060080080408008000a00c0a00400808060000a0140004080012130800408420000400002002088000310400062040b0021800000820118003004180000420401002094004280000010400a100309200008008800020000048084280d016504000900a0400050400100000109a00012218088c00060052040880200002008200820800401100044103001000100004200010800c0400200094001e08000010a401249108000010000010000080242060000800002200010648201004000502148000010040c280440421110a20016208982402000001000040044050004004204000060a0000080460880120100a0010021041004800040000000000048c1000004040740214000440240003000100a04500000d000844010001180040048a10000008202c10202800544181804110d00000400000040000006104009a10820040010104000020086c41c890c0111881880681000110224042000150040080004012041020001800008810068108008400851000811050480008000000402001100000020040210008400400020a918188020584008200a2000021181000010024280080c2003000012018800810000800044022208405c28482401008800804000400000000030310080000c523002048000000800800000a400060808020001200c0080888220407300c018224000040000040000201003008000001000440044010003008006210207000000402020801000844000082202102800050800400000000018040020012002801102004010d2820004002088808400818081000c002400a020009081000200900200100200102c10004401808001000491101490004200020000000010108220000861129005200004004020000040000004000202001040001284200481602000214010049011000083001b0110400002121002000200a124048280400020a0821094020000000001022001200084008594110000400001082000004000000002000080a202001910100a80a401000022040000a088102a0811000080001004300001898480080004000000a5000005880004200080481ac001000000310228020008803000032601204010006220060c800022841a010800800001000024800088a5006008001020801000a600440890010070184044802000020004a00002000020100a60400200002601008020080500a10402001000126401844008100848720888000003044980000000204120001e000098036188004900000a1300405204100080010622010010000800482008024810a10360900202040001382000420401021000080002288040148400011008950400010001420e40002021000198002018028210a08c00200000800c14450000400001000800000c0400000240000008124000002800400900000000080000248008048422800400c4200018004c00000101000081420096408800440201904808000020118d03000120010000808080200b0000a04242010310200c0c0200c2040118008010001010820800061140004004788918400020104009880084400700800441004000000408001094200020501002310200408100200130000020020006100006001100018410000160185088604000400001320000008008044040202802080c0040210100002200103000008240c00000044004010040a8418030040811000900040002110004408200040000248a00204300020040080820004200100180420080028000184021200570400c8a44100440104000c010080a0042000080000004200a1000000b04400b688126208550400000001a01110010000c20420000900081000004a004000000048020c18001000280009040211020000080020000004000000034010100800010000012010d00000000aa080408005001a0106093001004000000040085041010000119900000000c010026000003440003104000430420800011210184000088010040000001022601a0400000412802000100400100000002601000001060804020400040c2045120118810010002081100000080089100c0404000000800102000080901a800210058010a40022480000c08050801c0000000400000c000000080020420080004000001005022c00000001040020204000016043010000080080000200c0042408012009000800040020020080000800000048204002001000480e026880200000a0040040828004a00015010c00010100020250010a10100100004803000010400000206000088eb848000100001609101800c0204056020621000d100400404050000020340a8200802250208010500000804022000000180042000000200600a009130000000005104420100004000280000000800000805600108000001000048020401000000224002000088080000000304604818064000401002108014008a074100100008021a0000130c069024a48100000040900000102012a012028108000040008101008000100000011000000680040000820288a0000000000080800000c002000001001050401900140082100100000040842001048040400208110028241061120800d100800d808001400128181208008055080804040000a08020041401a20008000014002099004001c0481904480096001200001004c0028081000450020802004002000100080820440004004003008000000600c80000400000080040020288080004000c00a00281800801020800440004800620020010011000800880800400d005102409208c010040208200400c0880000206640800000900080000200800c08008402050440000000a00004090400000000009041102000500040012401024c000004800400902020100000a00200000841004400a00048d80500400901980018026820000110000920200906720000001000801c00018000088201010010480000a400011c008010c0201490000200821108000080300100080000410068000000240012000000a004110380001e22102000000027008220158c806000010000042001000000008002000000b8080004022001410441c0200004408c30c03900080006e0000000080400020088508c000002002c0c006010300800a000080248c0400401022002000006000004a0000044c11380e0040000048000040000804400000002010200a01a044881020080a000880400000d8220000040020280000401804880000080111010201020804c42000000408c00000c00034c1006a000401100000020403000808000008200004000048800006041900422400400d00440040400010010000000044000201008100081200a000180080025000011c0000020441c084004080a00040c0404110400008446001000100c000041d002800000002004894408060000000080100428011400c00c000a050810214823c4382226100008430040050880008000102208328408840402200100018c0010040824800a6001094000400013000920000200a02100082000000018c080004401010000082022b010800002601413240c02001010c0002400102404810022005001820448000800014400002802080a00012201001000040802048402004004034800008000990080000048248a580140040880000100800000008010000000000221092045000001001200000801041046200181210100806000021120008004001804000010008822080400010000e00004d114408180900844001001002440200c0800aa00022400040002a08000150148020020024000048000094400000060a01000800b000110080800c000400400020c000110b1400081008202001000001802600a2054006010101040102100000104420080001801000262102432a00000041488440180060018800000010b2218088c001400000000621411200184105806100c10844592801801880803108180208b0020804e5388cc400200000520c0000000104420240c0a4401800041010808910492240a50040880241001900001008083710900400000005000008600000000200200822000000340000000c29210000214000000200008002000080000144810000a3200a60004880041118008c010200051011200a40298010004000010010c00103000904011080502019240084080400082200080400212010400020803001100000210000204942040200884402420000001001080340200104012000021810020184012a00016000e000001a4904040402108400000010a2101900c040120000500901041800089008011428080a0000000008408000b018830004810523000000802406209188840402000882c40108221410c0803040000300191206420008a00020880040804018262210018084042104000000200f802018400c222011400028042a0020120401062082044404040400000880400200400804008040030080a00000060448b0042420200000000106000000100000010028080400854010090528820060840000900008b000080040801249000000004000124000346000040300100429080114040009064000020000000022000000424001019000000028a08000600420014800802421000118004018002402000140020000000000401010080080000000488004240208001004043040110008000062800010c20000000000304000820000010081040013009000000801601820002280000824092000012000c60226500a00b001000200608300c000000240010808280122180300004000110884482008012402080141030c81480001005010010808204000000381040580000880000034858408000e1278000104c002020022004014400000608040400801900cc05030001009401408140810020400020a9000080400404061440200001204000004400020866062085001392048840a44810001822400020404200c0000010140800040000200000a003002808080021324081c002104001010445002009000000434408100190100021400884c60000041410008c60000200080000290200800902008084004084900a501021000400408020901520013000110010a41000d00040004600020000000a20800001000082131131040000502040840000000028000001840000018014000000600010010300001180050400010408208c0302100114000020c1100001a06004b00160404028040500008800003000001140040121010424022900814140013004d000c020047008000106003c300400044000007088800801400000118294240000400000024204002000000040000109910000180809006014a2200090080c300000020418006110101800404111000000000800e20012085020502000410000c01040040480158604090280a000204002040440011004c0040010040801428106500011e0800080e000088b2008200081810080d04c0100009a004100020084000100201800008d0048090618200101821000b024211101000404002a048000080228008020000000c0282001808c007400000c00a00700804200242000000001002003002000000010008040088000140000058016242000058a00008a0000000004008200040202200104010e00009801004810009004800049403c4000200100860822102840002002280200c000820100104402040000024080624030281088000000100010d400100100204094604010890032141000130080020200001a80000001120890000000000081000000006080a4400864101008142812400c000000004d00001100004080990084049000c1388000908000020c080428000000c000040a0000000018000410401900444000400084000000003000808004610608200000040050800c00000200080880402202050400104408000100000003020000181000001100280c20600820088006010404008000224200b240000010000001808080000600a10000000000402044881009120000101480004099004c00000a10002092000080300b0841423081010000200021a04a0000100005040b0040300090000425030400404044302400000cc0200040828080048022008080c22202409100201000090102010c20007049800504182300100cc0870c0184084000510150d1a800306020082280006000080000804000040000b080c00002c8c20449100508050281200c4111401042400000c0002200c1001c020100602002004d068000098288102c0061000800100082000008800000c1014280424020440040000082a001080050000504300000480200280a0820c210080000c25800040a80180020400a0000000088210100420000002980080028104000000200602600a00a00001001000008600100000004020804000000084400040280001002000450004a20488800000042400800008000000002001100880800100220000000060000200040012010900400001008444c042000c000000000002000808000008040080000018404008000420460800082050040000188418005081208001102200001000090431024083144000112401004000804105280020200010000018c20050280040000020100a208020000b80480840440080800008d0000040800500200900038cc400400014000800050a20010842000004100000800001740902500084008181004000020193408102c01000828020141811148100000302009900400003000100882202000480800001808001001c00908009200904621001a800800012000008044002020019042800230110400dc06884000100200000000186004048404100008002040802080806028330a082044000028400cd80c00872020412000000008000000a0280101048000008010000802009109200800004020000010062004000044000000220100900083200000004f00800805004000448d008048024800004821c048402201810c402210c00c104800e0015184080600a08210000001000200110000300a0000004803414204c000220000182901448000021324c0802000080001b0445862200090c802001082008000002200000080000001280014020202018042102000100280202000100400840000022001000000812000010802401114028018c04020022020048b20001208c1800014016100100040108100440000062000c8080000020892580504020808400028822089004008200400001080a240200000a000e25000800240242028080401400600000805084401100680a200040041128411020110281180604031014a30f45423000100080280084000008800c1001000220000020306000000060100049803004151100020008028001c8088080700030810d182600820a82404008000000024802000201410008080943450244000800040000130000000b010024090000010000a1a580888848000008810268036c08a0460402600910082000005180012804019210200050590321408008012800210428000842200800002488000000000500100100182044680201000880090100480014002000085200404000400208800290021880800408004000004080004200060000680120100000041000420900480006088a00705220a409000820060024420014200002009204428001000a08004000120220204814800c01844c82000501800000640105000000004002012808c00610403100080002200010c080200200000000040104001400400a0080100800000400000d000450820010805002000001010890040801412081245003049020204000100e6004100610000a000340c1244020000120000002024040007282200090831010800500100100101110018500010006ca21c000210c09000a0400000006000002800000202200081501a2044c0000000020000001100206000410a080900800100050082408113204200180720011904841046a800001240208202800450041000040202000000804020410060100800900000092008000c000100001001901002000000600445001040004000812040a0484400000000069110800002081022400000020000000a420100400400000000803301027410004210200200010085c42080000000000420000005406101804002000052002000008066401812109400600400080000440008004048000020000885000250100808404001000091006a003c42000402204000001000004001208810180408443c0400000a0900000500000004000000400410001108000812801304410120010060000040a922101200180908411200000001804004020080220118404400800a0240c080030000090e0004200200000204028240188010000000010600830800020000000081202050000001022000004006108609a0088041002100710824250400040400008004120400000810000000000001a018006400302700300200000000500800220008080300050022201800000a203208004402020210840280062202040000e00200001140100240101000000020880810908a02802080800c402002780200820000000030080042000008004000241840000000410308008040000024801100100010144400c2032110828000080001129016060000006194200000002018040000210e101040420401c080824300010011400981388210000010440000040002040000c00020480c0020202080042001000009100540000018080800009001400822000505600840600a60a100000000060000840000004000000404610400003ca004c0408900090012088200c100610000000008080000020334004200400a208802001000800180000300088f0000812088820290000800008084148002101000088009001880080002000000000420020802000040200200028028200070104000648000012209204e01011000002000501510050020020040008c000003c00080000810638100400060241000008084206400801020000004006004422010100001022080000100900011000200c000001309900880060003a8001000001000a2420010022800000082010000010880040880100080002100010c480038020c0180808a0410202040800ce10102040000010020200232010020000810032084189c011800010000004040000018028408000000880140088090006200421200410040881240021008400260810242800000101004084010080200010089000000002609a400008081301020030000082294400000200000200050102c0000004010134004810112020000000122021040840001c00090020038220110040000082000280038610220000014004010404a0040012200a000802080108084408009114018008800e004000200c00408022440c104400208001540208480030000000c800100808011042100800106810000000840001004000000102000010400029c000006010442105018000014030220080040050004018112400800040000000520080100c4c2120100a20480066200801001000100420100401800181010200004004558100008012240000000086880540880000002120200008120600800802020000092280004008043a08a049000089580003100780314020020031021009010000000304841000040c000400802080000080622200d98800466600400010000008400020d802a01001000244000000101008800200001400808010108080800040000018002000002004002c0001040000184844490b10801800080208000204000300810040000001915400005082120900400200200080000008240010201c0200120100000050023c0190c0080001080004810200040008800040200090004220200000201608010100000600024000020000000100050204800002000820501141000098400004c01008c00807800100600100000001020800000010018004ac8400020000a0010400000002802000a000000c400030881004102700410100800044191089082010012200028020a230809041000a0020002480202040090088040080301004c0008100100083844141000000800102004000210828800088840886203400000c2065080000188606010a0092008a00204001005c645201000005824000004944400150001824000004080010400408102aa01000040200800a0010404024838004100000000080200000000190404201320000000a040a10000004660082068100a0000021400a8c0000c0008a20440400050000002c00580000001020404000400000440240000000000001000808429102300f00a80000280204810010050008120400000408900080002011000010065800042000044c102494280002002010900000048000000000848002050308001100100100005000c40200080288006004100250092011010000100000002002004120818844004c00a0834008902008b00044004009040040100a422400008000020000600c41800001001c81060280110308200c400640898009020208314040122020000008c040110401100401000108120c0002000920000000010b008000e002802010005000a21a012000844000809804080040108941000002106080a0010040022100100008000000c00410006084180080000000200200040519000c02004800224904200852000b5200800001008a028001040084022100002058240420000090c920000200010018001000021087800412034604000001210020000000a02120108008804000010086080000366a1024922690102180090420020c0011004000b0000048902402000101001411122030063100004000002a020010090800004812000002a620100280004001020000408440045482000a184008800000808c11400100004002440500400410040003090500084130000080a00120800020280000000300101000020000020802020280000002044907010090600b0440030000002408006040040000080000800082000004200c4010218204081220800080071044100082000000c00210800003200000000620000010000a0002800360420080004204108048980419100000800008202408406410a0008804800304000014001000810208000000000208d30000110c100008000012100214094000c00400000003010200820808620601440000004001004000640800641204040102000070c800404004291800400020200408008000000020d014000400e00108608002000000202000009000a0600200108008120806040804800100409001040000401090088004040b00625800090200a020440030a019000800002881d1b9409501088100a0102209010100020402880000000200b082481000c080a029000808200680020c12260080045000024000000404940004044000840484004080000084000082c000000000208800402408001021431008000488c9402010004901204c0020002007002010481600040020000090080004028001000002000001a0000000214805400000021d0000008014010110020000000a00c01a00210021000280008000040008881002411000100a08120000041024200008204010201408060020080490204014004000000104005000000100c00005200280006844012500000020c00010c005400c0010310010c0421100080000840210020800020204008040600401000500020270040000040480ac0120000004000120020206402810000280112003000202502210001100100000000814801420021010c00802002000148489080c48004080241100001110210000240800088d445801088000a0000051800c840310000000040100409000018420182008080000002608400002890201100080262000200043200402208000004480800800580c9000004040820024010000180000240100100084000188045022000000100e01419000000c38048340000000220c0200020000804020008800000000450000c50024020020041a430000000000301002004000340500000104241780301000003000002008800000400010410e02866400001000000000009010252091000100300500004110025020404a1200000040000000040000000008002009a010008000480802a000101002022a8000002c4000110101848400002000008044000000000000008000048248080010200000006020000042000980480c09820220010009000024500010000a00080111900030030020800000004002006788004a1800410000101a0000800080025080080000004000200000801602048200040c00000840440080000028000000c012000000001843000100000000028230cc002003044b00000000007088439000000100008000806000010140100004100985011020000002120108689000c4181102000200010211c49001c1100049400090100000000000000400038401020002014002000002300000008040002100000084201000a40000100000080104008200300448844006000080218e001004000209000100010400044084228c80004884080008000001a0050060005208140108004400110c008620050420001340502600000c00010404400081080800000001a00404001402020002202132000804000c120490000003400000440800600090050004001120018a001100000080070000a400480043000a0200000262422021001816402008182000a000488108008802000002000000000103010203100200200100100440000404040000000001005880401a4000010006000009000440000000004080000000020041060211008000000a022010c00000230010428080040004000a912000010004050000102040040a20000000082040080a040c01840000050000002110140210040880000900800080200040430010c210220810008004040128800100490001a0084208229d40641e022008091840d04001500000c800c80223000090800880002000000011008002020d060000000003004300008a1004103101008000480200027a2248210041042a200000001008c320100043081020000000000008260a00000001020080010008c00610c11080000060308380009040200004844826080000000422060000810008000200800004024400021020cc6110000080904000001010100900012004401800000021800042400600431020000005909002005310300020804001022002000000000200300090300004242010241018418000028c040002404000000000200000000022400000204120005004010402080004102040180100000200d2002100000220000800480024000080004a00408000c000900030a81200032100080020800024818000001044000004100400800000001000004101000404010801021080000090204088480000060002c0010040100000010008112011000c0000110010000020210088003005020200000000002e90018050000046202010a04000408c0008021200001000805040081a000006023010a070100482045820008100241080040200010e002000041008028040400002601022c0040804401004a0800000488202000002000000308000100844880480002108010088002009080000000005001000a008101ca009045100000c28008012a0080008400008010001022680104000000d28220001000121044400040080400000080010000800000050000000403000014100008000002600100001810820002018020001a00802400080846000000004084010000000010080281020442202000040085020001088022302002b001000003089003a86083200203000110000010880600000012b1820000002800014008000084080e00100000201002000918008880091004043000884040408020c2100800006001000480040202000000000110021148004204004000d811a00300a0882006024006000001900000010002e04820084000200031000000262202800090480100004b0000002001940800406401000125400020200838040800000180210100200031102834200010001006000600841001400001940000000400934084005000028608800300700380000840006100000060020000040900082360000040010060c9100800001491000018000000020416040480008010c08000040047008020a20420085001882015911804010088200020820002800008000402c25d01000081000500001080200008000004000000a82030090a0040000000024310000c18100050180080280002605101800000805200180800600171010801080003108044c00010900000040000106000c14200000108680c4000000080422202012000006244a0008000100002012600001820001128448102000010001200400000800400403000008000303201b2080009180041400804058102010208009420420020082040400290800400620010040080004210028085000c10422004000409201080010240670180c0080200b200402020240024800045000104801200904620000080100000400120240040031000000000001200a3c280000030080080000010410000c200210002008022028800104008181520001421000b4000000800848000840008402008000000040000001004000400101980058200810088000004412201000000e101308000090000005004802401822001820084020004284420240000040840000010008000000a002010040800e00cd040510002011020081000402208191980010415010848060042104468022801001000484020224500212001880000004108444200c00c400420500c04a00000020102000809899040800c4e100040180a02408320100400000025020000a008000002088000800021080440c0000000840101105086419180039004000040d0040018100c280011006020028b10000080204100212000000000084000a005100100c000080000012068c1840028002010204000060012048c0000018090000040000008000000040300e0000164001000608c600800209000002083000004000120819085200000002008110000c0002090141000200410480900401004000a3131002001006022004301800000024a902000014000000000020010600e000401c0040b1400800010002248105008008200010c899101000040800202000014500400801000200040600000010400240000004881040001012000040800244882021018108800201200c0120088102c10808010800003084004240410538032410100001000000004000001809000830c0002005008841c00002990410102220422800000420000008120400040010000000002180005024030c20800004083000000000800120008020000222000008405010001002082080200400002004020100004000000000000100004002c000000401142888081000021010008820401010780218401000008410040022280002000004004a804002800801901002808344000000040090115800422041020000000400020008e000000000820080020000340000120800a008124421805c01002004001000000841030000200100040402448000002840080142018020010100800526090000802600450100b004c00220000048000004100009021240c0100012020000024000048c0444000008000000017a0009484c200405060c101000121000c620003200802000008040030080000020c000010000000002440088021680004f302000032800c004660082000200000124000700808028a12880115081000000200000020004044000100008200200216080000040700000540800044042001104200100001008013880010060808200400400000440800002004008008201800008200001104008026000208800300060008021008002000a54089a062a0005580486a10004080008666080002004045000201800004000041090008100230802004100803a0380898069112000008001202201000c0000080000005000800100100000090100840010005000010008004000000020022e402010000280204001040003000090010001002402a00080a00050000201000400010314002206243001a02008220004022000028408800040424041021080200620200a890201920028800040004184000008004810020c00010001640980002004000851004080441000028c0006020000a580204802000250100890000800980180454000130080430482349000401208a00c00040b1000800002830201822240440208104044820820440848124402000080004011010130000010003210000020c224008000c00020001000400200020040464002010080010100800230022440401001090054004080002801000001040400100d3820040004010c0120911860060082012200400020049100200400080a0001022482080180000041008400020000000108008940000600000002000800000000200213c3204080006a780194800280420098000400010000b2400400200100062c24618089004010010004480004f002260b040280022400300820280104082000001330018080000600800080b85400900000804c120304080001820b0040002880440080040c4a48030010000000102100008000002000001028804201000a0b8000002028a028801c9080190088202a0a050000054081010100000108060011408a0083000000000000420080140000800001221c001000115c4882200080008088444000001808820080104100c401002101040004020000081104024000280000003880001114202400040040082000022008100100851000040000004810004008060020000004000080004802100400000288402000188009128500000000106002188080320098020028100004000000009800400040000810069000020021c850104000000208001e82000000498280004000003020800080898024002000004091030080200888008018024000870008000088008242200018008a02008007005000011028000004042004180008216200001801182081001c04444200020000094104008000002202c018018018602401003012300000140020020003400052000400000040e004107500200a100101a0080010002004001000000040400608730288040001080040102000244880840430240c000060801109042440100186022008840c090210030040814088284002020201280e0213000048cc8c441423000002408003002000c402a422921001c0440000048820081102089800000200400000500400020002230604120804040448001080300180642030880042009080000110013f01241105183400048300010004a420800000040000400004516000408a04008109081102000000122008484600007000002400302810000c111042181080000004030001440001830400a408860681000800802208a0009302002200010404200000220048818404006004000001200419040080240001010208a24510407848000001640804000080091000080000040420300e4080000000018064a041090008060004000804a0c0120080080044000000000000020030200008000018209a4100248114110004440a8a811008002201002209210a00000002052409020001804d4310220002084a6000000088020008000010004000000001800001200a00809024000102202004400200421400820020210404192c0400100008004b90000080c022602011000800e00001028000400108050804802050200c00482a6000088002240410b08c828040902840002090400308000100840000000001000800080800094e0004288000188200411818e004010000080c800022801008560000210a0885006090000410c2e4a000408000080020008a200c20555400a00099081220808b28050200008302000021008020c006000408ca000148204100228c41402080405000080008028018426200000001000e200200020020200101c004822e000010808440a00001880c00109260818058600282000400004012049010460040101800840028112029008000000ac008080040223000a04000010c0020ac002410004891024480000112004094000212080802400020888280000040101060074803100000801004011041100040000180104020d580048008001001040481108003200002a0044014080208c080000003000002481900a4108002250420000008004241080e002000602100000600208084000000140c082006408008820000c001800000010004c01000980c50011360002049000000011428200801001801000582010040018240022101000002001480500880e4000200045004a1084000020024800208004800001001c805424200101100810068a0002040a12000200480100612240100420a00008020000002041200080000400700800020000024599618c2c02080140c58104010048a00004410041800c0400810008431000608220708000050000a2008804402a000c00a0024500010100004214008801001002001080800024160021854800012800084002803400032a0840008022404844042000080300211300800501021125b8300010060912a0408800c100008020020402009880000000001002810000100005611040000211c1040840000180108c0000410504000108000619800e6400c440100400410460d0080004020480001000420126002000218814004842a0060200008810800063090104002200000800c5040184002280220400200040040580480100042c000124100002248000400000a0440000890150401000000008202c00011200104041080400020060002003004084200400200a100860409008c2108b280000388306020083241022009104100c4850400810400006404000810000201400184000004202010000000900040000088660080810411020803000000004d0028080040800300518044206e100010a0002c5000000502800021000640802213012080008004000018900410000105401003180080000040040800001004200504000000401210200020090204000040001200c10000000088300104100010000010000b40000018000010c404002688000941000440002c5820020340000112200520000450a01004001009008000100000000042003008060022020098000ad04000901008900240102000204040000ab84410c0100101804014401280508c2000114408a010008000a000420000200003801040480210293a0000103000040009002c804004c002002021c0003028370150000104210048008802200015000802020000004c8004a2000014600210080220248822800080080900d110200912000020000010050000080028209800810000100080040084018000020403809400a22001420100220240100c1054480000003441c400c010001a01002480005106180400008020001000000000c0940041302200002001030400048810501000004000080420028840000003008004404020008a00010024040488110000810048a00051003400141084682000020040820801050006000018a1008048000082800000820000424804080034201018000202112818880022000100001430000802004205004210010000e1020208804000100010060840801000288004000000a008000000040088004400208001002000004002881044110400800810009602104051104004112042220e2040000081000220481240040101a80200090408002000000001000040100608840541000020302000000001b00c2000400124058026002000048303400000000009aa00000120800170010200000008020510044040200002040002500084018034041402004000a00090008040c6080100000002000211020200b00042288088040c84020400014d4014a100008010441000001340104127010200c005808000040801881301008480441260008048004842c4360812044001800008280121200020c420260014042140000502200080842020078e0244400004100c24102140086008000018001000000043020901100c08205408440016002410188002c000094040a00a0205802080020004400000002010a00d00300000b20800048822100100244180001900000000000300002000000020908040000a020888000000002a0004480089020001880002404051020200400180080544000020000144012384280100002240202060000066102200030802040010828800020241150458042000002800808082808c008900004440a002020200002005100000002088008000200418800001000a812000a0000015400024001000000000400142841a500a0000002080002008020000180446080301100400240101083c08049912408044000000400828848400029010000c022100100080050900008200000000110010c124200901a01802042301098004208000011240800a248008080c00003022a0820240900010100040a220100000820021a00440000000620008000232401c15005004200100c0000050002008020000401030020028020100034090020000028410000400008800042000460030441000200024000802b05000800100000020b000000100001008001000841803008005100001920c4020028401608404c020402010000102401c240184000001d0081028000002010004283000940c800000181822484032a80022088405801000409000181125504001600040081040000000010294062800101008000081200000001810020084c08402000000088800e02000000010101700001008002650200000002040c0081000800802a04204040020c01100680004a0310030881800440082004284000010108004000000480d0a0000002c0248020064402080004000503800816141060209020008220801800100002288004102000920440380048064806001440000c0102008a801e001200000000050000c080a001000100480221a20202480000102094000080a0041180188000090820001000401005808a00430108c13040000480022004020095104c8280202120088c014806040020004402080000000880c2400100006009600080e80a0000042000080820c002041008880912241840020000008904040b020040e18081004002000080b4080043080004010008091008081000002104200080000020220042000012244012280202001400000e4009803040020002300800008000116050000da00404100044100083100c00800e8041408008680000040840080008001080a010004310001001052304200004200204080a0080020280090000248000a089040813200021000404248284804220800000001812080002010044810000840440828250180040800000020803080200380006e080001e040000000001410802800c0008025080a0000120094014000127421080102020100200682005800008042004880002028401e00000080d0004011000800003190200008010001020501080200014050048800800000b800000014400b201402000008300400299211082080c00002000234c038100080a0ca25801001040000446041480600004802097200082002008e009004010400828c800010000000400080000208048240010000802804409008904040000d2008000000044700000a0004307004009040203840104040200310000c000300430c204000000004010880200209008808824823010080000148104888454028000080004802400006000a222610000400ac2403020092020200000100001042402600000002420200002000025a044020004000000100008800404620004000008200100c4900000002200600000040188a060440440090048048209080441014051a2008000200080601804044620ec0304585010002c00080074016018010002000201810140080200200000004082000000226000228080420c00051011480000000240204100800201100000000500820008002401e08100004402481104840083042000002020800810038000880883000140010000000800402000010800882600b100088a00600100400c0000000008000c008010000204000001001000004d404200020600000029002806006014c0480283208022104018900802cb0020002003018000c006510000000000481000180000000260000401a020215228a018c68002010019024084150122404001000041005042200098184000604020882c08044910004240020012a0900000040240010008000101001201000e000030850020504001000040000304101008001041200008044402301090020c003a008b08006282013220cc22010a40cc1035060600000400060004408000015002209c10080090020a030406231000386088068000000c40000000100114108a003008182430100000012089040404000280820ac80210002804c00000800000021108210000040018400828208000000935a006151c0080000004c00004000000802000004240000104101006908400000084102528402a0026200209000045410210c010080006880104000a0260064009c0c094200040a202120200200511002041004180c0800922401002008b0020106041904080102900100010000c00050a8000a881044024010200840000280800400401420000800000884018b00d100008402201800cc0801140010a844020380000000040046204c00124000006000c00080020038a0100040422944000441040003001000000400200001010000200c0004040000084000010000820000522024422480a044010004400050828000004a0700b4801048048202000040100400810180004000022840008800c2be0822c18020010048041204020008000200840140810091454000c20010000410000800442005240000158040240030044000808208200a6004102a82102880422413600050000080020000014100801000800200280030000000021800400208020158000020a082018805020045091400000648190138000020023080044000a08120000c01028a006040402001100810004004a090000000483008000049000210000010c1002100100604000105214b4080004600014041801490a000000082020005204d000403000300c000002000800042010004102000214004113248804011190006200200020001c03010028100004020001010002c0100080000001840082080000504224111848010000090485004000410480a006340220220020c0008130d200208060b00010440000000118100c102020a8044040008100208111000001040180400000580000e80000450008041008100200000901000d01001004800000014012020401224404000000000138000210000000808102000300280028480400410004020208010000a0400012000040004004809404804022001004004000000d0080104002200860804043000208242068010002804c0648224010010009003480000000000250200019000006880430060031209001008000001085300340528052c1080000800000e120420208301810c000001000000400000a08012640c00400800008041101309601b08102108184204023008001000c0041108100010100010000401080814141000000200049840000040090200102080000001002000200000202c80c4070002c8021000815000234001b8000a8400010011301140020a0400801c005008800804060c0200412000c24000000804002082000000d00000a521c009044664000a30080000100004010040020080081000800080010481240040000449000502000a00400402020a00840000000000418020030029089806843000108480160000850008308011012006000c10003a08900ce8000000000443050002808880400100000012020120080a440100a4211440000400a02004d00020154000051020021513008008000080060040400180000000300010021200c000820400800003201040004f02030020800001000002002004204000000210480400201a0c0c201903001000c503008200b0e0804000000010002281100108000014020418004030420681040100420a240000022a00205020084042000000044002080000000a080401000900000420200000044000002020098000211000830500026a8001300204010020040402104632080048068330c120008202101090100001000000a000200400000020104002000b440800000280008100001001046800802002200000000434850100081204012000005000600400108080001220010282400410010069022400000980840200a2004a08002501000002048200102200000000802500200000e004004004004401000a300120204801c000e001028000808c0003000010090828019040804000802000461040602200002082a20480012050c04a402088000895021044802004210200000000240801108008412900205c0080c04004391404807811200880000249000100000810c22080000008403880300800e91b34004000604400400002000402301004080008090201100082000181004000200209600803443220a8000104800411881200008280118004074820002818800814200030c008023000080c10281008000180200120014908800043040180600300100212080802c610000420002c2000048000002140111480004020101008804000a00488401000000080044008000002208508000003404d42100004080004200420012800002002101040802000a00020000800014109002812820010824000040b81100280804120001001002802001120418400290000020004082048008600800420a1010120009201888400084040080500640010014008004004009280810808000100410e46048080018008610010040082218800004002008a220800a080100850c208402008079000080060004208000008802200100448140400102800505229004082461000204008200612000940000280060304208024000000904000411240016402200061040c802029010800182000000028045c030800101800804002310180c000000104100000801060a83010002240506024010000100c0000022406008001000208400100000000040042c000000000000001000100c0201000080102904c0201400a00000804000202190000000000120000a100800090088000c010000048000cc43001000040000200c04910221220088021040802014000508400001a4188234010000488c289021081100c0000200110042880000000009012c003000508004a000410004800202802000502401000000202000000090000e08200420020000600000080008400010018000818800e5020010000018000044004200124500040010000881004022008011008020200000400000200020000c0028041000a5408826010000200421408010000048200004000008021411015020800203810a0030403000000904300100001000020010000228c8000001001850800000226000800000000013004005050300d0410002100100104040810401210981020280008001404008005804080021448008a08042050082082000082008009004000080806800200102008030044021c100028044d0008200460842024814000040080100000126710021580a482009c00801108240a30000441048001000282c80200041c00050201000083208004900031601820822000a80b0000142091044020000119304080480020140000010000009800808440001200004018814800870040000044000002b24608000310660804000888020000014004420c694021d040020052802000806008408001820400020c10000608004100040000a41000000021181504080004204001019008000801200284820000022c00010800020118020418000003100040010100400800008920401000000408010140c98060121000002a00024108000006a00000100000602000000640004093018104000260000094a000202201000c1100003001028c64c030080141a00400000008000000048014840020080008040001800a6081008002000061004002500500000810402000080080006001003008820688004c0048004506c091080020024002241a8020800126009009002208000018006001a00200080018020080202002200000080017c25000000220412008020a400024432001120022009011024409054240040880012000640000001000500444c00008100100ec20200000b4002000040080420101041884040000214200800000004000980024500022399010480000000000451c0400200090050007028008082000008000000010188200000000012048008024082008104004855000034081004018080000020002000001208202204a00424400005100080040101200880022400c010000045001001d080100040004224d020000000101500002020080440004000400404020410020100012105110400420040373802008002002c00000c004083300000040002000000200400014000c280000030010844880000200581004000040020000000008800010000202100800428800320088408120802002080906602008000cc98816050808040200180000041000008008000014e6210400609080421d11000000001000408800000100010000000126208c00c0000374010080a3402021100008480008800040002012888304100400240001000040128288004006020002804c08080000024000008030080000405a0000e010008a00001100144042080100088050832e0100020004310038008040813000001001023104440400020200030004610800806000300242001200501000018809000010100023004800000008c808008413000000951000000018460801000008080102000100088d20401e408000440020200180202024010200000404000200000040000001012421040020000009800009200080800080044000404001002c70008001412b002400200045100001420000030000c8004080a008008806c025000000000400100040485640000000001050003040c02a0010020001200000000011064828801002a8030004038ce18408000054083208802000110400800a0212000000000b040000000812a2000800200408003000006440000088008e2500082001200822200c1408080006007015010000800040b0000000012092001000c80240804020401018a80040002400000a08080000520305114040000450024000000141280842010000e200200010000a024c308000008008992411000242100180094000200000200000000010504601c0040104011000002002c0064100090000022011000020000200104010420380080838001192000000820000408000080202080080c800410000038402c0004200020400400010010090200102880004200000c488000010102010a000000401480000140c80000101000002204001000c004000004418010a0200084110200800000080d420000004000102881110110000430020ca00240000020058000008a0a0538090820200000005000000000400c0168080002102428441050804c0008000000004410020004100000040000010004440004200000000200200000a211008118c000c008100008004680091100008080004248010840240400104054400010605010000124399000001800040020000060040800084104020610000040002800c00194104c034089104000c1061a00000006000b001408200088002008022882040a4200200000000000000602008841801001220090804202000050040840004904900000501001420040020000090042019a000701680020001044000004000300048044020b40800020502a242003042000800000800400cc200094044803a000010040020020200100520000100100498001040000280000401212008400040040080000204800402000d0120e0021800002000318f004100002640020000000000104000648000000000000400000104094360254010440233120080a841430900200008800113000804800280289128880040004010140000010208011c01000e40100080030087010000120000240000c00900600080a0c000890400001104000208808040c0000502c00800400000400080280000401510065000801000000000081000800400000008000424009188100000c0100229000020008000a0482000020410005004804048080300140009200a00400000000408220810008800002000281104480224000028000801020001a0400000011040000000004100200020811103002000201a00000c0001020100000400400090101004002910020034020100000800180000300a04808000721002001089000004a002000000000210c194002200800000040100041c2000124300010500460140000088044402018080010181400008404000201000004000000040821080c4308818008020020000003506000201808802802810800230048803120800c002033110a0022400802230210000000808004000010020002c09000051084012214000418009c000400000088010187100080504004120008000044104002304000000000001802800140468018004020001002080000a0a80040200243010408824a20240100080c98040b00000528200431400201000001480180200200400040090040241041002202032a000112400201004958680304118800c2001100200000480c2000101040228208a00600400040004080800914114000402010008080260088101000048000008084000102108002002001081220218018048074010081000002a011885100000000028800009014022041065100240008604502200820080022000000c08800008800044122083b00100000400040100508092040001000411450600004290208410000020000444cc0000020000418410380b4020080818000200401000410842400080000040c1805590200041000088040020004400482000201c600408122120001100000000c40300000002022801001000101004200000002042883100000005010208120000100200100e0460000008000040600080400220000080410000102508000490020000840c404621000a8810028012001881024001000d104400000408002000220881080000420110208000001000001c0708020040011004400482000000000c418008020440420080024488208000090008004801481002000304020012048a2211080004c024000021000104000000090020a0023080000400000100100c000500000080070080080008401008518000000102000040000200000c311102008040000000029800000002050400a0000100084004001001800800200011000000208012a01208000004c00d00400044400080040000006000201000102000000404800208210001440830000040202425000000004020000900040106000102000200081000900200180001a080000004121908c010240021008000000020000020020200000640800020020250200000020045000021001000088c004000208400004460300000000340002409000830001c01000800004000088618020002200044c200120000000902002900405000240004108800840060287004202601100880c000008a000100804c1802010340000228010288414293802100000400200600040010150880004100000101080844200032001080400000800410200201800040a0000002040002024000200080802505029000000c0000101000002000200080a1000022201104350000000010808000801040800000000348a0008044008000004a00600201300000020c0020a040c000500000400023006200015020000000c400c08802001000a20000000124400200402000402880111000b540000202201800800000200090008604102081000000008640000008000024110000048408041300d80200000020400820180120280112009800040800400088400102008c801000000001800102081006180000300010201ec0314200840000050000001022680080001800009000306820001080480800000000051202411200800280000000010100c000001020001000000000002204010040240084080011002050020c080000090460031001000482004080104000800014200001044102288008120001000828000000001020000000a4020a0270080021891000081c1000000041006400008001000400600104242a210400080200000000410080044080108000102100000226225000100040008a010210100010000000000004000000a000000c000000001080008080001000c0000004000000800810805000010000180008001404000013000200111100000134000080144090000810408201800041000108288400200840081024092010101004000201020010c0006008004000001008400102100000010000504240002000880000000020b010030000a00004000360000008040020011008000809018c80c46600000000000500000002000000402000020122c8013022000c22000e009002404010008000020400001041841000000480004208401c01080800020001100000400022880848800c22000040000400012002800004008008902601100a00800c00600000002480000000040020000003380000200806889000480000000000098002451000080504200100010118a4086000a80304000020090000000000210a000004004400000000082000044800000200010042804c40001004534100401802800000004088021484000410114000410911208800448060f00028840019002110080000400a0034006004008000400100200081204000220090c080080241400c001212000000800022000000001200040010080c00240010400a00060430001040800003088210d092200000044082088023dc090020000040824005021008000081010c4000400200410802990ec020a0000010004200000080801002442010482044004064094404870028603001046012200000010600848010000284405008200025443808884000400208400000028097000000800e11b0b6040000c0004008000000a020030685800000014000400002405408104100240010020a4000800200c0104002100488006c02100112000002a009000480800440a10690044104201001000220418012640040001200540002002000008100821000604204100000082018030006108804814080100020080400a0948000490025601780504048400a3800004a038161040003000108000c001a4080440800008a4000800100100180940c00011430020009c10100004008080000040003048010020100408c04041200841801001100150420211010009010422811200400400020182400008600a00009440a300004118080004000000002000108301088040000020080000012001000000886080004008041040805800c2000400600110030000023102004000002401a00400080082800040122008208000824c000410100003803008104410d0000844c048020042019140080402021e00440004100c908600408502110424080200402006282200400000080021824108094604110008800450110041000602000080104448020012024012208d0b2480010414020812a38480000201000044010014420400001000000580818264080020900008900004008000831040900b00246080000008640c180000040051032080040004002000800c80010d0008028420c410108d0a404000248020104400040000c88000000084100202400a014010040000c0084240070010020000c02081201b90480000101010000026013104409900408001800900000028800000000040000a83944003180188000010220021060100009090004000000100282200050000080040044220000000001002912120280000880000064004840208010c1000100102000034442000400000400200000084200408110001045410101820120400800000004442234180000080400312200200010800c980000000000000040010000c00019aa4020e00800000010221c004c04801202804000000000002008040000104104004100004000e00000021040088008020000c0800040006010000140000004000101040020000810008100014020038422208008002002000040281008701000010030a010000014800042002000000600800108d8000000019500c6480500090008000000008000504040400c00200828180800048087008120208000411000000000018320801000404208800080203001d4020121120100010004400200a16800200800000100010008011000a0000400004a0000200000280400400200011120004404210208010081001048340000014000610c10218c00000041005c1020810108234209001018a0260140000010801c2000004044052200000405424004008200020800a200000208a0840910000102412910000000201620201000079900c100500e210210100c000000000a009000011428c00000080240000604000408000000000000404008a480800248802ac00001c400000c806810800001c200012005100802000002004410a0000100800904210000800200000200800000110000020800042001051008800440004071000041000089000002605011804080020020418010000000019420028003000520004080806000180041200200040c00c000011008000200000040000090000000000021000800048400000000000c0001800000000044000280000400002240020000200041a100c000490020000044020000001008160c0030001880000820008008102000000004080100d000208000001101400048008000001100b00320052a00400204002280080604420000002001801000100210200100a0088000400205080c100a00201914000000810342022240003200080042000800a5860085000401005802200100280402000001128010105c010008008200020007800204203500800008809201880081002808810000204110100000006400020000200042c100901009005018000a4d00660062004080644020618010001200421d001020c110059021000802101000080504050d5000c000000220883000043000a2401400010018040080201000800000204028020480000006080000598020a110800800400880080400081000830050000060000095800555000030000060000200000000000001000002441040004000c88880014a2040402004c0000040040002000000200b308000900000162100100000048100200120a22022023249201001208c000142000000404020080100008404000002800040c00009000002400000020a000040028040c00608096008101004000808840000080083100c88020022008800044002001512600160000020488022102000001840c404200010000002000c004000060021004c00644000000442080011081000402002400090406000008000010c1880040000408320000100000268002014040c220000008000000890002104008221018900010000812242c00021090230180000400000021c0801020002000400020080000008400030000020400008412100c402c00400a92100602200001084000604080600024000200988a480001000180805900000188100060084000401486110000000040201010108004020430100005000c0130050011464022880b080002000000000000200010200080003000c8640000203800150000000120828041000100000800eb34002088008000420241800400282300000008004600004c4180200200971001048000000200004a1060000200001510400005444000da19408020080040000802480020000000950000000400020000420a8208224010029003c0400404110018800002822288104000208c00000c004200000c0004204100040400000080080800040000000000000001009a04820400243000c00010004100140018400010000443303010000002000200008200840a228090800000004102208324245008040880400102000000430202012440c14c0000048000000080002580000240c00840402000080000000260000000000000000340000000000000020050829424003080304000080010002c80000180440002000200088e820022401205000080204000040020010040004024010220400000803420200000100305100400820654a010c09020903100802000820a0142002120a0004108c800e040000080420806a10000000340110044061034002008240002001005000c260000000b100848200809a00040e00020020000004821005001001100000a200910008200940c2048102018a0018cc00a000004202060000400430004000080080848000118400804422800400c080a41110881042300104210090410400800008200005204200000440a5010001020c072010004c000480011005000801e00584210400240090043541061010212124a02100040980006220800700820070010802c818011001343000200000010c006040058000c00402000800282406000400003041080000800000024280080011002a9020a4004240000018000800221101a000414442003000000000250100204460024000000402400003200800000090000046048110404021204000002000080040109008890062007800004004002400c000000c0003084000200400208000000005015484988100200010008020101000584000c0000009300040906418600c0000020422010300000200800022402001104040000000002098041014084408000612200000042448000180000800011010801000002118400010040200000001000048201408804914503c00028001100109000225000000008084040b08088000080622038082214110618005000000400128102000000008108022000041300400000204100c8004008002019022002428000002021020084008444400020800000004000010020008340080044026000000018000c050a31000c00000102a841842100400300c804006302000d0090220a10800000020100120cc00a240000c00040400000400300006b00011948002042098006c0e60050080080000001401000210080000102c0000002000080082000540008340000020102140022004021000800808100300100008000131004040000000000024008100280004050000800141004028000000056204200280080640114000c1000804304180004a000410810ca124206084049c02100004988088280010000000014030200000840000102002c400022208081088c00000110098202819041001000081002200404010070001081800000000088002010000800400c000220200e0002009050000004c0000008804040212381000002040000c008825208000940820000004090310004020001006000400000180d00008058c0110200000008800c004200101200880020089900015004012008401800004000100810060004040010004015008800882410001820004202000008011240c00010042000001200900500014e0028000c20201100288222000020058008000213408101800d220030300104210800280881440142000020004000084900005c1500000004200622009000002000080508880755400000800021000000800000000d10c00c000200000800002200100080c00028001080b00001008008b000020458302008a802802000002000380202120040002002180140040000000200d0024010000012001000200180800060400048110240a3400000040000808800848006118100000022010600108a4000000100120c01200200000880220024010010030012804040001c0110004000802400000009000c00000000000401006884000001800042000025001a00800202400010080840000301198000004c410000008420002240302005000008041044000801100104004019320800000060001100000004000100203000801008289110000008000008048023890004202400a200001040830000800002021200001000000049800049800000102020a420202200010000000200010c9c000084008820010001400000000d00528100100001004000201201012000000001c00084005008102004000000002402020083204000100430800042800004010000010400d508c40801202a000022002110000048401104a448000080000081027020006001a060004020002c00880010800220902a80000c1000040124000102000040100024098004000008103c004016000011001c008000028002010020004000040220108040444000010006000008500000100481048418021000220010040010000000a410004010048001000a24040082020002028300c4100060044044012000800008805004030810000150140020100080001400200024c00ac00088600901e202001001021008000080040108040001010022000014504404616a1000012440800018040000c02680004648100000100048000090001028044030140100da000010000009c2000710000010224011010040800981801800898000c0080000200810700810460000061010044000508006008000000110e88000200200140004000002191808882810a042000002002020000500008010c085900240200000121040021014000018100600802050420501020011440008000800202023021088040000a0010800040000c024001802c002202000002080260800100065050900480008450001081044800041100000000e010204000042000101082300001030308c28000a19840ac0a2022081012b856082001004680881008100c0000005418801c206012e00400c000018053000446001012200411608100040000041800008519a011140001040c02200a0090088400400004002800100004d040000104418030000c000901a281022801001c00040202306100008002630800088000401308004a048c10110202400021004110080000210012181280800001b11080080428090040010004000000100400000000422030000120200800801118040002482180010490400400000000002020008006000010648040904a003000988460102001082080820010408a0c80008000500000040100080000800000010000081048024010010440820402004881140000414010220510000000044080040002008c02400000009364004110001464408000801025002000d0000048003028208008800200000a200c028004022055c205042044ca0000104000000400000010100048010002000460800120000083000002180801404401018006040a01100112140220000803280000022414103a0401000908114000001202808000014021001000089214000070800240020000c8261c0100048a02401240800301498008828000800210801000100403220a0480044000000128008e2000000004220200004003502002490308000208002220000260006000800054c013141090004201240102c40200000004408000013400805204810a021a020042000080a18000008030000160000000088008a084240000404c1084100020200400038048004059020008000000250811100000800100020000000030000030002022000004080320002002800000010400102400000001102000401c0020000002004008088c00180030881000800000090200000605821c00c06d00260181090001010098404023000080108080c00a00000000044100409008002000041040492200000a840050050320080000018020000000802200002a00c20200801008004224084400004010010880140402208100448000400000007080801000300200000620004028008208011080000040020009800880000500808000000011008080610221208880800001200808883000000000801c40000080c080041000000120a02000610001000007106800001404401400020009000a2010841822c041420c000005000641000400000308300082660018048188400000108510000040803180000000900a1c0980000000030160440020230004040800080800100200003208000280370040008003200190000190040121020000441500080a48c888010101400000000001000900000044588082800820080840041232400010c00020900000014080501009020a0400014208008004020008009002101002100800063220140044000020200008c0040022080042004020018800506000080200000010040010890846501000046000520308902210000022d84008800848488100008000401201a4003000004004000400020019803801002880010419030080a0004002044180484264400000110028900000000c0032106000140120600041280420400100100080c202200000040000402000800000803200050901202800000000038008010800010a84000100c060080201010200780001000ac084580100401800190112000008200b000200008024040022000804403002000300212068900020024000000418500014000800010210150011245800001080000006408508000040c4000200614122200200000c00104205010180000002100009000841200a300002802010000c00009000020080020000208c05000003488a8240059020088080800058208c90000008010121004222082000e04004400600980081008240008402001100080045200050000000910080022010000080002a00200800300801100004040018000080400600040a05000201400100090000200020102000022c000004000022421000008802000088800204020000410070000110024410400441020080100200424010600011085000802100080a201408200400100e000204820010820201000000080020028801800100082080000000500200c000c0040006100200020022810c400020101000d000400012008890000081020128040070190004002002060411800000001000002080020002058c008000002001004c000000082044802208000000400220100800200004030008010c0000300150c0d020110b30008244084018000000002000002081040081001500448803000000200084044000018020012000800804000010800008d1014090104000e10200021480240000210480000000410808044800400000000800021c40000004000109001008000208f504400260000081101040104080010000122000000004009000840000800000044001040800003000000002004000488300600380010800030000808014a804200000030024e0812400014000004450062c020000040a0301008000000205706004200000424312400040080040880040400204000008c2200180088001000040801008401083300000040010002000002008100048203c0048200080005080400020480186000480000a0405200010004001020a0100208000410010408024881a8040a124000048000080004102000088262290005200a00004020022010004210402020302073003000400183600819080c0000001900081200800202080244008014408004802482000088208100a100802408300000080028000c0910c104200100800300601100000200000022000000004222030000800300001000004000000014011c008004001000000822a110043030028001c10006011200020000a00000000015402601400000008041060011100020224809040045004800208002444000010004000002080004502120400014000004000004011000104008000020004890900c08000080000000001000014001c04422001a00c02010302001000020012a8400010600210000008005004091004800210120008000a34140088020000030901004430004005300424200010080020000002014000008a200000047008002000180100000200080010000010001008481200000401002441008001000008211080004100000400000880040300600e802408338000408048161000800001204000400210009128088402908030010004000001081002c004800300180c0000a020010000008000890040402000001080000200080000200040020080001000420080280c000a002018006400c108000a850c0451911000008200210020008208024001040802304100820000000144088840040004510220840022000504600002c2882001806000310082020a500210000c0000001405404000c0010080400010003440408901010400084480002000000010006000400010422113040820000022200100c0ca0001000108102001840010900000032180000005408d1000088004400400060c02080201000000015124000020002000000800084008140100600020000002000000010005000006033841184200000000824400c001210130c8008000220a004000800a48004200100008110800020c1141908a060800221004e020c00100040c4004000004008020608048c00180015214100408020220020001024042000c840444e000001404003800000020c006200011280040020200008c2618000088100400a0040912002100210225504a0214000819a80040a00201000026008120208803c008102140030072000c1300840440840000000000422015c0002402301090000804201081004402090102000000441108080040002042400051000d143000c000000000020002081002001400c284000000001a1426004a00312e24c158800100c0810000601008082001061840000000101010440004000026801048000800818200a20000801088096000018404820400830000004c810010001082820280001040040000112040108020100000000002000180444000010220002000009c520028844000144000080001410114000200488048011a02400031803144401000004008802121002081000400a048002000012400a00000400400000001000021008008860003010004004020800001a0001204000008c00000100b001820000404880000700445004001a20000200884040001220440000ac203808c0800660120025020404000000800602803180901448101000000080002000000241020c400030800041c20a0030048a004000054481000000204000204c10201000840020026110100130004130800c40c30042100ac429001002808000100300202800090210010008288022018001000050c000000042081800108100000a0049308401204010900ca09208a0020484040016212000000201000006d840200000003200408002800000042100012000014a000281000080c011818040805a102010800400013600100000140081080000420428008200000a204000000c0014208000102001a1180205000880210001000022002080004000408400200802a410800809044200300418210004000082008006100200800000010020018400829002011200004200002840827480004000025012600001100402080114000000401000440000000200000a000e424441010000a0c0a400408414002220018000082400001084026600e0066108001200104100010b430200a1001000120000040024c06880602800010100220000002010100082025c0020000588000230000280010060400000c004000000009000000000800a100826408a20440200091182000000412601000105001001100290020201840204000011580418200001008000082008080004004c420240690001024103008402004000404904018020140001041006000004000004003040180100010010020808c2001800000002040082082008408000410000010222000029010260000802008060b8204184481042025142010052110400002000000000900140200120030200405002040000c8000032020009040010008004d0800040101008002010c000800c44002001a020400020088050d431002002801104003408100c000b0040030040018214882040a000400042400a00482608d104024001281a00800840080088810008011008844c130010406260c004601800820144c00200000400100000000108022128010028800010000080002080100000000000100000205000004311000040042820004020004208011100000200800240680830000080800804e100800004022026205d00a06080800000001021124088020826000810400012800202351102028028080066403022001288880000c490006004000030010c8010902a000052820004080860800400200048840008100080000224230510802000000000181910021200320011211000000887402d004101a001000080019000000412120000040024280000008000200108002224012000530000000030080002200010410100800014000a040400000101000201108020900a4002002008310c20800022618080000b0801080800010a000200080149100b81080202412020806c006010001048420610401800000080004090040c08210000041807884100000000600801e8004004800200100181001000831004204022000244120a290000008000000188401c210010400000a8084000418009a00e102401018803440008006182040310008a5900c0b2001861c0000400002c1000401401000e004405000aa00000826001100101800838c004500020820010084ad40242010000402802418c0d82002080390080800810010001080000200080040000008860048c200222041000002000089000ca2e0308004800a240000010204040802200004800120119100410000025291102001400049c0080b20200010010012010002b800425080004806084100000000010112000100008008410200000041003504080000005100006000402800202c048080000000802000a102010005000400001000801102080000004028430009000404080801000850220000004044004002210c000000014008804001102009100010205008c188000481004000000b000084100012212114000200d80c02100804a40200300008048050008012002800c001100801010900201802c032060501104aa04c076041451400013004a000202008410920c000401a082008008c5058119000092014200045046e02e11101c120402200110c04010064001000000100802e20820400201a041c0208084020810108020009400800004084020801248002185061414000408024627840009000404e4020043080201851200200d4048100081008004000820e0080200000414000204802081380080006001002c00022800080188000e0405410052060020000800a202000008000802041e0081000a000020100486000084008188010008200700422240068800280420000800000864440082000000400100800000000022008000100001020a2040088100203001400410a40110000020010148408420020010800d0000000002000100044090040200001100000cc08800000982080000302001008000401082000b4060824000162000a1200090001804392002488302430000000004420311008000400704804000240000200c8060060083080004020002005408809440200282910420018100810001008040a2001004000000008000404160201000401000280404304220008091042000400309a8290009140002072004241004c970014010809000400000880000093100001032028003100040000024221040c80041210090000002030001c000014000840040180400210408e020401201000800025044000083220010068006c204a026019400009000019400042000602180820000010098de00010010000654a002001014008000021003400c0260008118460042025d0800000000a0400000a0421070000a800098040100000420020000000100001001000400280010020600804208800080a12e000000441c00002000102000001080080c0000000300200450040008000020400001000104000020200000c84000040080288040020848800800006381002810060030203088800404400020c000000008000802000008040110400800200004080104000900010200290104c0004110000042127012041d1070000000042200082041008c00c900041250800000400024000000000b00c2c809082080000009004e0100000800c010022000a00c024210011004c40400100080440329014100048020210002004004000000000500c3110002210000400430000c03002000000012008120001102404000088600040a488200004a8244600049401000220e010000002c8120404080008800a4100000404428080800004800012001000c1040100030800100000a00088000048081500020088010005004080060040a440082000800004400448101882044101008090200012210800c002080400684c004001080000180800210c002060800400040000002304040020000511001001c040804088808008002458020400040083080002000100018111c40c08001304880301020200008824007204088000c00000808240023410006400020000004800140000040042048502000004445004004114002004410e20800000092000810080210030001800100000014002300231000004050000204810010010401180004004104800102040040000000001d02c0804090080228013200200004501618a100080780440c00000042080420018000000409030046040581024000a88b0125808040010621810300009000001448004810481818001080004500a000142000912000000100022049046080010001400000008800043008000618048a50120c03000000052b102000844001120100800000004080440420600030040800c008201800c42002210002800480000082000800110408144000700008080c0000410000018861cc12000800444000001a8008033800091004a020600006020008001c0888018029110000001100000300a00000010c10001000040002101008002002880800412120380000400080020711001414002041940902410100c2000404a280100000000300041a02000a008401400500000042240090410034080084000702080060c1314505004000915422110001800084004000008022210402000022c0a0002900000602b08081000240004c200d800080001144340602050420040800140013200102000400240a800004220880c40021002041284022080000885f00410001812b60480600009442062420881000200443020020000002320003008800808091c108020010000100806004004800500a0105240800000218840800820080030540000000800020000441200008004002000110104002203001000000020400040804000001000201000004200a280084821e0045000000a09000004080040000200881000080800900080000080090400920089004001000000204e101000610001020c040400000040080000000900010250000023026002044c10084500004800a8000000c400010988000200040100001002102000010b048c00400000058001043004000080300184180a00000045001004004011800808210010100800020052048100820800100140440f0400052180004000008400000000001048c0602850402020040902402d2008830000208800803008e00c0d080042100000050220000012007000001000a800848604092c0000010020000200000008c010000000011200400100100044a040080b0009a208002222050a0302904140010830008080200014001e045000008408024010800000200100360004808005101010018300001169810040086000002014080a000146508002c220104804200012081000a80a000180200022000200000000404400100004418a0100040000200120a0800b0040000001082900002008800380200b4180004800438408800a02801262800c0040024401a0108604121010109023002208a00000a002408001011000003000884408012058440840000008000000004100000000240102100084628004208421000020040008000400109100008004410041000000802a180004022000020001c00030261008010020520401910005084a8410401041000001004c82c40004e10880020140302440000024208c48044041080820202008820500000000000181800106440402e0003248500009800008800201000080202411800000020012000110000080400800c0020008c0020004840180020000064080000002200000301084400000820000088810002c0888040009007900008008020124008802422001800880109420800000041805012048114000202c04000001100005118600030209100a028200000100802000024080c4161040018018002000088000104204120100004060002409003484900400008b00000001000016004002001400408a01401a001000600000a8000000031000000001000400024000000264452808122188010004212c100040012440402000820008088040c01009030002204004200100210b008000010008c40c8000010014a0242000000005000000001800200100200d123200002004000000106901120180000024c001000400000800000080160c100100040002001411000200000180182088004000089800000000009002008010010020c00420002210008210010200a104020241008000000000850048204448002009000000800410404028600090848532042100088001010000c11000408120001950200044000000800d001000600029c000180000000820422202c000204c03e0192000800050008020080040004300110200048251008004802008044001409100108c002242400040882008340881038000d03083800002004000001c02011010100700008006008888800042000aa2580480020080200a0400000800888020f00002088370002005000024000088100082188010000040059008202ac5a200001204886280014008800408000284900014020200088000400023002080200100008080008000000280110000910044400100201000080008002520c01000000041004000000009080005040460010008286004408810d0180100010000000410882000200880026010800c0102f209009012400201000000400240000014000a210400300010020010241a00002004000304090434100062c21a85084040280601e200111200001600020c042804c010400010060400000040100422040000000002000020000002c00a002012142080080a04088040a80110c4902404200000000400244000080404010110008040420000002180040a0000006005a14018040c00000010400041044000204108620402201080184100002900088408000088800022c01101000040000000900004020091004000201032200081140360040000000800003800040000480208090024048840802048104000110008100400000400808000614a8020800100980200100040082910040412004000000420c812008400400a024000044040043000002c00400060a800c000301090500000800040011004000002814280402e00200081022100140004c00020000200006000c10248401422400140294404004011080d80422000040102800518808001141a160000000089000104004d0040402042500200180028c0c00122000000221000044004001284004008410000808140192022440024000000810c060008010449804404000118000200220800a0000000020120a08020005042048021410021005144a0500008005004220088000002008a4000001000301000803000024500120d002000b010018e060818a0000210010100008000c2800010000810021908248010320211405c418040424000404012020021cc49002083a00a00004642040080086800404300001440001020800002000320210004008060400005004000024220200a0180204010500814401800000008010568408022420103044526002208240601200200d020c4046081084128100400000891000000000092000044071a0020480240120000080000100010010202260400010140001100080000220802000810010902200004c802000c080081000400602108800800141002002100028006009560c00010800600088220000102001002005408004000100080242010140480000010020209000205081009344000605360830800200854850080904100818405080400482000004008000109808882100001805800231032000004000600208108008801005100080020200078002224010c020424640002081050020301000028040c42530841004000813040844400a000431060c000c088010850400036200080002805600c0088061008410111084500100060000021b285182400440010000040004403018080020410024000000104130004008c2040400300080000009020808040004880000200a04c8180144004002011018e040200000000c000000010001c6186c04220000688940128040088c08000800601020241100404346010048080000400400500254b002800a300c04e2010118000484110040320004c20000080402080202100200800440040040822002000100400062035024000024000800081004001001900104020000090241800000060001006003204041c4001202009004c0006b020220060008110002100020830200c08000400600884441400015500046000002008000000100041100020006200308500000012031c1240001800010408840110010009120400801000140a0300000000460c16200140800180480010090000024001019000a00200040810000004102400200628041000010881280810622d2022910004200000030400c800200100400a101002004061080101050014c46a1a4000020438030012000004006004c000280000000828a504204800040280200a000000110a0824800840044006a00200d000004e1201012002a04100100000000240c00c0040420038028002006292000382008a600101288000640010085180408310008028121000c010000026001010101c0420020a000020810000011004802400800801900090022000040041401410107800003800008094040221040042844004000004e061088000008080c1080001a000200fc200204803110d000808001000200080802440211400100404044212040400004800080180000114010020429913000004404000004800800e200a1080016220016008c1250200000114c008001020400020051200104020440000422000000000005802040200009004400640402108880010290210020041012001024000404500300a00d4180022041008c60316088800204060201d008810190851000840002a00008800800000800240041a0901000208060a0064108000020008002001225089200100840011011002400013000140808800c4800210080004a22487042008314241280000000400140084006002000802040000202084050830211b081081000280030840040000882009050a00200200883000914a200c8000002118820406001043000000040c0100088a0040020000120040100009014011004410900042015020001008008002400a40082000201a0480000006001100928001000500540080220890008200400090000800000000505040441022029404006002100008c000014004a0c0002020400800000420200000000880012a1008802010000180020410030050000000608002000040801220048881488100100054008000003000a0240040090808004000218010000000a0120406010021811202a2088b20000a0806040200140081011f000024982c100a0148000202040400010240002001ba00420020900009180200148081904861210000200c08000028060080080510008000040c32023000100842611000400603481049c0002442204006000440521090002020058020008020c0018142020000020488202000000600820ea006040000088c04042020941800000102018002420028080001414000008c8084040200882380400888480400430400130000480224010810001000900008104500000c10000403014014600100820c000030001cc2000101000000b0489002880804e002000800e0a00041812480008091000000c00e0074180400000044458010820020006181006820110020002002010000020014600041000880048000012210020220019040d8800600815860200c00000802700010160881400000e000000c80082230080001208120004c0006001000001800c010040012054044002208800004100000000440344290801048020608002004008000002410a000220200888400160004010080008014000800000528008d02080004008030021800a008028042040100200c680404030801008c002000030001000001000780142004a00101000103020000204024602020100220001004020000c002004420040a002100000410060008200a01424900014100201820a42102000006020100c20400803028800000008120100800020001400008200c281a80800000800400220022204088128118040001480002f028010080808c83002081084030062100101c0500815000102842030420004009000023021000c000103008014428000481004102400040e400c504400006000100208250214004010011c0a004c00000505800830004002a80107040262018410802203141984080024004442040200100809c44020000200161800020088003086040000808850801900008200020228c0001040008a820040100004a0002840000006800151008c022022200831140000000080000b0010000000836001008000200000014020048000100118a0403100180008000047001000001204000020100849000104100412806200018400e0ac80a24000840000008900040200020002c020060002808404080500000000030004020104008004010808080840002043100080030000100a010408010200b0084000000a0804a108000100044008000000c010c044100011004004c100000020054028880004002410201c100001021020000248005200020204900010040900522040200080c004010020090800802894000000000a1180000002400304810008002000001055282000000008800140074080000002216040008c110400010000c200801045841008102208101000020d010401040058002854004000200908000800a102001804402002403000100400033820000481000400800001700401282000362000000300000e0a0008400000130808004820a0100302820005011030d08044b0200010024082180008000d004808042002a000020801002101200208600000442000800008082922d208080008440c1420480420010820080000032000100400005200020544c00031004040a4483b000080430c000000042801002101100440200809001888200037082280c204016108004000800420d0404000000100880c2e80140000020040260380244000040101000002400220040484021000800048cc0840800504400200800828004004002000880810000400261000024002100048004012000400440011888908080208040410002a41020608300020830000880002100006019000850100000060000102300810590070000010c580860940000094084029000000400e0048110409014003102048802300000c00c0843108010004400c28001000280040000018100220011001a04400008001884488604000050010004494008106508404201900000164100902000005a100028090c2800208d00200002060001801014008008040002861000000185440300010408600408000200002800008000040c1020128026400808e02a0025048204012810041401000580810a04200040010240801010015902c0040002104004280800344c20660000004080004b800242100500a6050820721000601300080000850120898204302000121c400000888004012002002308800401110098009200202080030400000010808800000002124008080020000000c0869190400440046e0085100080060014a9000802000210008c50200001280010224052201c02004016000100000a60220000000002208100088081c10220401000801004081144c66010020010800401102084800428020010a8c00900411020880062002618d840403300588001800001191802000202610000018341022b000002801200010288812009088100002421020010000411064000041827040281108216040020c30c04c0010008008241201000000050404040100000024000200807100c000001080000224910004802000221108403200420008061004000200000c84020a6000000090600100090d000100021a00684000000000592030400000000c030802800100800202a183040120000200000c300c8086901080008162400040002000381304800c0007000000802500400020400e000610920480200000208100000000005020400014201100dc02604b000001402000200440800400004404008808440403c0002000804a38102000016c008004001904013200800000020000001c3108001002c505090009120802ec01002008b034012090000005908208000040220001200104018020a44001404010002b000000822008b10c00400111020080040816006000800920480804c04800000000d00202000001040a0140000400008800005112210001800000100d41402037180058044010000400000120080082a42185220000000080420400704000304090040000220111300090059110088010810100c8c2000300001a0020809002020218900000010400000403008050120400001022401a000808140400000480001000000c02280100000000248012010000c010020005640096143201280940508021420c012000220011080040001002008802001100ac08041102000000000020008010040a40000200485800201010a00001d8144118140800601000100000680104000001210020209482000020701000002040000020180000032020a50004002209000001a800008018900008012a00283054134003100041608031201420024b8048000400891081120484100003230c04040001090810000480200b108000010200000089101004030090224640001048444080004080048000805000004001213000811000000002020000088080210228000a048010028041002020808000000020c016190c01080400180621100050a0c0002014a91600030062001280020a00940000800040020004c000001000100004400030c001400000413021400000a00300412200041001022100004102018003101041080800000a082000000880108010010400041011000200a0020001080101004018211100802100020000080002038014000028001000884a02080628a080308402120400000021e6c0800008040100004000004000000001044040005008004000020900048a200210e000000401100280004408020312000082202080288020041810881188002100080004800200000020a80420290094088200000601a004428000810044040408011040a9000090000108000010001100123800000040406400000042000180000180c9040020004050000020001000a10b804c05200020680222081800004010008100c00100480283000440400002080080060224000040001001090841181410400040020c008004010041c20000111000007c88210800681a030000ba041000128080008a00000002001204700120805004200001000000d004000000000010402281000004240000040012282001000000004400100800020400110840404108000100008401400021480800400220884160000020401900002420000d80080000000104000012706010044011000008100c00a08038000000c60000011004090000001800011200003204811058010000100004000002080104650000000000660a00002020000a41420804c00a80140020028124020200880102c90008180108a1000011244002002818008800002020000204004200800003037c0040000508000000100000044802260040000420000000460104020002801130042440080500008000101040002011800c408428300102008840001c088000780001c302800400a54820840004400500000402000825002011000a08202000b10661000008000400114e9e00208020000000040462000041808840001009580800083048120800802381008000040002042020003101400002400010061010cc0006000200400082420000000280028210000000080c393504001122080000806200c00018010090800001100080000483b40840ad0002800104680200020000048c40408200400000200a202c8400026005188101002050000820e0220c30801200440002800100000000a0001800002000204b000104000105001040020021000014800010214a00c660002221001806006a8820000804020002004208019300812000042200000088000000112002a0004120080000028007004108000000801000020420002114114444010080008800000441a800c200c000058084200000004202908800608300400028120050008404010114051000080a008020004005180804000a040110609a1026006820182010c00c0016440720000001089a0201008090420040021800120d60000a0002040042015004000248040000000080184402050800000000024001000804008200800001000003050846498000000a284c20000890c6021298410014004200a03002020000000304080002000888c40000000080900001002c010081084100000900004800012210c2080620010a0040000181112061404c312000080c0c88000000018002000001049864c01000201001300200012800686090001082020800800100500108170010006010021000001800405008000c00004040122040050020080020800001c0020828060000919001085c000001c0004200004840008224012002018008400000980044000040801040a3000012280680620043180040000010010002102413000400000400044008052408202041820004c94e508000800209800108390c001024e82400020020000018015100010c0900824120000c8000c0002040c50180004020a0e000408000500c320840001001400c0204819040400001000004180014020016082128101201008800220051100084028000840000011030000002002080a029340002088011880800031002000054000105218001130442800100002000000090500000420200042008202a000000a02008a2080804040002688000400021042200044000310008c10000002001100101100c0100008040000100000e00a4301280400000102e8100240020250080080000840108028004240001081400000000088400080800400102000400001c08400500010141080006102002219402a0030000000210018001000000004470100001200004000009004800000000224302140100420a40c081900900004408010020000120200004080200200900d5888400400281080003101a0044088224120040c00208000200000048006042802cc001289010600000010080888886001802000420040203080380060200110004862000242494140082a20008832040014169080000204012484402563021a101000180001160200440212008008400060002200020602000020740000000003004830000000401042cc4048010004458600010000a0400000000010c40006880004122201021002000a9004380240840000001850924c81004101004401081000838402844100000000201120080110000320810848060000019082800008800400c001201304050800301140016100008000000040d200012100c8a10000210004240002010000008000076101080020081100044800401000c9300080000002021080040912000001400000502000c0002824012040a502000208008000430200800100020000402000060000214a0a00443230001144000400003200080009b01048100040212420402424810080000005002a008000010808003800880001080000880404601001a40200008180101440089040000004801016000048828c200080200430001d0008000c00800c004402028004891004000004108700000801a500802100010120802018514410010400061020000000008400000000000122100008008800401993000840004040810b08400006003000821100140008182449020091006820010000022206401401000920000085008000440010010008002200401100880420211200002004110218810802000040100002000688204040c008000401000444032885404014000c8030880000011c00d008044ac1080003200011001010042a04240800c40400000022008001814208400060002024000080020400005021800002000380281862000011018300004000004020815000000480301400814000819200d10000200c4110980400c2f9020280042002000092041104220000400084000860400a04000200119000001001110e0010208082009000008800200104200142941084900000181004024c00020000220050000080c260040400020012c00000190002406004800081ac44002000301004002400100111400042a02001040000001a008000004601201000c6045830280020041a020101000c01800002208905040400410820058002000004080900600100a6021021480443000c04004000008008a020000420240009184000080000010400000200c048040800d0080020040440030000000084401800000048620000412090062010010c0100400008410000002002001141801111082080100ca080608128000b0030040048005304020104800801000080000082200828410000c220000400102022000800504530000c0201002020104011000a080c0300488000364008880460004081200800900211200880040152018c800055200080000480402011420000001000280082210200000280046000000100a01400009501d0002400015002600081008000080210008084008061020183080001010c00404804003100130104386040401003003004380898000008224018040211006221008800981628080080100200000004204211000001044000080002210200010401408062120208101808002089404c2004045820080040802000000800044420900000020040001818804210120a081000000a000000000042000300084240984910a0004002004890040240a08802006044306080b0000402164080040200531000008c20400240104114008000008800c0d8021410000004000011000022408001004200688002010014812020020021b00401100040000040020080034040000008204c004251050080020004000c880020000109420040c00220080880000150000200c008000008008080380000101000024000100000001804000811002300000110080021050080000023010018021c008a08201042810002020004080a200002020420400a0002004600401300000080401210200018004041102000042000408100c09000000110840024000108408c0098160082004043021808008410000040181032c0100400001060a14408000cc1040510240080002013000c08000c0b0208002000102008000018c042207848810050108000040002121005006900000008990044400014182130a0100101a824c4220084212008846402002801804c02814100000100240110c8200044500418800830420020084086020090104045410000002c8084000020008800c1000310a141002001f1c040004480383108800c000408000a40800001000400010000380088a0421201000084c000300800010080004020008024020410000042585441048004100500208008028119086080000009200008000540044a100a000141101020100041000088010008020011001c4580048000640008220000002004c0800000104008002088015822000400000880040100000004040800080000402000000010800200990118420000002010820025002480100086004009000010816023209000004000200804c4120002114201a004118008001000a810082020024280000a0008020801004010024000100000440000020108288a1a000210460022001000084904012020010403084006000008802400018024000400008030802011424091000c0020120aa0000c04022008808400100609981045040080000084206900010000840821000100488044200000000c00411000100000012020044844088500800046004001008841404001e00a0000000000128000880228e0080000002004000a09b800000204000001030085910480a00000400004048800004004404181200100ec40900a001400112e00420224500803000c08804110400881040000900004200810248060000000444080400041000000700040000000240aa00680000300080000002000002188002202200e20002540400080240000242801808c00040111000183c00a70041000004010000200200900501020802400085100b010204120000240000022012040808000000a01108041080100026025004200200024000080000c0800000011881044800600108000090011e0000000620100080001400000431030408070800000800042104000400222230058104802000202100010330500000200060010010008208000424080914000a011004890100002c000000000008020020001100804400088800010000002200810008400041000880e0410401100921800c600010000402004280080000800010439a04802000004006080008010000460858020000004802214001000000000522000000205c4102800044416470a1400040204e102000a0200002040180000000010808002000000100482044100011120085081008800400000400a480900000280000001200000090080008030001440602342400020000000200041800044060000108400e30000010522060090100000040010000000002120042000400000010c1400c0020920800010442204420000022000883042800020008000041000b000120000088034000000404400002060000080010000004001110011000808006104020b0a601014010000008800002200010a0000000048004040041400950002024800200000244010000a2000100000410420000c0010c088028808b304000410810400e40005000602120400000480100022000093004800010000a20000008100220200004020032000810280050010010010702018000048042081204010000560805880048080000008088020004004800480000148008000009504002002000005504006021045830200240200312048020055061901400440001110208b0022204204000200100c0104404503011000c00a00a0012000000a08003c0110008061050000004100002290c0020408084444322009028000100400200082080000220e0845803800100e808902800000100000880000121441006034000c3090600010048000001012001126a02230008900912000180200828000030011802000100a001400003a0200a00890040802000500004000620d0048000000008211022010800059064408184000448001200000000002400120825808012940004000100002092640040000400028c0204022092800005800008020080250000000020222a020041084015002208001c82202008b04085201081140000240000000005000000000110010001231000044200000000020c0412224020000060810080060802200200000a004e00014880000400000c0008400000400240080000000001055a000060a90880012000100040000280000000085200020020444000070830104000040000640010204122030450a8402000030c830800042128042041100000828088041081004042020002004180a0200040800402501001911880800020000004006020401004910008000408002001320010020002007190000c02801010000800c0202800020000a2620808400006000080208040000301800020400120494049648102000200005200000000001000000018200800000000008402000230000000640001880086000704110000800300102000050000200000800020800008805060002008000c40420040000300204110000840004c000000020006000000204480200000100080040040088d008000004014c18800041400828110002280080000011044088040008804100501000240070010281440012412004802e000001001822023100000000e000104c0400002002110184800400832028010401101000488421038480000400000000000082020000040020100002180008480650600004180004100008004000021800800700000000040a002805101004800000020081480201000a01002880000000024008012728c0800840900628780c40200011830000010001001400000000301110406400210056050000024010088842204312000048c0000000024408001400000080860004000000204900000480884002a8010448020002200080006090000201a20000000010000000000020000c014562100000840000208d0208041000101144000001020c280008822200c000040001800320c80110000040400001030340001014012040000080020028100000006d202208484220213281002080002028100090a0104100048004000008002000001241108020804400414288004043128a40100080c000100100020000006800000024082108044c1948100804010100402102a110020001800024200000219882a8002210824500480411900d9024100010811200021280080204018400c8040000008140408020c90120001000003020080600900418021b0580a000000a20444000a0022c8000010420c0114c800200a005001140800020a810c0000004080094000020a021011c80000000080080a000489804104202041002084035240101010012000000909040000044100e0c00c010028880040002401220024800201000040006009110410800c10200005004000202000440028200008080032000300000138000400a000008000090000041a400020300210400020000000442400008c00010408011840000140000288000008d200910040c00204489000002024a06a000800000008c008110840001003800240180040008020100102800805802000000200210090008040c8420020008102000084010000008000000000013100000041000281000840402c000324c0219c25080100000682000110200000608800480082001012408000040a00c0010004e005141010001000031441a00800040006408010020000018820000444200084008022800b10080000012005420800800c0d0000044000300040000104488200020020c0080900400c0104000100c0040061000080000018000060223083001002d40422080200005006000028000205410000888000600208090000000400020881400401102000180410201000220041000010000001629200200442000000000010004150000100a024421a0080000414020080802040100010804002c3001000080004a10200000982420064000010084108000040802001100408004e010095800000070400800100241005000050840800a00000ae00004801823084120011004081260820226080224202010800440000c019040002144500440010608001000126404a0620001200842010110008c200010000004000020000001802001202180180108400922020002004380188c010000100240c06024121000012020e5400080004000310882302820030810040000c0b110280000400020a460004801100000082000402040419240802010002545410e00a0000400105000588004000202080a200a02000101444000050020200220000004001800440000090320004100000208000010280004400002800000902400040490200004244800004010000090000002000020110000404022200010820600200100116e403004000a680000408001000221000000000000030020008c04a03041102008400100000000800010000040208000200000400090020000088008004000048800200180204202610120100048000200104000000409a24208b80808004805000380022011040c020020410001828000101000c000010208020042400044030000300002400900800040100800068008220814650024180a0804a008410400c0082028030d10300060c420000040802040100000020400180050046000903200000082040012610002000100208258028000001800c40080300400110202100011404640007080200c800002090000c2040002004000010004001886008100500004c182250000609800001022200026021000001808810004400104401600a200200000400020098080808000008020800400000440040000340100248001010401408800200451210010000a100c0000040010018224401001400480c8a0c008210c01000802040000284000008110000002041112000001d103040011024803000b01086000000a10045840134200003104000011040400a221018700010080800201084000000023128000002000080490044008000a900228000024824000140440304010202000500c1304026004c00008822600008002000244140000001001044000009090400080080831120000208214c4000000081200950801010025100010000000240818020c0004004004408000443240a38040010218012008100050000002080401000000200c8000009016110000000000008260000089030008800c801000440000106028080000100088ad00283018000d008800021000080206010102000040400010008104406001100c00020808980081004123014800200008620000000001180812004800404200008806403340058104420020111040019280080408801410000000000044200001000824802202004684092800820a00418000000082a8080440023050020005200150a00400082900c401002041000884200510220dc804008000000804c1002050240200062080200c0000000801008000000000004000200400100840910024100148002010000080002c04101002412602810004408001c820020093000002004000020000611000050080200002000008000000100024420000008001010110002000006002010008802000121180020200008280001200000002c00b40000360110c80000200890800010004181802000200801400100008080400400202201001000004000800900c0044112000100004000400000c0000010200001000041140005010600300020004108023c0040081030c1100041004001b000800040023080826000400008441001030002049800005400108200a000a000401008808220000080402600100020008020022480000800244800a0180104090c058008004000100000400043000104280600108400060400c22000100c1000a000000490010400002000014010000010400000000024490000420000c0100019180012000008020200a200000020920094004101001808402004000282002006000819421004024a10c820040002300024808800461200048480002030010000030000820024010204d800a0040080900118006410000088002013421c0000105002402040820300040008000290020490010268822080004000c0000100010010c101200100280832001880448003200000601600400f2008024000000081000061020011116020020010249461042081000886400200410204000a0028800810000243004000000041009384c018102000006472100000180902480080000200c400000000006c26000000008000092800080900c8202040080845000000908a08240000060010004220080404004200ac0002002046111100000000400400000060c4000130028c120000040815000080200000800000000018400000248100818000021082288000880000004590001000400000004100000030002410800841082113002822018040602c0100000028040000011002300248010002a120400200c2101020202010000c01002208822a81200800000808000000888024010400100a00001200c80081080124010a0805404001400240090002001060040a080052040802208010200530ea0100a4090801026040501487000000004c04400b90000411000014001008800000000c2000000020031040020400210040800041000c80020020004dc0204002a10304000080003000098004000020900420420000b004a060020100002070880002000a00cd000000408000801000a00008000441200000100048040101028980000400208140040131d20000024030082008020800c00760024240004128404000000400000e002304180000000080010c002000081100c22024400100018438024061000800000610100a024100208200c04820000020000086020014010844c040824201840000102001820cd01000480004221058070000001088000010021c010000200000810001000100104090000000000000060000040005420201000814680010420014a400084030440100000000800000000000800008a48062080104132f9a0000400004002000102800a10404008000110088001040a2200008001400041082062014040110105000880003000402582020010008222244a2200000208220201080008040000309408820002200004c40080204000200000004010049806011000188000c0114108001180780400000100040900000000800132401000064009011106000420da0448020044082000400420080440100002000280010000200001011a08a0000100110840021000040001000200001040000440004098208008050401040000104100000810610032000042082110288000000080000800886c30000004120200413801070c0608020900400810448180082200e1015040010000008038000089080a1328410020132a0408000800741cd80208410084002180004000880000002000001000040000a0409065800000209004a400080800000040001220000008102240018000062c0000808001a000200100418020002000042004001100801c900a204020080404001001884001480000a140d8320000000080000422000110204400018000840020545100000020000f0080000080000000200c3000000002440000820000a0000c0000010148000a202e804144000400018880100000000000180000201020200064008101000422100328000c42401080088004018406c01d00840000182840600420814488086080232091200822b01803900020040128000000420014010280080000201040100400010408200005012081004c008011102000120000100a810b004800080042426140209990180400000002099040000630c0013000100000008907020900041884805005540002000000a80000004008001004a0450292083088200000e1000604c002002340a0422000008a2004240818020080000120088304c00240500000816040880208882008014002800400106241000000261010c30000200080300801880401400022440403158102c08000680100009286c000002102004000000840410004002244000224822008404c010020115248000080980002010000060000041040320008100010006000200004224110140098208012018c000030021020050002201d00008850081100110002002004c0090400000007100420044410000804202002318040008c300040004540826a2008008900400001810020800400039000060000006084000080220019a005920210020410000200100090000210028001020001000280400008208914000034000040008080649004940084081000000241906020000200801041201010200600000010040202a3001000400448084000080000012608000000003040000080a00130b0004108200104200e200410448000409000300a8000907801000c0010422064001000c0b04061830400021100010002000a080100000200c014018020400601400142082200000008410002903905060582204588014000280480004089a2000a00e8014050003a9008002100010000009000000050000500510101930003042a001a08c000c413001000400a8000000401c40a2810000a016080108010420600510500058084020080788421a20a81300000440040000001002020011101800010c0080000604000002009000030100004840207080188024400040080c09006203100882200810020020400082005080000000202020400002200022082000020022180204001270848000922042001801800104830080004038020085104892000102098010200481001020002800710004c20220240280854000000009000c1088420030c00014400080c0500680221000024000822080100012080801820800001000200014004400049014c0000001a10020a048110004109004882004080126020208910010080120080000060c011020200044300803804301400008001c012b00e0048800040022008000826622282200000000010008002008041001001000020020c00010420020000100020018001000c220031048000c001010415000022000088600c000c00000840c0040080410200001441002000102200000809000004000100014000a00411004e0006010200008c006280001001001043400300002180020c002802608210020000887224008210000000000400010060618200000a400040210050e040320812c40002081204804004310018800042080282880b08000000989280820001e250007004884040910c004000c0802001004000104408822010001c000005029009210b0000414802000a000002043080004200c000000010000010004000444002028404001074200206c4400216080040082c0200805400a401400800000400002010040050c2102200040600000824020a28800082801000010008180432600012040004aa401020c1000601001910304820000000400000600000080000000000008800036800c0180000008210000c000214810009a0080000000000024010004010080022800308200c1040102010000000001030144900010c1084081800300000b00a000500400420c9a0200400800d22002100120004041008181a400002402021c01900001010091000000201498007342102014420c2042040420010008010801806060000019110d0004200100290060000b000108412401100800084040208010098a0840000000100081120018080000838080c08820c01410018022800114084144000023010c5804700080108800860440008204480048000200000030804100188200094020800240c460489040c8002008003400002002010014400400901ba0000c2406008246c1040300290184830900811810105016000c804000410040020080824080100098200111229008400102048b044822108000008800008040000000c440000002081020c08001200a04e0100020004210030009820880104242000014200061102c01820000008804801480000004c00000610124008040281000091800840200110054081202881009a0002210800000008101002000424000009000800204911004190241a32001820800120482004a100040000408020002885c4480420000000022149001800140100000400020080000009010100040202e910814000610909004800204030120c00001c00009005080902059a24000208000000000248024000881400004001a004c0208100401200244004005084212800140203808000a0020020c008000004301021c0000101000000c200a120818200110005080000010000044a28438041080a101002000408514220100104030040022800000008204200058c000200901300040000022029090c4002040114008200010000010064c0400040400a001040262001000a4200292820c000289084322842a41000a0000a0800900600100000000451284900201a004004008001404800000ba0042400060214e0208804118040100600002020908480200406100000000451000000044000422000028000801001000080149200100212481160000050000000010309000e110802c864c2a00600100004000018000000002600840000000400118800000080041800000404008124001800001120848110420920010080082000044004a02001040704c421020000281001040000152401a21000038088004000004100e2080800400000010200000080022040025200408401020008004107002004000000a20000004040044002080100004c010000200404000800150084244112000810005102c800080000004000004000009820008082880002081040401200e3100200604018028010008512001044000302000202c0082200000644800210000804106244018101000202442000004040a3a100208c004410402400400000201187000d2c0a54084044222400040000000a00408100409000082020040c001340200280e6c1800198000000002089400007381600080100000000002026400c1f0080000c00000198018002409220042222212200000008010012402001000200011200828404022280042002030000810004002100100100440220200008a401100010008062005010800004600000a0000004022000210000020410a10004a0091a0410600608251090080080280818800050500800808422004000000000640000211200000084400000420200801160400044000000208400012040501010002000858800020504010a03004012180000c08280400010c002012000140080a400004040214040020088000a0040014002010001000040040000902720800a000023030100888009102a88029000012010004028261380904c4004885080000a00090200c81400840000101400410108110200000004082008000c18220140040000000808040b00000600841810400000900002000820101000800002008148000460253100022000012100000404c00000440100c80d000080101401100202028000040014a804820000282084114000020880404062006180208000000c32402062201140004c40008000008000000204090000000284030000080020004000000038001001000812020014180000025004812004040101108309010001421001c020e0800408082001a0000200140d00202000880802000022140808400100900820c2202000210807012400004100005200004200468142009000e8402050088000044002210409000480212c0004047003001204c0000110000080040002108060401016480200000cc000403c10800400400000340010210100049001c00c82201063000d20200842480140080100000022008a00000000000048c802608000082100000220c000080003450030010080000006000e00002040a028a04002220904490120000100808000043001909c8090a408100ac1d000090d009400410121500042080180109000400000200000906210000008000c4280000080a002201008024010c0040118400440230010008000042600100500a402001001e0020110308000a2242020000904200200002004410040101400480602810082c42104000001004052000804200049400110240800414000001200040803093005080004030000880060108080000405000010801400000600101000000870920100280c00200884200804019081080200000202a08001c010200828c02200010111500200012100c0102100300200100000400090040400000c3140c0824901200021080282000008044600e001200208e4108000084828a200214124101400d0000080060014c0000082008200002000220123400020000100000100c00020016100082008011608300003742081204442230094800800400000000000008002301000242000000720040850000000880d0020021010000000051000042006000001a00810000800d801402092022002540002100020000100000104080800040420a0801008800480000802420040040142000803000800001800048000010210181000460448000000180209400000010022000010100802000400002c0040008200c000200040300010040000104082000100c01208010040402204012004010028000408040c05800280280241808801022000000015c0000442100100874000000440100400402004100080300210120a8082200800d0000040080018804000200201540048004380400008600901881800024810000140000600009000040001000480040004202100020140160800182000240230000803040013200004000408020002488800080518804200408200100444040040110400c020100028840444800000003801080001810d08400242a01401004210209c012050020409040cc0046281b0005000103000200020a1b2208802000232010808002806500000048a0009000000095208220010040040000080000800e000009004040010804000102402a0408040900084a000200807000100804000a00000000400082004a10208022d008008000050c0210188a04000060048800100c02104800c8280191000212444000001000820102059804488044029058101820224200100c00a022300240c000480a0000102040482088002040102801105494240858001000024014088004008000000000800d20800084808200820824001845002100881602406408210444240400901002000001000040040002010081801400060102000480002080a80d04a180009014410420010040002424022014200402009448a12802208101180510800220200048460080400b80c0040824000205511200000241082340100100a0380c235210081002000020000002020001440948100906008100094440c0002204928100b1180080602007000010041026000000400a0180020000004220107088c200420000b0000101200000e080200008404000046027011006030000311a0084052226010080822442800001810140201008c40a000241900488022020300808a0010110080016280100010000800200808200c0820112022900402084608b0060042001081c0c080000201080c801442008000004041000180040020000000000004444008081440042020004811000108010800820003400042280810100100e0804002201000000050a31802201002d2302185a000021c4002008400040014008812000142b18300240020100040a0b083000a0c88400884042048004000018200001020083005040020020618814000000001000a00000000a0408000018190000c022450200000c2a40082008018402080090008841400010000100c836280c200008010880a80941100051040188200011002980204584000110c2c0002001200c1122400000010802e12a601004400924043024c0080814000880091800200108000664004c0004040ea0041008c00240310001000020008090006080013801210188020460040880420003188130420814c31c61800c4a044080450080480001802000834000080800c4445808050000801000800028201000400000000800300000010080108000200200e0040000802000410310009224011024048116004210400b08480201000143e8024a0800104122800032061046c33210004000800040081100a021009000320488050252a01497002406100080a202010284000400100008b800c111802200420e44c03288422a0028240c0484002004059110200004108011400200113804800000030198080219002001488480000a00180000000b08430420904042004004008a206280204200223200002044050198a00004458000002000000402440100000e4000030000800400600889100080000032000020064c2848a102c8002208020001050089801000e0032310a89522132420008420020002000100400200100048a20010014412902600261000440400000100008014200001200004001800388208000228808260a24154004400006401200c00180c00020081000002800018040004400000202005020010029180044122288000600806008a049800440002002106211500100008210000025447800000350188404040040014000c04100000000480000a48862000220020100a004408000480c0801940280a2800800008808851440c44201000540100000806468021002002808000051010b80000205120000c0400000c01100840260300920000140024009804028002420004c08000024000014000014009420000400061002024420000005488000080022001002008680500020815220004088088404091002004c00828100800082284104040000420082000120014100100238d030000011500620280140408044210010081c18002000840621800201d04480060080202027000001700c000008040451a120800031a2108008030006a2000106008000080440004004018004213400c0580180205100298060020840000900086224011920e100401010080c080001000180010012221890a504100020460409000880000800400820440010002020483080008802301221030800000b040011420001080a30488800100019000001000205088040120000002200000001000002020490400d1004800004100040882c020202048906200000400080408220800008110000002808002c018010a001010400000004101006140104000400112000880026202400404080800001000059200088016040042000200000c00001040128200012320000042857009602404110151920d00288049401100008000001001002200040215000710001980024080b61000004000900400004910002000100020004402a48c0004188800c0801c40a402211020040000001401c4008500419000040002200004080400600010000c080020080800280202090010810821011000a00140000000050002010022010041030021106400110c008100100220242035844c8007300c22000088000500820003020003002000104600000088a01a60020080041000004001008832001040001c0024c1a020002c05c802801816c00208a00100c0028090008000000084001092010000480a810840800010108d00182203201080401200a21014c801203400222001000128124060004012c030240040001000444006c80308840490c001010a814200002000400c00000020002018200011044050002400100180000002824032400004400410048084009200042000401330881040010014008000202c00000414a00000028440480921000400010100801000802810000000090028420032040001202410000004422001212080484404104000090106400281102200240000208004048000101004000008400020450042002bc088040818201c8000208a02211000002a00000000004245c2000002000002280000000000000000008104401480c01a00081200c9050000052003168800000000004c400201300818008140201100000200806200400800d500080000001000000300600810a002404000800161080103208130208150421442a010814c0201100021c2804c2032010040a84014008048000100540880a00000008048840408000000100006320a40000000660901002088061092010638224f300198200400e01000c0100814800020040005008100100410002001052090041008100408020010000100a0200030801042001000100000000200020c80480400120000000400040801040040044105400004000832000080204008848004c89e00481024088800204000008c0080020100014418000201001003022000b00010080440110000a00021138040008009e310080608400400800444b200000a00080040011000010004003800901105900800d8684000000801c018302018022001c422010402a20044100a001000880000208000c208004000012020222100008080534000000c0ca304c120000000048c20002200003283010b229a0000501100108000000980207000002201861209e200240220800000300010000140064000040600008000230890122520000121220500000140cc0842000004c901302000000c00084048100000206210001801001242004c0800000218021840624000808a802200042000200080260000010048000303002a00000e00041200048401c400000990040150011850048000c0300c88000200002812008980310020402400110980080910408100018002060900041600480320100080041221090049204000008a1002200100100081400080081001001004281828000044050048080020812002000044001880d0020000000a04001004208641000000c00000100440000084101000800000030000082018000818008c0800309300090200030010080060400110088400820000120080008000200018000040080802020802000a205219000000808000000000149008004300000c000204104080510904309001002c801a00200404880100260840048040000010000209080032000002000200088000220240000049800000108000802060122119000242240405004000a0408140808002411000026000d01000d04001020240000014084010220009e3002102000000a040202000040020401801002300008010288a00082020020000a802054120000000202030221230401008180021042022080c3000c002002018900c0120000148040080409008c04001042200182002020418040002a1000b014101291020300100048cc200000040402c010004040001012a004680000400400210004002441824085022288341000001000021004100101010012e50010114445002400410200100401180120880004a0000a0008100004011000830000010000043084012240004414130808c00010808000080000040100000000008430008800460880281012980200010220400034040c008c02000100000000204020400c4042001008a20000000220200002040001000080000040001280802300430a242001100c000428c229100020a212018022000002a0202208010008220c040a000010c1004000442000a000002410000000000101a40804004002418000080006081802860212280000249000002000081804039a00041520000002000204300c08010000a40242808008000000900080800000068140400220024100080800c0081180010000842000200040a020080004422a001340408100803003001021198040a080d400803008980a104219b4482a000c081540150a020020211200c400401000440844a040009000040148000014000030402000900406080471851684044040280000400210020c0590200200088c8021002040918040022000106800002042012400c0000040010024288002008881008301805104000060000002000015200000008810010100023000004240018001806009203003c84890c8510c000004014000084000510000402600200000900040002210004400284001003002086202201101608c4388002000100090101013100082a2022098429240c4000000200011100008000003120000240000020801004800000800000410001004800508200104010000830c00102002004300a82000000405000000040044300111001080001040400180208000488008c08000040900002004200508080240000a0002802000000480220500064a10404102061110080880406620000200000aa00114000c550441540800c6202009208420080000a800004802000200088400040800092002086200000020220000c000600080001100082020130400005050032040886000002400020402800110000000200010100000000c800482200800c02000308000208002820000044002000044840208002b00000060020408000620400101000400840001e80010906e400e00180c004211001404332000000404004400f0802091a40108114021080042098406000000504a040000447200a0880204002e100000080120511804105984043a008004080212604002b02408001c4080403000010958020501000a03000821010044c0a002090104882000c40040c0142040d4c50001084018a0000c00602306000004a00028410400800801203000000510080011000800400201808304020241890284280002980045802022202819000002080428020000260000860011431002000900482080400824000011000000011004140080008240400a089002080007808404281020019800008108009800c0000004105240205100020002ccb220208008301a60002000000045002088441410020c08722108060080000100060810000000400010041010880021000901044a4800080a8488028000000101041400000280c001008020000a002800000f102000c03040100c0200020005284c40601008090506258210080040620186000400484404408000c80000000048000c04200040005000240c0010000060010002104008001000a0848000908018220400011201008000080402000000045020018000004a81000600810400100880104440000019545c104030001001940800000200c0410810100002042000000220000040501042410400091050009d0000260000800020084018848014000928200862dc190098b08280842a010020a220825210044c26004040004100201020802a10160009140202000228000391c000013101300108842000014000c20002201020424c84000880041920020900040100000100048000420300000a00044000110090444070004281206c2000c410010c08210018008006101012090800400082200080082020410100042020840040840001141508e100c0400040004400130000000a000a2001108082400330018000001040240200040000808200838001841100152042001004010000022201084440008088d0000802001008480010900021080044048001309808000401001000102204260085421404000028002800008a02440408000060068006000004008000110000002200184000908a098000144800914040120000009008000c020000000800c1d8109000441802000808000722220000020060c020030009003a0e208221c0502020104180244528800010006049000800b40c0000311008a002080100200806e0460801020004005402008800000001245210a400000000001008402c010600001060005000921d400030848004006194004c18800004c0000010011000000b00200204120c010820082800501801084100040520010010011001513322008808600005400180002080809281010050b002800000200404840040001200800050804800400000cc1802000201080320420020020060100001004010490400000300040240180004800011d0101c1040420201080200600201804002020401088080238888000a0100001200090000008008480042112500000000210000021044502010222000101c400400010204004680b0000042010020ac2100044000050200c10042b1000000a09111210890607404040000800020a080000408004039000082020810039005c8c0000821200d822002000d00a00008010109400001080888000036404000028804000a000c400000102001002924000000420148222000c00000080080001800c009000018a00c000425011c4084000000408007400027181000008000004019401140c212000002444102107000011a128002000022400200000010200000001020000800001840420108a10630000000008808142040110008008421820401200080200010810000064011b48c821008002480000000000c00008800103106080000201a20000000880080400220000c808240200104001000021820104032000401060401483400080005a0a509010240024081201880008000e804000010000000c2848001400208c000015000000800002104108a41000001b204400110050080084000405009328800c01040000a00000600188012a280400232084040001e00001004001000c010000004101000002012900402190000408115003002089604e1000e220070010141829004020100021001200009000360181000880400110c300120420000c0002618296200200022040003030488008006200890004209000030450016040810800100001000604a0064000000304018010840000c410000012a818800003088940080040408e00000006080080808017000100100012200000500044010040a00001820421110088046489020910200206100301088222000000c008a44000200803501000400108028520400002000800400800004000000430c000444000a80000400080102021000860c034211004680a00000980c0821011108580040000c088004400002001000940000020111200e000010000e40070012800004002110400101050040800000900008a12241490400434c480460843150040000810402020108800200006080004c50020000100a410280101004000480300094000c4202000006a8032002400440004491218c8000000004500124e4030080106040020002020808c40002308800001800200110489ca4000000400a00c2040882020010400000409000203002008000641300000400040003000800800400010100089040101002200004300080800400212400200c802020600004c02081102080000208081100400420210200504881300100004d002400240800044028001090028884004c8090002080000481000420202080000d0914690828000b004502200024000000100010000200000802000c00190000001800081200881400108650080004020016100000824200c00000060000401108020000001a20000810003a06008206430210000040804120180080804001000000100400006280044052030800020c0b2008012000000008000020022408010800000040038812040080442001052a50050008148804040024490000480282300f661004001000010040060020410040220001818ca806201100018120000100001a000128200012004801441000200500040100180040005a010120218000000200082000020002700600812200028801000008110a4c000403803804100410414808002002102013004400000940000288040012200004000908c042200900400200069800200000001203201230480a018300880020001006000c0080082100040d20800401000008801808000d00144000608152401010200820541122000202200028980000900004e0004c800010084802510080a06d004424200000010410102000800008920400000000000000200420800220300088258003810800400040008180400020001800000200822480100901044009000400040300240008020333208002001001808010ca420048082214020000000020921400002104080000010281400002000000000601ac08420004000034000102044218022013004a02682480a0000000902080000002500400020c0802000410408682020000808084d0008002000086041000a48009304220445040044040000080000611020c0000808000000018a460019048000003d2001a214400642801040084000505a008000020308028801d41000000b480000008100f000000400000080c0003241c8300492204c10010c020000034ac0000038836401208c8a213101010800a800a0248c830020002050004004001010800004c1014000000468022010000880240002908608520200050083143010010804011500a084100000201019200490050020108c010108002045000008011280840100001100000ca202000202810080000001100dc40544080104d8000100885104440c2bc50100809020804384008084081811400000000a008100805008a00800140001201124009004010602100008011209804c400400102200100028104204020808000000002202420409d40000000011240102220038004c000000000019020000000012188002230110048142002102011004060400001820040080240012400018220040091200090020c0010802004403400424010200000800000100581404100041243004006001000300a30280222191040801080118210180040a11000c100c114000040800272200100890000352110088044022000011004000205922800000000004108200020802180d604000401042880220700504400a0000013a0022460200840008004008000120100200881106280080116008100000110080001008102000004c02002040800880000020000002042900001a044086000008200010081000040400224102008944400200201000083020140a1a920404000040800201900200306a000000010204000460100810200210100010904804e4000000038221810020000c04002600001010001000800085822184220000060013640980100040a20110004000081840080006012100000408001004800328124180000188000404001508800044120081044201500801005100014ba004082220903210810a0040220980000402268814001001000040000024640000a1448088404c0488c801328338048800242012011400000781008901c1620000084808006080109010400c500008b306000220000400a00329104240008000022008802002226211120484420052000020080030001080c0040100182040102060003010800004200083800480021820100820000183b800128290010102000431901c0040000638110949000200008000180400020000000060100210040ac800140020208820801001000804100400800c400080208a4090000802000240414401608b08050040a211030c0208021010c4000000000000004007000008008444000080844400020020040802000420209000d0802020401008320900244006002448010980a004100401a60000c20400002018002009168088a60c22322000420402006800581010005109008800440021040849048400192085210010c15045a0008084000a04180020819004181204002020000240a8404818004000001101140200300084040820000000002082804510094001411020000440020003000008a42080000140904500010010030024400001040024a100102009004010020d001a60a02121e00044080001a02448142000001800b6c000210100010700000100040300080290408208e000001120401808081191002041200010400220002200080088000a000004004400b00100804000c0102c04450c000000031404001c085004001004501800800400028142042642604010802c00092001024000440320000020008041000100084820048c00501040004000081000024800801001000000080cc840800000040001000049802240800060000044b000810080001204c3a0240010240034045100883802800ca0020a200200028092410000000040400103000411408002801200000620010200000444258000044442002328000040090ca4100002000102000000e20d084380004c0a0102004044002601084100028008420040440002200000832804c200001802001002900800000214160c0240d428000000810044080018008043091380008004006044000001003000800008918016022091000200000881888226808213800d0018084003c000404102001004402448c11104200c201004000082011000800040092082082400060a4a90904001004000300080802100d49001640400017020445024406041400c00020c028a04a0000008048001c049120008022008a200050800000041802100100410928c004200000200c0011050000030100400000200328a8840110000441800001008000164000c881000204404122040010261024401006400002060040090020000022098040001000008000001030809f01c010001c0c00222810038002000c80000b8008003070080008002000028000a0060010408261008221613804010400001002c51040406404002020e9100000044044004000028c2000003004088200800088003800100809101408100a2012a00002041000000040020200042000000140810106a02200548120900400120908240420004041004c030183000808200418004002240210248090018800008080081108713038000400001010190000080004010001042081001000320000010000018018002800000808200404605080600021800200020001400004801c00041001406448501008005440106010114a00000800c80000000180180040008180010a00c1000200004048000000080406002403000000002801004000090190100018008882480200000400118200409000400000d08014000000401000814c2008604002001020040008011200188000004000813004800004003004510082001400001008004384802c00002010a400400420a290000a444a0a0008200041401831004008400110600040752880085100499010200200041040202208908000004040802060084a871026d20002002000522400110601900041280240004008034820014944004000240810a0028006010240500a10000000080404048000000000020000000000400100105380221840500006000042201104801a04111a000e13401203a800024021260486008d482000910008808000100023040009000000412402000002800000000224020400021080809c012163009000002010200200090a0200010004200c20505010080024080090201500110100001042002208084400801100820040280080000098004001061080000000138508620000002081240800000000220000400000002000700001809908600420000140020200108000014220a200003024852008188a4800000020040102880200000200c4420240090498004202248008004880b002001000100000080041422134188008242d000c801402040101000404000420001009802100018404a006401806240000041000048000048104011000020000000488400060200000020031082100200024610800008ca08410a800000010a600011006000600981000040488100004001044000000016a458000800018804010882000ad20202c1909100c4090882104000000450d088000400020010000404028808060202000221000410000104000800141004200000008010000800a81000080000102004100030102400430e0500808030000800000006401058000602a90020040004000006a0104000200001032a00004410080440100820182b00000000180060000280020008000000a1104000040004001010000801841200400800440308400000060004800002010408000080d820510004008002034b401
private def highMask : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffefffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffff7fffbfffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffff7fffffffbffffffffffdfffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffdff7fffffffffffffffffffffffffffffffffeffbfffffffffffffffffbffffffffff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffdbffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbff7fffff7ffffefffeffffffffffffdffffffffffffdffffffffffffbfffffffdffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffdfffffbfffffffffffffffffffffdbfffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffeffffffdfffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffbfe7fffffffffffefffffffffcffffffffff7ffffdeffffffffffffffffffffffffffffffffffffff7ffffcfffdfffffffffeffffffffffeffffffffffffffffffff7fffffffffffff7fffffffef7fffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7ffdffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffeffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffff7fffffefffffffffffffffffffffffffffffdffffffffffffffffffbffffdffffffffffffffefffffffbfffffffeffffff7fbf7fffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff6fffffffffffffffffffffffffffffff9ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffdfffffffffeffffffdfffffffffefffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffeffafffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffdfffffffffffffffffff7bffffffffffffffffff7ffffffffffffffffffffffffff7fffffffffffffdfffffff7fffffffffffffffffffff7ffffffffffffdfffffffffffffffff7fffbffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdff7fffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffff7fffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfbbffffffffffffffffffffffffffbfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdffffffff7ff77ffdff7fffffffffffffdfff7ffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdffffffffffffffffffffffdbffdfffffffffbfffffffffffffffffffffffeffdfffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffbffffffffffffffffffffffffffff7ffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffff7fffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7ffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbff7fffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbffffffffffdff7fffffffffffffffffffffffffffbfffffe7ffffdffffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffffdfffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffe7fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdeffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffff7ffffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffeffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffffffffdfefff7fffffffffffefffffffffffffffffffffffffffffffffffdbffffffffffffffffffffffbffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffffffff9ffffffffffffffeffffffffffefffffffffffffffffffbbeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffddffffffffffffffffdfffffffeffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbffffffbefffffffbffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffff7ffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffdffffffffffffbfffdfbfffffffefdfffffffffffffffffffffffffe7ffffffffffffffffffffffffdffffffffffffffffffffffffeffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7bfffffffffffffffffffffffefffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdfffff7ffffeffffffff7ffffff7fffffffffffffff7ffffffffffffffdffffffffffff7fffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffff7ffffffffffffdffbffffffffffffffff7ffffffffffffffffffffbfffffffffbffffffffffffffffdffffefffffffffeffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffeffffbffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffefffffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefff7ffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffffffbfffffffffffffffffff7ffffefbffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffff7fffbffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffefffffffffffefffffffffefffffffffffff7fffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffeffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffe7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbfffff7ffffffffffffffffffffffffdfffeffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fefffffffbffffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffff7ffffffffeffffffffffffffffffff7ffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffdffffffffffffffffff7f7ffffffdffffffffffffffffdffffffffffeffffffffffffeffffe3ffffffffffffffffffffff7feffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffebffffff7ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffdfbffffffffffbfffffffffffbffffffffffffffff7fffffffffffefffffbffffffffffb7ffffffe7fffffffffffffffffffff7fffffffff7ffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbffffffffffff7ffffffffffdfffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7bffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffbffffffefffffffffffffffffffff7fffdfffffffbfffefffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefff7fffdfffffffffffffffdffbffefffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffffffffffffffffffffffff7ffdffffffffffffffffffffffffffffdffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffefffffffffffffbfffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffefffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffbffffff7ffffffffffffffffffffffffffffdff9fffefeffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffdfffffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffffffffffffb7fffffffffffffffffffff7dfffffffffff7fffffffffffffffbffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffffffbffffffffffffffff7fffffffffffefffffffffffffffff7fffbfffffffffffeffdffffffffffffffffffffffffffffffff7ffffffffffefffeffffffffffffffffffffffffffffffffffffefffffdffffffffffdffffffffffffffffdffff7ffffffffffffffffffffffffffffdffffffeffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffff7ffffefffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffff7fffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffffffff7ffbffffffffff7fffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffff7ffffffffffffffffefffffffbfffffffffffffffffefffffffffffffffffffffffffffff7ffffff7fffffffdffffffffffffff7fbfffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbffffffffefff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffbffffffffffffffffffffffffdffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbfffffffffffefffffffffffffffffeffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff3feffffffffffffdfffffffffffffffffffffffffff7ffffffffffffffffffffffdffffefffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffdfffffffffffffffffefffffffffffffffffffff7fffffffffffefffffbfffffffffbfffdffdffffffffdfffffffff7fffffffffffdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7ffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fbfffffffffffffffefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffeffffffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffeffffffdff7ffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffdffffffffffff7ffffffffffffffff7ffffffffffffffffffdffffbffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7fffffeffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffbffffefffffbffbffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffbfffe7fdfffffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffdfffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffefffffffffffffffffffffffff7ffffffbffffffffffffffefffffffffffffffffffbffffffffffffffffdfffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffefffeffffef7ffffbffffff7ffffffffffffffffffffffffffffffe6fffffffffffffffffffdffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffbffffffffffdfeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfeffffffffffffffffffffffffffeffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffbffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffeffffffffffff7fffffffffffffffffffffeffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffdffffffffefffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffeefffffffffefffffffffffffebffffffffffffffffffff3fffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffffffffff7fffffffdffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffefff7ffffffffdfffffffffffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffff7ffffffffffff7ffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffdffffffffffffbfffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fff9ffbfffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffdfffffffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffffffffffdffffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffefffffffffffffffffffffffffffeffffffffffffffffdffffffffffffefffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffff3ffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfbffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffeffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffff7fffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefbffffff7fffffffffffffff7ffffffdffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7fefffffffffffffff7ffbfffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdfff7fffffffffffff7fffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffeffff7ffffffffffffffffffffffffffffdfffffedfffffffffeffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffdffffffdfffffffffeffdffffffffffffffffff7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffbfffefffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffdffff7ffffeffdffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffbfffffffffffffffffff7fffbffffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffbffffffffffffffeffffbffffffffffffffffffffedbfffffffffffbffffffffffffffffbffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdfbffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefdfffffdfffefffffffff7ffffefffffffffffffffffffffffffffffefffbffdfff7ffffffffffffffffffffffffeffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffdffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffeffffffffffffffffffbefffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffeffffffefffffffffffdfffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffdffbfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdff7ffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff6ffffffffffffffffffffbfdfffffffffffffbfffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffff7ffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffdfefffffffffff7ffffffff7fffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffefffffffffffffffffffffffffbfffffffffffffffffffffffffbdfffffffffffffffffefffffffffffffffffffbffffffffbffffffffffffffffbffffffffffffffeffffffffffeffffffffb6fffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffdffffffff7fffffffffffffbffffffffffffffffffffffffffd7fffffffffffffffffffffffffbffffff7fffffffff7ffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffff7fffffffffff7fffffffffffffffeffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffdffffffffffffffffbffffffffffffffffffffff7fffffffffffdffffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffbffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffe7fffffffffffffffffffffffffffbfffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffefffffffffffffffffffffffffffffffffbffffffffffffbfffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbfffeffffffffffffdfffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffbfffffffffffffdffff7fffbfffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7fffffffffffffeffffffffffffff7ffffffffffbfffffffffffffffffffffffeffffffffffefffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffefffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdfff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7bffffd7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff7fffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffdff7ffbffffff7fffffffffffffffffff7ffffffffffeffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffd7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffdfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffffffffffeffffffffdffffffffffffbffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffff9ffffffffffffffffffffefffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffbffffffffffffffffffffefffffdffffffffffffffffbffbfffbfffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffffffffffffff7fffff7fffffefdffffffffffffffeffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffdffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffdffbffef7fffbfffbfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffffebfffffffffffffffffffffffff7fdfffffffffffffffffffbfffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7ffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffeffffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7dffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffff6fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffdffffffffffffff7fffffffffffbfffffffffffffffbffffff7fffff7fff7ffffffffffffffffefffbfffffdfffffffffffffffffffffff7ffffffffffffdfffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffbffffffffffffffffffeffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffefffffbfffffffff7fffffffffffffffffffffffffffbf7ffffff7ffffffffffffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffdfdffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffffffeffffffffbfffffffff9ffffffffdffefffffffffeffefffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffdfffffff7ffffffffffffeffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdbfeffffffffbfffff7ffffbffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffbffbff7ffffffffffffffffffdfffffffffffffeffffffffffffffffffffffffdfffffffffffffffdfffbfffffffff7ffffffffffffffbffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fffffffffffeffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffffbfffffffffffffdfffffffffefffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffff7fdffbffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffffefffffffffff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffddfffffffffffffffffffffffffffffdeffffffefffffffffffffffffffffffffbeffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffefffffff7ffffffffffdfffffffffffffffffffffffffffffffffdffbffffffffffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffeffffffffffffffffffffffffffeffffffffdfffffffffdffffffdffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7f7ffffffffffffffffdfffffffffffffffffffffffffffffffffffffff7fffefffbffffffbfffffffffdffffffffffffffffffffff7fffffffffffffff7ffffffffffffffdfffffffffffffffffff7ffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffbfffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffedfffffffffefffffffffdfffffffeffffffffbffffffffffffbffffffffffefffeffffffffffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff6ffffffdfffbfffffffffffffffffffffffffffffffffffffdfffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7fffffffffffffffffff7f7fffffffffffefffffffeffffffdfffffbffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffeffbfffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffefefffffbfffffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7ffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffdfff7ffffffffbffffffffffbfffdffffffffffffff7fffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffdffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffefeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdffffffffffffffffffffffffffffffefffbfffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdffffffffffffff7ffffffffffffffffffdbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffefffffffffffffffffffffbffffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffffeffffdfffffffffffffffffffffffffffdffff7ffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffdffffffffffffbfffffffefbffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefffffbfffffffffffffffffffffff7ffbffbffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7fffff7ffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffffffffffffffffffffff7fffffffffffffeffffffffff7fffffffeffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffdffffffbfffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffdffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbfffdffffffffffffffffffffffdf7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdfffffffffdffff7ffffffffffffffffffffffff7ffffffffffdffffffffffffffffffffffffff7fffffffffffefffffffffffffffffff6ffffffffdfbffffffffdffffffffffffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffe7fffffffbffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffdfffffbfffffffffffffffffffffffffffffffffffefffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffbffffffffffffffffffffffffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfffeffffffff7ffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffbffffffffffffbfffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffbfffffffffdffbfffffffffffffffffffffb7ffffffffffffffffffffbfffffffffffffffffffffffbfffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffdfdfffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffff7ffffffffffff7ffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff7ffffffffffefffffffdffffffffffffffffffffffffff7fffffffffffffffffffffffdffbfffffffffffff7ffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffdffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffbffffffffffdffbffffffff7ffffffffffffffffffffffffffffffffffffffdffbfffdffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffb7fffffffffffffffffffbffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbffffffffffbfffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffff7fffffefffffdf7f7ffffffffffffffffffdfffffffffffffdff7ffffffffffffffeffffffffffffff7ffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffdffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffefbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffff7ffffffffffffefffffffdfffffffff7bfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff9fffffffffffffffffffeffffffffffff7fffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffff7fffffffeffffffffffffffffdffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffeffbfffffefffffffffffffffffffdffffffffefffffffffbfffffffffffffffffffffffbffdffffffffffffffffffefffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffefffffff7fffffffbffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffdffffffef7fffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffffffdfdbffffffffdffffffffffffbfffffffffffffffffffffffffffdffffffff7fffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffff5fffffffffffffbfffffffeffffffffffffffbffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7fffffffffeffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffbffffffffffffffffffffffffdffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffffffffffffffffffffffffffbfffffffffffffffffffbffffffffffffffffffefdfffffffffffffefffffffffffffff7fffffffffffffbfffdffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffeffffffbffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbfffeffffffffffffffffffffffffdffff7ffffffff7fffffffdffffffffffffffffffffffffffffffffffdfffffffffffffffffbffffffffffffffffbfff7bffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffbfffffffffffdffff7fffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffbffffffff7ffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff77fffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffefffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffdbfffdfffffffffffffffeffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffeffffffff7fffffbfffffffffff7fffbffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffefffbffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffeffffeffffffdfffffffffefffffffffffffff7fffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7fffffffffffffffffffffffffffffffffbfffffffffffffffff7ffffffffffffff7ffffffffffffffffbffffffffffffffffff7fffffefffffffffffbfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffffffffffbfffbfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffffffefffffff7fefffffffffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffffffffdfffffffffdffffffff7ffffffffeffff7ffffffffffffffffffffffffeffffffffffefffbffffffffffffffffffffffffffffffffdffffffffbfeffffff7ffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdffffffffffffffffffffffffffffeffffff7ffffdfffffffffffffffffffffffffffffdffffffffffdfffffffffffffffffffffffff7fefff7fffffffffffefffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffffefffffffffffffffbffffffffffffdfffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffeffffffffffffffff7ffffffffffff7ffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffb7ffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdffffdfbbfffffffffffffffffffffffffffbffdfffffffffffffffffffffffff7fffbffffffffffffffffff7fffffffffffffffffffff7fffffffffffffffbffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffbffffffffffffffffffeffffffffffffff3ffffffffffffffff7ffffffdffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff7fffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffff6ffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdfffff7fffff7ffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffbfffffffffffffffdffffffffffffffffffffffff7fffffeffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffefffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffbff7fffffffffffffffffdfffffffffffffffffffdfffffffffbfeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbe7fffffffffffffffffffffffffffffffffffffbffffffffffffffffff7ffdffffffffffffb7fdffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffff7fffffffff77fffffffffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdeffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffffffffffffbffffffffffffffffbffffffdeffff7fffbf7ffffffffffffffffffffffffffffffffffffffffffffffedfffffffffefffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffffffff7fffffffdfffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffdfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffffbfffffffffffffffffdffffffffffff7ffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdbffffffffffffffeffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbfffffffffffffffffffefff7fffffffffffffffffffffffffffffffffefffffffffffffffffffff3ffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffdffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffeffffffffffffffbfffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffbffffffffffffffffffffffbfffffff7fffffffbfffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffdfffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffff7ff7ffffffffeffbffffffffffdffffffffffffffffffbffffefffffffffffffffffffffffffffbffffffffeffffffffffffdffffdffffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffffffffcfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffbffffffffffffffffffffffffefffeffffffffffffffffffdfffffffff7ffffffffffff7fdfffffff7fffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffefffffffffff7fffffffdffffffffffffbff7fffffefffffffffffffffffffffffffffffeffff7effffffffdfffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffff7fffffffffffffffbffffffffffbffffffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffeefffffffffffdfffffffffffeffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffdffffffff7ffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffbff7ffffffffffff7fffffffffffffffffffffffffffffffffffffdfffffffbfffffffffffffffffffffffffff7ffffffffffffffffbffeffffffffbfffffffffffbfffffffffeffffffffffffeffff7ffffffffffffffffffffffffffffffffffdffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffeffeffffffffffffffffffbfffffffffffbfffffffffffffffffffffbffffdffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffffffffbffffeffffffffffffffffff7ffffffffffffffffffffffffff7ffdfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbfffffbffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffff7fffdfb7fffffffffbffffffffffff7fffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffeffffffffffffffffffffffefff7fffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfeefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffbffffffffffffffffffffffffff7ffffffffffffbdfffefffffffffeffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffffffddffffffffffffffffefffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffefffffffff7fffffffffffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffdfbffffffffffdfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffff7fffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffeffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffffffffffddf7efffff7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffbffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7effffffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbff7fffbffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffbfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffdffffffffffe7fffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffff7ffbfff7ffffffffffbffff7fffffefffffffffffffffffffffffffbfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbfffdfffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fbfffffffffffffffffffeffffffffbffffffffeffffffffffffffffffff7fffffffffffdfffffffffffffffffffffffffffefff7fffffffffffffffffffffff7fffffffffffeffffffffbffffffffffbffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffdfffeffffffffffffffffffffffffbffffdffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffefffffffffffffffffffffffdffffffffefffbffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffefbfffffffffffffffffffffffefffffffffffffffb7ffffffffffffffffffffff7ffffffffffeffffffffffffffffffffdffffffffffffffffff7fffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffdfffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fdffffffffffffdf7ffffffffffffffffffdffffffffffffffffdffffffffffffffffffff7ffffffffffffffbfeffdffdffffffffffffdffffffffffffbfffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffefffffeefffffffffefffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffdfffffffeffffffffffffffffffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffefffffffff7ffffffbfffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffefffffffffffefffffefffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffdbffffffffffffffdffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffbfffffffffbff7ffffffffffffffffffffffff7ffffffffff7ffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffeffffffffffffdbffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffbffffffffffffffffbfefffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdffffffffffffefffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffff7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fdfffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffffbfffffffdfffffffffffffffffffffffffdffffffffffffffffffbfffffffbfffffffffffffffffffffffffffffffffffffffffffffdfffffff7fffffffffffffdfffffffffffffffffffffffffffbffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffeffffffffffbffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffefffffffffffdfffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdfffefffffffffffffffbfffffbffffffffff7fffffffeffffffdffffffffffffffeffffff7fffffffffffffffffdff5fffbfffffffffffffef7ff7fffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffeffffffffffffffffffffffeffeffffffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdffffffffffffff7fff7ffffffffffeffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffbffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff7ffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffefffffffffefffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffdffefffffffffffffffffffdfffffffffdffffeffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffbffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffbffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffefffbffffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbffffffffffeffff7ffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffdfb7fffffffdffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffff7bfefff7fdfffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffbffffffffffffffffffffffffefffffffffbffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffeffffffffffffffffffeffffeffffffffffffffffffff7bfffffffffff7ffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffff7fffffffffffffffffffffffffff7ffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffdfffffdffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7fffffffff7fffffffdffffffeffffffffffffffffffdffdffffffbf7ffffffffffffdfb7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffbffffffffffffffdfff7fffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffbfffffffff7ffffffffffffffefffffffffffffffffffffffffbfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffdfffffffbfffffffffffffffbfffffffffffbffffffffffffffffdfefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffdfffffffffffefff7ffffffbfffff7ffffff7fffffffffffffffffffffefffffffffffffffeffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffbffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffff77fffffbffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffbffffffefffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdf7fffffffffffffffffffffffdfffffffffffffffdfffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffeffffffffffffffffffdffffffffffffbffffeffffffffffffffffffffffffffffffffffffffffffff6fffffffffeffffffffffffffffffbffffffbfffdfbbfffffffffbffffff7fffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffdfffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffff7ffffffffffdfffffffffefffffefffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffff7dffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffbffffffffdffffffdffffffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7efffdfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffeffff7fffffffff7fefffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbdfffffffffff7fffbfffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffbfffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdf7fff7ffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffeffffefffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffbffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffbf7ffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdffffffffeffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffefffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffdff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefff7ff7ffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffeffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffeffffffffffffeffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffffbffffffffffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffefffffffffeffffffffffffbfffffffffffffffffffffffefffffffffffffffffefdfffffffffffffffffffffffffffffffffffbfffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffdffffffffbfffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdffeffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffff7fffbfffffffffffefffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffefffeffffffffdffffffffffffffffffffff3ffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffdfffffffffffffdffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffdffeffffffffffffffffffffbffdfffffffffffffffff9ffffffffffffffffff7ffffffffffffffff7fffffffffffffdfffdfffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffddffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffffffffdfff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff9ffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffff7fffffdffffffffffffffffffffbfffffffffffdefffffffffffbff7fffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffffffffffffff7ffffffffffffffbfffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffeffffffdfffffeffffffffffffffffffffffffffffffffbfefffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbff7fffffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffffbefffffffffffffbfff7fffffffffffffbffffffffffffffffffff5ffffffdffffffdf7fffffeffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffdffff7ffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffbffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffdffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7ffffffffffffeffffffffffffff9ffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffff7ff7fffffffffffbffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdffffffffffffffffeffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffff7ffffffbffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffbfffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffbffefffffffffffffffffdfffffffffffffff7ffffffffffffffff7fffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffeffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffbffffffffffeffffffffffffffff7fffffffffffffffffffeefffffffffffffffffffffffdfffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffef7fffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7fffffffbfffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbfffffff7fffffffffffffffffffffdffffffdfffbffffffffffffffffffffffffefffffffffffeffffffffbfffffffffffffffffffffffffffffffbff5fffff7ffffffffffffbfffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffdfffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffcfffffffffffffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffdff7fffffffffffffffffdfffffffffffdffffffffffbff7ffffffffffffffff7fffffffffffffffffffffffffffffffeffffffff77ffffffffffffffffef7ffffffff7ffbfffffffffffffffffffffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffdffffffffffffff7fffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffdffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffbffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffefdfffffffffffffffffffffffbffffff3fffffeffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffbfffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffdfffffffffdffffffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffeffffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffdbffffffffffffffffffffffbfffffffffbff7fffffffffffefffffe7ffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffffffffffbffffffff7fff7effffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffefdbffffffff7ffffefffffffffffffffffffffffffffffffffffffffeffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffffff7ffbffffffffffffffffff7ffffffffffffffffffffff5ffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffbfffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffdffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbffffffffffffffffbfffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffff7f7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffffffffffffffffdfffffffffdfffffff7fffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffbfffffffffffffffffffffffffffbffbfffffffffffffffffffffffdfffffffffffffffefffffffff7ffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffbfffffffffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffffffff7fff7fefffffffffffffffffffff7effeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdfffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffefffffef7fffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffbffffffffffffff7ffffffdffffffffbffffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffdffeffffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffff9fffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effff7ffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffdfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffeffff7fff7fffff7ffffffffffffffffffffffffdffffffbffffffffffff7dffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffbfffffffff7ffffff7fffffdfffffffffffffffffffffbfffffffbfffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffeffffffffffffffffffff7fffffffdffffffffffffbfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffdffffffffffffffffffffffffffffffff7ffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffeffeffffff7fffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfdfffffffffffdf7fffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffff7dffbffffffffffffdffffefffffffffffffffff7ffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffff7fdffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffff7ffffffffffffffffbffffffffffffffffffffffffefffefffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffdeffffffffffffff7ffffffffffffffffbefffeffffffffffffffffffffffffffffffffffffffffdffefffbfffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffeffff7ffffdfffffffdfffffffffffdffffffbfffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffff7fffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffffffffdbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffbfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffeff7fffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbfff7ffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffbffffefffffffffffffffffffdffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffff7fffffeffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffdfffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffff9ffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdfffffffffffffbfffffffffffffffffffffffeffffffffffffdfffeffffffffffffffffffbfffdffffffffffffbffffffffffefffffffffffbffffffffffffffffffffffffffffffffffffbffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffefffffffffffffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffffffffffffffffbbfffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbffffffffeffffffffffffff7effffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffff7fffbfffdfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffbffbffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdefffffffffffffffffffffffffffffffffffffbfdfbfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffdffdffffffffffffdfffffffff7ffffffffeffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffff7ffffffff7f7ffffffffeffffffffffffffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffef7fffffffffffffffffffffff7ffffff7ffffffffffdffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffffffffffffffffffff7dffffffffffeffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffffffbffffffffffffffedffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7fffffffffffffffffffffffffffffffbffffeffff7fffffffffffff7fffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffddfffefff7ffffffffffffffffffffdffffffffffffffffffffbfbffffffffffffffffffffffffffdfffffffffffffffffdfffffffffffffffffffffffffefffffffffffeffffbffffffbffffefbffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffdfffffffffffffffffffffffffffffffffffdff7fffbfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffefffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbdfffffffffffffffffffffffff7fffffffffffffddf7ffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffbffffffeffffffffffffeffbfffdfffffffffffffffffff7fffffffffffffffffffffffefffffffffffffffffffbffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffbfffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffff7ff7fffffff7f7fffffefffffffffefffffffffffffffffffffffff7fffffffff7dffbfffffffffffffefffffffffffdfdfffffffffffbfffffffffffffffffff7ffffffffffbffffffffffffffffffffafffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffdfffffffffff7ffffdfffffffdffffffffff7ffffffbf7efffffffdffffffff7fffffffffffffbffffdfffffffffdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffefffffdfffffffffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffbfffffffffffffffffffffbffffffffffffffffffffffffffffffffdfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdffffffffffffffffffffffffffbffffffffffffdffffffffffff7ffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffdffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffffffffffff7fffffffefff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffffffffffffffffffffffffffffffffffffdfffffffefffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffffffffffbfffdffffffffffffbffffffffffffffffffffffffefff7ffffffffffffffffffdfffffffffffffffffff7fffffffffbfffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbfffffbe7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffefbfffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdfffffffffffffffdfdeffdffeffbffffff7ffffffffffffffffbfffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffdfbffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffcffdfffffffffbfffffffffffffffffffbffeffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbf7fffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffbffffffbffdffffffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfeffdfffffffeffdfffffffffefffffffffffffffffffffffffffffffffffdffffffefffffffffffffff7fffffdffffffffffffffffffffffffffffffffffffffffffffffffdff7fdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffffffffbfffbfedff7ffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffefffffffff7ffffffff7ffffffffeffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffbffffffffffffffffffffffffffffffffeffffffffdffefffffffdffffffffffffffffffffffdffffffffffffffffffffffbf7ffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffbffdff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffeffffffffffffffffffbffffefffffffffffffffffffffffffffffffffffffffffffffefff7fffffffffffbfdfffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffefffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdfffffffffffffffffbfffffffefffffffffffffbfffffffff7fffffffff7ff7fffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffefffbfffeffffffffffffdfffffffffbfffffdffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffffefffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffff7fffff7bfffffffdeffffffffffffffffff7fffffffffffffffbffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffbfffffffffffffffffffffffff7ffffffff7ffffffffdffffffffffffffffffffffffff7ffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffffffdffffffffffffdffffffffffffffefffffffffffffffffffdfffffffffdfffffffffffffffffffdffffffffbfffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffeffffffffffffeffffffdfffffffffffffffffffffffffffffffeffffffffbfffeffffbffffffff7fffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbf7fffffffffffffffffffffffffffffffffffffffeffdfffffffffffbffffffffffbfffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbffffffffffffffffeffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffeffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffdfffffeffff7fffffffff7ffffffffffffefffffffffffffffff7ffffffffffbffffffffffff7fffffffdfffdffffffffffffffffffffffffffffffffdffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffbffffffffffffffffffffff7ffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffdffffffffffff7fffffffffffffbfffffffffffefffffffffbfffffdfffffffffffffffffffffffffffffdfff7fffffffffffbfffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffbffffffffffffffffffffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffdffffffffdffffffbffffffffffffffffff7fffffffdbffffffffffdffffdffffffffffdffffffffffffffffbffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdfffffffffffffbfdfff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefffffffbffeffffffffffffffffffbffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffeffffffffffffff7ffffffffffff3ffffffffffffffffffbfbfffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffeffffff7ffbfffffffffffffffffffffffffffffffefffffffffffffffbdfffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffdbfffff7ffffffefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdfffffffffbfffefffffbffffffffffffffdffeffffffffffffdfffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffdfffffb7fffffffffff7ffffffffffffffffbffffffffffefffffffeffffffff7ffffffbfffbffffffffffffffffffffff7fffffffbffffffffffffffffffffffffffffbffffffffffdfffffffffffffff5fffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbffffffbffffffffffefffffffffffffffffffffffff7fffffffdfffefffffff7fffffffffffffffffffffffbfffffffffdfbfffffffffffffffffffffffffffffffffffffffdfffffffdfdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffefffffffffffffffffffffffdffffffffffffff7fffffffffffeffffffffffffffffffffdffffffffffffefffffffffbffffff7fffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdffbbfffffffffffffffffefffffffffff7ffffffffffffffffffffbffffffefffffffffffffffffeffffffffffffffffeffffff7fffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffdbffffffffffffffdfffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffeffdffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffbffffffffffffffffffffffffffffffffffffffbfffffff7fffffffffffffffffff7ffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffff7ffffbfffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffdffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbffffffdfffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7ffffffffdffffffffffff7fffffffffffffffffffffffffffffffffffeffffffff7bffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffdfffffffffff7bffbffffffbfffffffffffffffffffeffffefffbfffffffffffbfffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdffffffffffffffffffffffffffffffff7ffffffffffff7ff7fffffffffffffffffffffffffeffffffffffffffffeffffefffffffffffffffffffffffff7ffffffffffbfefffffffffffffffffffffffffdffffffffffff7ffffffbfffffffffffffffffffffffffffffffeffffffffddfffffffffffffeffffffffffffffbfffdfffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffeffffeffffffffffffffffffdfbfffffffffffffffffffffffffffffffffffffffefdfbfffffffffffffffffffffffffffffffffffefffffff7ffffffffffffffffffffffffffffeffefffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffefffffff7fffffdffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffefffffdffffffffffffffffffffffffffff7fffefffffffffffffffdfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffeffffffffffffffffffffffffffffbffffffffffffbffffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbfffffff7fdfffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbffffffdffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffeffffffffffffffffdfffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffff7ffffffbbffffffffffffdffffffffffffffffdffdffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7fffefdffffffffffffffffffffbfffff7ffbfffffdfffffffffffffffdfffffffffffffffffefbfffffffffffffffffffffffffffffffffffffffffbffdfffffffffbeffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffbffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff3fffffffffffffffffffffffffffffffedfffffffffffffffffffffeffffffff7fffffffffffffffffffbfffffff7fedfffffffffffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff9ffffffffffffffffffeffffffffffbfffbfffffffffffffffffffffdfffffffffffdffffffffffffffffffffff7ffffffffffffffddffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffcbffffffffefffffffffffffffffffffffffbffffffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffbfffffffffffffffffff7fffffffdffffffbffffffeffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffefbffffffffffffffffff7fffffefffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffefdfffffffff7fffffffffffffffffefffffffffffffffefffffffffffffffffffff7ffffff7fffdffffffffffffffffffffffffffff6fffffffffffffffffffffffffffffffffffffffffffeffffbffffffffdffffffffff7ffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdffffffffffffbffffbfffdffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffff7ffffffffeffff7ffffffffffdffffffffffffffffefffffffffffffffbfffbffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffff7fffffffffffdffffffffff7ffffffffffffffffffffffffffffffffffdf7fffffeffffefff7ffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffbfffffbffffffffffffffffffffbfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbefffffffffffffdfffffffffffffffffffff9fffffffdffffff7ffffffffbfffffffffdffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffbff7fefffffffffffff7fffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffbffffffffffffdfffffffffffffff7ffffffffffffffffffffff7ffdffffffffffffffffffffffdffffffffffffffffffffffffffff7ffffffbffffffffffffffffffffff7ffffffffffffeeffffffffffffffffffffffffffffffffffffffffffffffeffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffdffffffffffeffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffefffffffffffffffedffbffffffffffffffffffffffffffffbfffffffffffeffffffffffffbfffff7fffffffffffffffefffffffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffdffbffffffffffffffffdffffefffffdffffffffffffffffdffffffffffffff6fffffffffffeffbffffffffffffffffffffffff7ffff3fffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffffffffffffdffffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffffdfffffffffffffff77ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbff7ffffffffffbfffdffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffefffffffffffffffffdff7fffffffffffffbdfffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffdffffff7fffffdfffffffffffbffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffeffffffffffffffffbffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffefffffffffffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffedffffffffffffffffffffffffffffefffffffffffedfffffffffffffffffffffffffdfffbfffffffffffffffffffdffffffffbffffffffffffffbfffffffefffffffffffffffdfffffffffffffffffffffffefffffffeffffffffefffffffffbfffffffffff7ffffffffffffffffffffffefffffffffffffffffffffffffeffffffffffdbffffffffffffffffffffffffffffffffff7fffffefff7ffffffffeffeffdfffffffffeffffffffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffbfffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffbffffffefffffffffffffffffffdffffffffffff7fffffffffdffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffeff7fbfffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffef7fffffffff7fffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffdfffdffffffffffffffffffffffffffffffefffffffffbf7ffffffffffffffdffffffffffffffffff7ffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffff7ffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7ffdffffffffffffffffffffffffffffdffffffffff7ffffbffffffdfffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffefffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbfffffffffffbfffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffe7ffffffffffffffffffffffffffffffffeffffffffffffffffffffffbfffffffffffffffffefffefffffffffffffffffffefffffffffffdffffefffffffffffffffffffffffdf7ffffffff7fffffffffffffffffffffffffffffffeffbffffffdfeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffffbfffffffffdffbffffff7fffffffffffffffffffffffff7ffffbffffffffffffffffffffff7ff7dffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdffffffffdfffffffffffff7ffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7ff7ffffffffffffff7ffffffffffffffffeffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffbfffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffeffdffff7fdfffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7ffffffffffffefffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffff7ffffffffffffffffffdffbffffff7ffdfffffffefffffffffdfffdffffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffffffbffffffffbfff7ffffbffffffffffffdffbffffffffffffffffff7fffffffffffffffffeffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffff7ffffeffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffcffffffffffffffffff7ffffffffffff7ffffffffffffffffefffffeffffffffffffffffffffffdffffffffffdffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffbffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffdbfefffffffffffffffff7ffffffffffeffffbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffeffffffffffffffffffffffffffffffbffefffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffdffffffbffff7ffffffeffffffffffffffffffffffffffffdffffffffffff7ffffffffffff7ffffffffffdfffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffff7ffffefffffffffffffffffffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffefefffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffefffffffffff7ffffffbfeffdffffffffffffeffffbffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffff7ffffffffefffffffffffffffffff7fffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffff7fffffffdfffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffefffffffffffdffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfff7fffffffffff7fffffdfffffefffffffffffff7fffffffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfffffffffbffffffffffffffffffffffffffffffffffffffefffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffefffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffefefff3ffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffbeffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffefffffbffffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffeefffffffffffffffffffffddffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffefffffffffff7ffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffbffffffffbefffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffff7ffdfffffeffbfffffffffffffffffffffff7ffffffffffffffffffffefffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffeffffffffffffffffbfffffffffffffff7effffffffffeffffffffffffffffffffffffffffffffdffffffffffffffffffffdffffffffdfffffffff7fffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffff7fffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffefffffdffffffffffffffffffdfffffffffffffffffff7ffbfffdffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffefffffffdfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffefffffffffdffffffffff7ffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefff6ffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffff7ffffffeffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffbfff7fffffffffffffefffffffffffffffbfffff7ffffffffffffffffffffffffffffdfffff7fffffffffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffffffffbfffdffffffffffffffffff7fffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffbffffffdfffffffdfffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff7fffbffffffffffffffffffffffffffffffeffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffff7fffffdffef7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7ffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffdfffffffffffff7fffdfffffffffffffffffffffbfffffff7fffff7ffffffffffefffffffeffffffffbffffffffffffffffeffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbbfffffdfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffffffffffffffffbfffffffffffbbfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffefffffeffffffffffffdffffffffffffffefffffffffffffffffffffffdfffffffbffffffffffffffffffffef7fffffffdfffffffffffffffefff7fffbfffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffeffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdffffffffffffffffffffffffffffdfffffffffffffffffffffbffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffbffffffffffffffffdfffffffeffffffffbffffffffffffbfffffffffffffffffffffffdfff7f7ffffffffffffffffffffffffffffffffffffffffffbfffffff7fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffdfffffffffffffeffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffdffffffffffbffffffffdfffffffffffffffffffffffbfffffffffffffffffff7fdffffffffffffff7ffff7ffbffdffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbffffffffffffffffcffffffff7ffffffffffffffffffffff7ffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefeffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff77fffffffdfffffffffffffeffbfffffbfffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffb7fffffffffffffffffffffffffffff6fffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdfffbffffffffffffffffbfffffffeffffffffffffffffffffffffffeffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffffeffffffffffffdfffffffffbffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffffdfbfffffffffff7fffffffffffffffffffffffffdfffffffffffff7ffffffffffffffffefffffffffffffffffffdf7ffffffbfdbdfffffffffffffffbffffffffffffffffbff7fffffffff7ffffffffff7ffffffffffffffffffffffffdffffffffffffffffffbfffffffffffbffffffffffffffffffffffbfffdfffffffffffffffffffeffff5fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7ffffffff7ffffffefffffefffffffffffffff7efffffffffbfffffffffffffffffffffffffffffffefffffffffffffffdffffffffffeffffffffbffffffffffffbffbffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffbfffffffffbfffffffffeffffffffffffffffffbfffdffffffffffffffeffffffffffffffffffffffffffffffffeeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7ffdfffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdfbffffffffffffffffffffffeffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffdfffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7dfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdfeffbffffffffffffffffbffffffffffffffffffbffffffffffffffffffeffffffffffffffffffdbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffbffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbffffffffffffffffffffffffddffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffff7ffffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefff7ffdffffdfffff7fffffffffffffffffffffffffffddbfffffffffffffffffffffffffffffffdfffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffbdffffffffffffffffffff

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1283981312+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1283981312+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 4918 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1283981312+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1283981312+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1283981312 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
